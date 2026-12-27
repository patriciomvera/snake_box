import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s37691 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8389615731) (lf 1098953083654209544) (lf 57349)) (node (lf 3959644171) (lf 3375485) (lf 1044928579286925354) (lf 3959644171)) (node (lf 66524279136281) (lf 11275468816) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766869) (lf 131952938975276) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 1188963496369373188) (lf 17249050873) (lf 909804095509331980) (lf 1188963496369373188)) (node (lf 6509830161) (lf 1008913529116033048) (lf 1044942877635706930) (lf 6509830161)) (node (lf 47834057990151) (lf 954855490180513816) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443547845) (lf 1008922876843917396) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731956875) (lf 3260711) (lf 909808493555843092) (lf 9731956875)) (node (lf 1400875) (lf 11544059948) (lf 1044943978355294278) (lf 1400875)) (node (lf 8781650092566125297862) (lf 9150359765465805717532) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788193594314358828) (lf 74773166424072) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 99516339626131) (lf 3293523) (lf 7748569349845961801764) (lf 99516339626131)) (node (lf 26941189365777) (lf 1080971125435793466) (lf 26941189365777) (lf 26941189365777)) (node (lf 134705007206597) (lf 12215189558) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727597867109) (lf 1099005860212703327) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 1204359) (lf 16846119099) (lf 1098953083654602760) (lf 1204359)) (node (lf 33537051025421) (lf 117660831105059) (lf 108856349261872) (lf 33537051025421)) (node (lf 12416524441) (lf 6715398548333900709904) (lf 12416524441) (lf 12416524441)) (node (lf 778327) (lf 837768498414829614) (lf 778327) (lf 778327))) (node (node (lf 1812045835) (lf 3260675) (lf 8560181039900245147660) (lf 1812045835)) (node (lf 1466531) (lf 837759151358033948) (lf 1098976173398786098) (lf 1466531)) (node (lf 13356277897) (lf 8855211858086892765208) (lf 13356277897) (lf 13356277897)) (node (lf 16040911015) (lf 9298140900131284402234) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175837705) (lf 3162419) (lf 8117459186528457113620) (lf 26939175837705)) (node (lf 6862972516324592599178) (lf 878301994572759086) (lf 1044956072983199836) (lf 6862972516324592599178)) (node (lf 16174948559) (lf 1135006072613863452) (lf 16174948559) (lf 16174948559)) (node (lf 16040943791) (lf 81371108990996) (lf 16040943791) (lf 16040943791))) (node (node (lf 7822230220957885309060) (lf 3277149) (lf 91266713255974) (lf 7822230220957885309060)) (node (lf 102816485367955) (lf 16913031292) (lf 102816485367955) (lf 102816485367955)) (node (lf 15101255893) (lf 15033761888) (lf 15101255893) (lf 15101255893)) (node (lf 134705544077493) (lf 6272559592575707807752) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 9463472261) (lf 141304224719069) (lf 7305649320498383061004) (lf 9463472261)) (node (lf 121506840682637) (lf 878301992559493136) (lf 1044943972181000240) (lf 121506840682637)) (node (lf 137451504287898) (lf 7896026197850478526480) (lf 137451504287898) (lf 137451504287898)) (node (lf 843877) (lf 8265069182209072152622) (lf 843877) (lf 843877))) (node (node (lf 7453250302387237781643) (lf 3326221) (lf 8117306064141126238228) (lf 7453250302387237781643)) (node (lf 8412490009117514285188) (lf 107213927809068) (lf 114362363281468) (lf 8412490009117514285188)) (node (lf 1044949476048404616) (lf 1080962876816883736) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15638257833) (lf 123159664394326) (lf 15638257833) (lf 15638257833))) (node (node (lf 936836693155233928) (lf 3244349) (lf 1098959680724369428) (lf 936836693155233928)) (node (lf 33538393350181) (lf 1474595) (lf 9002956978249003581520) (lf 33538393350181)) (node (lf 120410819158163) (lf 8043744272225569259548) (lf 120410819158163) (lf 120410819158163)) (node (lf 111225898279995991999184944) (lf 134148203995184) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 14429905047) (lf 3211625) (lf 107763548422186) (lf 14429905047)) (node (lf 134702322573477) (lf 1117015865977405536) (lf 134702322573477) (lf 134702322573477)) (node (lf 51133398278171) (lf 1135039058768003184) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577880279) (lf 9002749773083725561864) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 9597689991) (lf 2105595) (lf 76969840869388) (lf 9597689991)) (node (lf 778263) (lf 783715955561054232) (lf 1098999263142838320) (lf 778263)) (node (lf 17181376672) (lf 9298086833846011674640) (lf 17181376672) (lf 17181376672)) (node (lf 1990891) (lf 927843789899939898) (lf 1990891) (lf 1990891))) (node (node (lf 95118293082253) (lf 3490077) (lf 909808493555744788) (lf 95118293082253)) (node (lf 8486322021408760414342) (lf 119859855032410) (lf 1044949469739221052) (lf 8486322021408760414342)) (node (lf 1695823) (lf 8265123213309972791320) (lf 1695823) (lf 1695823)) (node (lf 7181262891) (lf 8043744299713359953998) (lf 7181262891) (lf 7181262891))) (node (node (lf 12013756563) (lf 3342667) (lf 828752498637864996) (lf 12013756563)) (node (lf 26941189349415) (lf 138551552802940) (lf 26941189349415) (lf 26941189349415)) (node (lf 1531287651155091476) (lf 819750800967778350) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 7986896979) (lf 13154222175) (lf 7986896979) (lf 7986896979))) (node (node (lf 12416393367) (lf 3539313) (lf 909834888277475370) (lf 12416393367)) (node (lf 65424633258023) (lf 756690508969115664) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 1135006073687605292) (lf 1810525) (lf 1810525)) (node (lf 13872528070710125199416) (lf 1044909887320358920) (lf 13872528070710125199416) (lf 13872528070710125199416))))) (node (node (node (node (lf 548869) (lf 8255332411) (lf 107761267212296) (lf 548869)) (node (lf 10537361547) (lf 3359103) (lf 936846584397054000) (lf 10537361547)) (node (lf 101717107974297) (lf 1116985076229275664) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709890928797) (lf 9150512896649229615148) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 92918464454791) (lf 17249018097) (lf 1044912086343712780) (lf 92918464454791)) (node (lf 15100813469) (lf 1135014318682636312) (lf 9002902918560800620594) (lf 15100813469)) (node (lf 12027736550504384708614) (lf 1116985076766146584) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 1135030263480287328) (lf 1892455) (lf 1892455))) (node (node (lf 11745222795) (lf 3244331) (lf 1044916484390223892) (lf 11745222795)) (node (lf 90067113590792198824411146) (lf 963877534184423468) (lf 1044946177378549834) (lf 90067113590792198824411146)) (node (lf 8781650092016033906830) (lf 95667980976156) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 74774039224328) (lf 7584211023) (lf 7584211023))) (node (node (lf 99516339658901) (lf 3539285) (lf 9002947946860493013028) (lf 99516339658901)) (node (lf 1369121227842879504) (lf 13826023502) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9003002017000365523092) (lf 1008906383364194358) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724936101522781798484) (lf 630578717843881992) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1335435) (lf 68727732019261) (lf 6567707499954620760076) (lf 1335435)) (node (lf 33537050976269) (lf 878287698908119056) (lf 7248248880) (lf 33537050976269)) (node (lf 1531963) (lf 9150368766067990708240) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 1080962878293278766) (lf 1827031) (lf 1827031))) (node (node (lf 5033287691) (lf 3326211) (lf 8560226075896518934540) (lf 5033287691)) (node (lf 10773348923200854310916) (lf 927848736091652124) (lf 1098979471933276216) (lf 10773348923200854310916)) (node (lf 1908935) (lf 6715398552731947221016) (lf 1908935) (lf 1908935)) (node (lf 9076870068535266164902) (lf 119860592590926) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44533509398537) (lf 3309875) (lf 7748542319452104507412) (lf 44533509398537)) (node (lf 8633913991695749628042) (lf 927848737299611694) (lf 1099005865581510760) (lf 8633913991695749628042)) (node (lf 15101206673) (lf 113260167282716) (lf 15101206673) (lf 15101206673)) (node (lf 8855513644349823500462) (lf 1044925280483532836) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3691192343) (lf 3440993) (lf 990883183661121574) (lf 3691192343)) (node (lf 133603213631667) (lf 1080977167783411747) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101255833) (lf 1080977171541786702) (lf 15101255833) (lf 15101255833)) (node (lf 9150688575524852891828) (lf 882786899952041992) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 10000375941) (lf 140754468946140) (lf 738667311950757900) (lf 10000375941)) (node (lf 990879889489084564) (lf 878304191582781456) (lf 111057922768944) (lf 990879889489084564)) (node (lf 68723570860077) (lf 7600896307069098344464) (lf 68723570860077) (lf 68723570860077)) (node (lf 942187) (lf 9298167915131978907694) (lf 942187) (lf 942187))) (node (node (lf 24740957921293) (lf 3195157) (lf 882796796362145812) (lf 24740957921293)) (node (lf 30239724199943) (lf 12080971843) (lf 13154222140) (lf 30239724199943)) (node (lf 58829174300683) (lf 102264782405656) (lf 58829174300683) (lf 58829174300683)) (node (lf 16712081641) (lf 123159932829786) (lf 16712081641) (lf 16712081641))) (node (node (lf 3422724115) (lf 3350935) (lf 7674611236765148987428) (lf 3422724115)) (node (lf 59927477755949) (lf 113261777895491) (lf 1044949470007853136) (lf 59927477755949)) (node (lf 8929206034056162730178) (lf 783720904437121068) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 111225898279994892218925104) (lf 13153853500) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 31337759301653) (lf 3342697) (lf 1098971775351783466) (lf 31337759301653)) (node (lf 134702591025301) (lf 1135039058432458864) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825608357357895706) (lf 95669054717996) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 7748398197666958622728) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11208351879) (lf 2056439) (lf 990868890009862156) (lf 11208351879)) (node (lf 1319055) (lf 98966247596056) (lf 9002839868166017318962) (lf 1319055)) (node (lf 581699) (lf 9150666003643397701648) (lf 581699) (lf 581699)) (node (lf 1597603) (lf 1008908583192756282) (lf 1597603) (lf 1597603))) (node (node (lf 774698310208405636) (lf 3473695) (lf 81371108605972) (lf 774698310208405636)) (node (lf 128104447402149) (lf 136352529449080) (lf 115455969345596) (lf 128104447402149)) (node (lf 44535523106831) (lf 98967322066972) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846250155) (lf 8265123246295321624660) (lf 16846250155) (lf 16846250155))) (node (node (lf 1220629) (lf 3490127) (lf 936838887815741476) (lf 1220629)) (node (lf 61026184060967) (lf 927848737836482614) (lf 61026184060967) (lf 61026184060967)) (node (lf 14295916693) (lf 1008901985317683246) (lf 14295916693) (lf 14295916693)) (node (lf 16577896691) (lf 990900776048754758) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094446217) (lf 3277173) (lf 1044942877098836010) (lf 101715094446217)) (node (lf 101717107957927) (lf 6862891436130552741904) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605909) (lf 7896026213243641315372) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712130745) (lf 882803392626704392) (lf 16712130745) (lf 16712130745))))) (node (node (node (node (lf 548875) (lf 16980599027) (lf 936823496532164616) (lf 548875)) (node (lf 14698111123) (lf 3473791) (lf 1098976173398310960) (lf 14698111123)) (node (lf 16711622839) (lf 6715389541134645952528) (lf 16711622839) (lf 16711622839)) (node (lf 1008927827197329564) (lf 9150566939844758159404) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 92918464454789) (lf 2105585) (lf 909834886264209420) (lf 92918464454789)) (node (lf 1843361) (lf 783715955829489692) (lf 9002947954557074407474) (lf 1843361)) (node (lf 13893165191) (lf 6715389545532692463640) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 131953610063926) (lf 7047274535) (lf 7047274535))) (node (node (lf 13892968591) (lf 3359023) (lf 936856484565352468) (lf 13892968591)) (node (lf 102816082665643) (lf 1116987273641295907) (lf 990906280384888912) (lf 102816082665643)) (node (lf 62127843434513) (lf 819754098697355292) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449927759) (lf 107761535279116) (lf 7449927759) (lf 7449927759))) (node (node (lf 99516339626117) (lf 3473751) (lf 1044925280752042020) (lf 99516339626117)) (node (lf 1369155862660481040) (lf 15033720928) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 12618104422856248672278) (lf 12483625018) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664576181) (lf 7453115184498247565320) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 7158066364012550996100) (lf 68727329366077) (lf 7674512144379207122956) (lf 7158066364012550996100)) (node (lf 85837127537679366701088780) (lf 107213659176976) (lf 114362363281456) (lf 85837127537679366701088780)) (node (lf 33539064422427) (lf 12080775184) (lf 33539064422427) (lf 33539064422427)) (node (lf 12986944728738600452128) (lf 8855256906177794457646) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 9597722763) (lf 3260681) (lf 990868891083964428) (lf 9597722763)) (node (lf 95119098552453) (lf 1008913529384468508) (lf 936849884811231288) (lf 95119098552453)) (node (lf 14027366537) (lf 8855220865286147522584) (lf 14027366537) (lf 14027366537)) (node (lf 13282196226605860044900) (lf 138552290541646) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 79724190736521) (lf 3506487) (lf 8560226080294565445652) (lf 79724190736521)) (node (lf 26941055131661) (lf 1080959575597277230) (lf 936857581392625734) (lf 26941055131661)) (node (lf 63228026216531) (lf 123155772080156) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926084186217) (lf 13153853488) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10268893331) (lf 3539297) (lf 1044942876830400550) (lf 10268893331)) (node (lf 8929061901273753084066) (lf 981902379597906006) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2040021) (lf 1008923975550238806) (lf 2040021) (lf 2040021)) (node (lf 8121147479) (lf 666607518889443336) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 13221666949) (lf 1056887) (lf 8560036924712169029644) (lf 13221666949)) (node (lf 270359) (lf 963877532305375248) (lf 1044949469739221040) (lf 270359)) (node (lf 1423205656064114732) (lf 116557896908816) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1925349) (lf 12215287862) (lf 1925349) (lf 1925349))) (node (node (lf 9887652997286160605194) (lf 3326229) (lf 882798995385434132) (lf 9887652997286160605194)) (node (lf 100617059377319) (lf 107214598897718) (lf 945864778902454332) (lf 100617059377319)) (node (lf 12175328519691862294538) (lf 119856968712216) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9150666052579048063144) (lf 131956428636256) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5570256915) (lf 3227975) (lf 107763145768996) (lf 5570256915)) (node (lf 59926403915789) (lf 119858848358490) (lf 1098993765584830546) (lf 59926403915789)) (node (lf 8929206034056095482002) (lf 11544100908) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140753663541456) (lf 108864805265478) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10330320810210796666888) (lf 3260781) (lf 107763548520490) (lf 10330320810210796666888)) (node (lf 1098979476296319124) (lf 5756068777307456864272) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733373595) (lf 819754099771097132) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528440295481) (lf 9002776794681489833992) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 13356032135) (lf 1153058960071049438) (lf 801717703512834060) (lf 13356032135)) (node (lf 1237135) (lf 10200834072) (lf 1044932977064640562) (lf 1237135)) (node (lf 1630403) (lf 810733705034432536) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 14228553812) (lf 7852597349) (lf 7852597349))) (node (node (lf 1171471) (lf 3195173) (lf 7453286327881157722132) (lf 1171471)) (node (lf 128105521160357) (lf 98967590559788) (lf 1098999263142838332) (lf 128105521160357)) (node (lf 100949364644900102929432590) (lf 954855490448949276) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722712109) (lf 8265123247394833252438) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 46731190542357) (lf 3244369) (lf 90167201726500) (lf 46731190542357)) (node (lf 91277957943849737030778894) (lf 1116999922186387510) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704470319301) (lf 100067639099446) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880275) (lf 114356457701439) (lf 16577880275) (lf 16577880275))) (node (node (lf 12416393353) (lf 3375481) (lf 8117504234619358806058) (lf 12416393353)) (node (lf 135802102669479) (lf 8264843985735028801552) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555767837) (lf 102266124582956) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905641238713) (lf 8560090965708674318344) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 1204357) (lf 16846315739) (lf 990866692060708872) (lf 1204357)) (node (lf 8043618171440365453450) (lf 13087604771) (lf 990893079265738800) (lf 8043618171440365453450)) (node (lf 12416622745) (lf 8855211853688846254096) (lf 12416622745) (lf 12416622745)) (node (lf 1135030266232471708) (lf 9150666019036560490540) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 11342651529) (lf 3195139) (lf 1044942875085570060) (lf 11342651529)) (node (lf 417827) (lf 98966516031516) (lf 990889781804892210) (lf 417827)) (node (lf 8486466157489704943750) (lf 7822194189957278826520) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577798375) (lf 119859250413626) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175854093) (lf 3211569) (lf 107762072518676) (lf 26939175854093)) (node (lf 129205167038635) (lf 98967724777518) (lf 990907379896516690) (lf 129205167038635)) (node (lf 1513271052884099088) (lf 954862087518715932) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175194343) (lf 76973062479884) (lf 16175194343) (lf 16175194343))) (node (node (lf 7822122132367603810436) (lf 3391835) (lf 91263492030502) (lf 7822122132367603810436)) (node (lf 11289920815357025861650) (lf 16107044931) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14430134423) (lf 13825802318) (lf 14430134423) (lf 14430134423)) (node (lf 136905641074869) (lf 8559919828922833928200) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 2483101701) (lf 114852675792889672658419772) (lf 6272631652368769122316) (lf 2483101701)) (node (lf 121506572230805) (lf 98965710462992) (lf 13154222128) (lf 121506572230805)) (node (lf 94905178124558541550600218) (lf 1080962876280012816) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305041) (lf 123156980039726) (lf 15101305041) (lf 15101305041))) (node (node (lf 11476787339) (lf 3195149) (lf 738671705970737172) (lf 11476787339)) (node (lf 125905424130181) (lf 1135014318951071772) (lf 1044936275868319800) (lf 125905424130181)) (node (lf 1908945) (lf 927840489486008344) (lf 1908945) (lf 1908945)) (node (lf 1621361844068098150) (lf 131955623329876) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 114909770817677) (lf 3359035) (lf 8560280123490093989908) (lf 114909770817677)) (node (lf 59926403964965) (lf 1135002774548742190) (lf 8117504252211544850506) (lf 59926403964965)) (node (lf 102158438020455122562727954) (lf 7896134290838605381660) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129722499121) (lf 120952655151152) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12282159251) (lf 3260771) (lf 8560226090190170095654) (lf 12282159251)) (node (lf 101716973740197) (lf 1008926176385433690) (lf 101716973740197) (lf 101716973740197)) (node (lf 2039961) (lf 1080987067146436704) (lf 2039961) (lf 2039961)) (node (lf 7986667575) (lf 882795696045195272) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2617319431) (lf 1007711) (lf 882798994848563212) (lf 2617319431)) (node (lf 516123) (lf 1135014318145765392) (lf 115455969345584) (lf 516123)) (node (lf 516151) (lf 131951059927056) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 1008906384169500726) (lf 1925351) (lf 1925351))) (node (node (lf 95117487743115) (lf 3522841) (lf 801722100888240148) (lf 95117487743115)) (node (lf 127005875364007) (lf 1376323) (lf 990902974870536252) (lf 127005875364007)) (node (lf 981897982089117834) (lf 138548666662936) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742795) (lf 138554572243056) (lf 7315742795) (lf 7315742795))) (node (node (lf 12013707411) (lf 3162443) (lf 90167201628196) (lf 12013707411)) (node (lf 95119165653132) (lf 131953476264048) (lf 1099005860212736104) (lf 95119165653132)) (node (lf 64327135158293) (lf 1080958479844114476) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986913395) (lf 115461875032146) (lf 7986913395) (lf 7986913395))) (node (node (lf 10330428900450345582600) (lf 3375473) (lf 990885382684377130) (lf 10330428900450345582600)) (node (lf 31339772796967) (lf 810731505474273296) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 954862088592457772) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872528070710259515496) (lf 909801896485978120) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 13745036271621) (lf 8658067553) (lf 7674674273965792755724) (lf 13745036271621)) (node (lf 2214830097) (lf 927848735823216664) (lf 909834888814346290) (lf 2214830097)) (node (lf 14295801989) (lf 98967322034200) (lf 14295801989) (lf 14295801989)) (node (lf 7852564517) (lf 16644472952) (lf 7852564517) (lf 7852564517))) (node (node (lf 5301739535) (lf 3326245) (lf 9002812830075578630164) (lf 5301739535)) (node (lf 1044936279962468516) (lf 819749694678155308) (lf 909835989533933638) (lf 1044936279962468516)) (node (lf 131405532717255) (lf 1134999475544096796) (lf 131405532717255) (lf 131405532717255)) (node (lf 110016824881924623630630956) (lf 9298167939321234718810) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10182981046450943836164) (lf 3162451) (lf 107763146260516) (lf 10182981046450943836164)) (node (lf 96218677297294) (lf 927848738104918074) (lf 96218677297294) (lf 96218677297294)) (node (lf 14832803989) (lf 117659825143894) (lf 14832803989) (lf 14832803989)) (node (lf 16309182643) (lf 1098993765584617535) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946378251) (lf 3506553) (lf 945849387484594218) (lf 1946378251)) (node (lf 1107986675685277846) (lf 783718703803252752) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12839492374438441861148) (lf 113261241024556) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249018041) (lf 936823494652952584) (lf 17249018041) (lf 17249018041)))))) (node (node (node (node (node (lf 90117) (lf 8389615723) (lf 909834885995773960) (lf 90117)) (node (lf 6107389979) (lf 3391869) (lf 1098971775352274986) (lf 6107389979)) (node (lf 171527639580696) (lf 927833891879370768) (lf 171527639580696) (lf 171527639580696)) (node (lf 121510733455517) (lf 136350985551916) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 1188963496839159814) (lf 17249050865) (lf 936825693676208140) (lf 1188963496839159814)) (node (lf 10805813401) (lf 1080971123154092056) (lf 107764085784626) (lf 10805813401)) (node (lf 12027736550504854511682) (lf 981877087944785944) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443547813) (lf 1135023666410520660) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731956871) (lf 3309863) (lf 936830091722719252) (lf 9731956871)) (node (lf 32438747504683) (lf 11543273516) (lf 108864805371974) (lf 32438747504683)) (node (lf 8191291231262545068174) (lf 9297933718055750565916) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 107761267105800) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 3342675) (lf 8117504231320823922724) (lf 117108525670547)) (node (lf 62125695688749) (lf 1116999922454822970) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510330671253) (lf 927841590071377974) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727597867093) (lf 5460866824533992112136) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1335431) (lf 2072701) (lf 6051198665889813790732) (lf 1335431)) (node (lf 18143888187405) (lf 136352529055779) (lf 114354578489392) (lf 18143888187405)) (node (lf 16711622825) (lf 95667175669776) (lf 16711622825) (lf 16711622825)) (node (lf 778319) (lf 12081020974) (lf 778319) (lf 778319))) (node (node (lf 2885787659) (lf 3285391) (lf 891789699281633292) (lf 2885787659)) (node (lf 1351717) (lf 878304192388087836) (lf 936849882932019256) (lf 1351717)) (node (lf 1712327) (lf 9150359763266782461976) (lf 1712327) (lf 1712327)) (node (lf 16577781959) (lf 9298167921729048674362) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361882121) (lf 3195187) (lf 891794097328144404) (lf 44531361882121)) (node (lf 8633913991695816810658) (lf 837765199141748782) (lf 120959433277532) (lf 8633913991695816810658)) (node (lf 14027448465) (lf 100066027552796) (lf 14027448465) (lf 14027448465)) (node (lf 16040911055) (lf 90166329212964) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 3318163) (lf 882803394639970342) (lf 1237015)) (node (lf 133603213615283) (lf 963883583041880142) (lf 133603213615283) (lf 133603213615283)) (node (lf 1761493) (lf 16107503728) (lf 1761493) (lf 1761493)) (node (lf 9298276040563618513108) (lf 666607514862911496) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 10000343173) (lf 1153060609606975708) (lf 7674584201973245181964) (lf 10000343173)) (node (lf 121506572181645) (lf 837748699420712976) (lf 108858899480624) (lf 121506572181645)) (node (lf 137451504222362) (lf 8855256889685120040976) (lf 137451504222362) (lf 137451504222362)) (node (lf 876645) (lf 8855364992568851546158) (lf 876645) (lf 876645))) (node (node (lf 1155085) (lf 3457297) (lf 8560027921910960783380) (lf 1155085)) (node (lf 8412526037914533249156) (lf 95668787241006) (lf 115461874925628) (lf 8412526037914533249156)) (node (lf 1663051) (lf 1135006072345427992) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 131955757547606) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 936836693155217544) (lf 3277117) (lf 747687702123823140) (lf 936836693155217544)) (node (lf 26941055082509) (lf 1474627) (lf 8560280156475442823248) (lf 26941055082509)) (node (lf 133604958691475) (lf 8265123215508996046876) (lf 133604958691475) (lf 133604958691475)) (node (lf 111225344864161882050265136) (lf 107764085678130) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 7896026202252887867526) (lf 3228009) (lf 936842186350526506) (lf 7896026202252887867526)) (node (lf 134702322573461) (lf 1135030262339436640) (lf 134702322573461) (lf 134702322573461)) (node (lf 50033349713947) (lf 1135043456814514296) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577880247) (lf 765686707470549000) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10134560903) (lf 2105591) (lf 107761535156236) (lf 10134560903)) (node (lf 86441664369572614215221262) (lf 878297595049787416) (lf 127550597431344) (lf 86441664369572614215221262)) (node (lf 2097312) (lf 9298113855443775946768) (lf 2097312) (lf 2097312)) (node (lf 1925315) (lf 954865387664212026) (lf 1925315) (lf 1925315))) (node (node (lf 95118293049477) (lf 3522845) (lf 936830091722620948) (lf 95118293049477)) (node (lf 8486322024707295297670) (lf 123158389915744) (lf 114356457701436) (lf 8486322024707295297670)) (node (lf 44535523139655) (lf 8855446045267516456984) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943819) (lf 9150548944137946316878) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161240211) (lf 3359055) (lf 107763145867300) (lf 14161240211)) (node (lf 26941189349391) (lf 837769597188259894) (lf 26941189349391) (lf 26941189349391)) (node (lf 14832804051) (lf 837765199477293102) (lf 14832804051) (lf 14832804051)) (node (lf 7986896947) (lf 134153572876383) (lf 7986896947) (lf 7986896947))) (node (node (lf 88520954912905) (lf 3178869) (lf 936856486041747498) (lf 88520954912905)) (node (lf 93696104730989123407855654) (lf 6420169578360718196752) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555817045) (lf 6863008545114027376684) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905775554745) (lf 74774038839304) (lf 136905775554745) (lf 136905775554745))))) (node (node (node (node (lf 90119) (lf 8255266907) (lf 1098986070345678856) (lf 90119)) (node (lf 12550643867) (lf 3383707) (lf 990889780730806320) (lf 12550643867)) (node (lf 136901614297269) (lf 1134999474738790416) (lf 136901614297269) (lf 136901614297269)) (node (lf 139103322218653) (lf 8265096202707324796972) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 9731907719) (lf 17249018081) (lf 76973062193164) (lf 9731907719)) (node (lf 1319065) (lf 92369916755996) (lf 9002920932959310135346) (lf 1319065)) (node (lf 98531217821735768159698950) (lf 1134999475275661336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449944167) (lf 1135039059573309552) (lf 7449944167) (lf 7449944167))) (node (node (lf 13892706443) (lf 3260715) (lf 81371108704276) (lf 13892706443)) (node (lf 90068884532267570048622626) (lf 981891932693938220) (lf 111063828627530) (lf 90068884532267570048622626)) (node (lf 1712209) (lf 7600842270470639566876) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 1098953083654234120) (lf 7584210991) (lf 7584210991))) (node (node (lf 117108525703317) (lf 3359063) (lf 8560280132286187012132) (lf 117108525703317)) (node (lf 1369155862660497452) (lf 14228676692) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1761367) (lf 1080963977402253366) (lf 1761367) (lf 1761367)) (node (lf 139104933028083) (lf 630578718649188360) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1597579) (lf 70926889558125) (lf 666609714691473420) (lf 1597579)) (node (lf 51129237020685) (lf 92368640696336) (lf 134148203708464) (lf 51129237020685)) (node (lf 33539064487979) (lf 9297942718657935556624) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 1135006073821823022) (lf 1827023) (lf 1827023))) (node (node (lf 2885902347) (lf 3178761) (lf 936825695555420172) (lf 2885902347)) (node (lf 1315106069256880132) (lf 954870333855924252) (lf 7748569360841078079544) (lf 1315106069256880132)) (node (lf 1630345) (lf 95667712540696) (lf 1630345) (lf 1630345)) (node (lf 1908841) (lf 123159127523406) (lf 1908841) (lf 1908841))) (node (node (lf 82209907356971112272592904) (lf 3326259) (lf 8560199058696801173524) (lf 82209907356971112272592904)) (node (lf 1417261) (lf 963877534318641198) (lf 134153572876396) (lf 1417261)) (node (lf 1080987069898670224) (lf 116558702215196) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1974385) (lf 90167202013220) (lf 1974385) (lf 1974385))) (node (node (lf 5838675991) (lf 3473761) (lf 91266713354278) (lf 5838675991)) (node (lf 133602945163411) (lf 1080977173353726030) (lf 133602945163411) (lf 133602945163411)) (node (lf 2040023) (lf 1117005968560816206) (lf 2040023) (lf 2040023)) (node (lf 9298262528114529304756) (lf 7674512142180183867400) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 11074117765) (lf 139105000128732) (lf 9002749775282748817420) (lf 11074117765)) (node (lf 990879889489084556) (lf 9664225296) (lf 1098989367538040880) (lf 990879889489084556)) (node (lf 68723570860061) (lf 8855274904083629555728) (lf 68723570860061) (lf 68723570860061)) (node (lf 876579) (lf 9150666020136072118318) (lf 876579) (lf 876579))) (node (node (lf 80999653353768227677749252) (lf 3227925) (lf 765693303735009300) (lf 80999653353768227677749252)) (node (lf 56628540203047) (lf 13087703208) (lf 134153572876348) (lf 56628540203047)) (node (lf 58829979607051) (lf 113259898847256) (lf 58829979607051) (lf 58829979607051)) (node (lf 136905372803241) (lf 131956025983066) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5570207763) (lf 3547567) (lf 8117333094534983532580) (lf 5570207763)) (node (lf 59926672416781) (lf 113262785364046) (lf 9003056057440805912656) (lf 59926672416781)) (node (lf 8043744303020015894674) (lf 98967590600748) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731804368) (lf 13154115644) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 18143619751945) (lf 3178861) (lf 882803394908405802) (lf 18143619751945)) (node (lf 134702322458773) (lf 1135039060579942512) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510733439179) (lf 8264925065921484406828) (lf 121510733439179) (lf 121510733439179)) (node (lf 9150697582724241866934) (lf 8117333079141820743688) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 13355835527) (lf 2056431) (lf 1044912086343614476) (lf 13355835527)) (node (lf 1826977) (lf 107214464548888) (lf 107764085391410) (lf 1826977)) (node (lf 614467) (lf 9298239956233342550032) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 1080966177230815290) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 774704907479523466) (lf 3490079) (lf 1098959680723877908) (lf 774704907479523466)) (node (lf 101716168335497) (lf 138549740404803) (lf 1098993765584617532) (lf 101716168335497)) (node (lf 61028197556295) (lf 819747501627588636) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 9298140914424935563348) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944596496403) (lf 3539279) (lf 945846087204700196) (lf 15944596496403)) (node (lf 61026049777679) (lf 963877534855512118) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510330785989) (lf 1080959579355742254) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846332147) (lf 1044943972181205062) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268876937) (lf 3309941) (lf 107763548913706) (lf 10268876937)) (node (lf 101717107957911) (lf 85771570872336) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398294557) (lf 8264961094718503436332) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018101) (lf 7674647250169005228040) (lf 17249018101) (lf 17249018101))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16980599019) (lf 9002947931467330224136) (lf 77978150488493595035746308)) (node (lf 12550627467) (lf 3506559) (lf 101159096746032) (lf 12550627467)) (node (lf 101717107875993) (lf 94567664025616) (lf 101717107875993) (lf 101717107875993)) (node (lf 9298167940976811344028) (lf 8855446056262632734764) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 11342520453) (lf 2105569) (lf 936856484028481548) (lf 11342520453)) (node (lf 303139) (lf 878297595318222876) (lf 8560235103986494619698) (lf 303139)) (node (lf 15503909063) (lf 6862963498122637312024) (lf 15503909063) (lf 15503909063)) (node (lf 7986798663) (lf 8265096208204882935862) (lf 7986798663) (lf 7986798663))) (node (node (lf 7600842263877932630150) (lf 3457327) (lf 945863683820109844) (lf 7600842263877932630150)) (node (lf 96218878664843) (lf 1116987273641484332) (lf 1044949475913433168) (lf 96218878664843)) (node (lf 62128917192721) (lf 837768497206870044) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449927727) (lf 107761535541260) (lf 7449927727) (lf 7449927727))) (node (node (lf 117108525670533) (lf 3490135) (lf 9003056033251550101540) (lf 117108525670533)) (node (lf 1466419) (lf 15033983072) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248573974) (lf 954865386858905658) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 134706483601589) (lf 7674476113383164837896) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1089541) (lf 68727329235005) (lf 8117234002149041668108) (lf 1089541)) (node (lf 85837127663781805736280084) (lf 774708755769425936) (lf 115461874925616) (lf 85837127663781805736280084)) (node (lf 32439015923739) (lf 927840488949137424) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450695200) (lf 102266258800686) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 10403029131) (lf 3293449) (lf 1044912086612508684) (lf 10403029131)) (node (lf 125905692598437) (lf 1080953531236483100) (lf 9002947957855609290808) (lf 125905692598437)) (node (lf 1908933) (lf 819754098428919832) (lf 1908933) (lf 1908933)) (node (lf 13282196226605860044900) (lf 117661971955796) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 114908697059469) (lf 3522871) (lf 936830093601931284) (lf 114908697059469)) (node (lf 59926672416811) (lf 1080971124630487086) (lf 9002947965552190685254) (lf 59926672416811)) (node (lf 50033618214931) (lf 131951865233436) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129722695761) (lf 13154115632) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268893319) (lf 3162467) (lf 107763280478246) (lf 10268893319)) (node (lf 8929043885775664726162) (lf 1080981571400237142) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1745049) (lf 1117010366607327318) (lf 1745049) (lf 1745049)) (node (lf 8121147447) (lf 9002677715489687502856) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13221798021) (lf 1056879) (lf 765688905688498188) (lf 13221798021)) (node (lf 778273) (lf 1080971122617221136) (lf 114356457701424) (lf 778273)) (node (lf 11658900734477227884572) (lf 117657408552976) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1990885) (lf 927841590876684342) (lf 1990885) (lf 1990885))) (node (node (lf 9887652997285959254020) (lf 3375385) (lf 7453250299084138692628) (lf 9887652997285959254020)) (node (lf 96218610196615) (lf 107214867333178) (lf 990900775847247932) (lf 96218610196615)) (node (lf 129207314800843) (lf 123155503644696) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 136354475212896) (lf 1925227) (lf 1925227))) (node (node (lf 5570453523) (lf 3260743) (lf 936838887815643172) (lf 5570453523)) (node (lf 59927477723149) (lf 123157383241824) (lf 1044956067077619804) (lf 59927477723149)) (node (lf 1744981) (lf 927836092513239084) (lf 1744981) (lf 1744981)) (node (lf 1153054011731804368) (lf 111063828348991) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10330428900450345598996) (lf 3309933) (lf 891806189405831210) (lf 10330428900450345598996)) (node (lf 1098977826827436180) (lf 756688309945827344) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 138003407855819) (lf 837768498280611884) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926621122665) (lf 74770817613832) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 7305658333200028598407) (lf 2105473) (lf 882803392895139852) (lf 7305658333200028598407)) (node (lf 999887088542466190) (lf 10939990040) (lf 97863783120946) (lf 999887088542466190)) (node (lf 1663171) (lf 85772107743256) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 14631207002) (lf 7047258149) (lf 7047258149))) (node (node (lf 1140973579) (lf 3227941) (lf 7674647256766074994708) (lf 1140973579)) (node (lf 128104447385737) (lf 107214464712748) (lf 127550597431356) (lf 128104447385737)) (node (lf 114912858300615) (lf 1008898685977493532) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930661) (lf 9150566962934502342742) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10182728842672787832836) (lf 3260753) (lf 945863684893851684) (lf 10182728842672787832836)) (node (lf 96218744414351) (lf 1135007172595253302) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319253) (lf 102266662355002) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880243) (lf 114356457824336) (lf 16577880243) (lf 16577880243))) (node (node (lf 6789122479188201341064) (lf 3408249) (lf 8560226092389193351210) (lf 6789122479188201341064)) (node (lf 100617327796375) (lf 8855139796094808195088) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 8264979109117012951084) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114361) (lf 801715507710803976) (lf 16712114361) (lf 16712114361))))) (node (node (node (node (lf 1335429) (lf 16846315707) (lf 9003001974662858768392) (lf 1335429)) (node (lf 1286173) (lf 107214061027363) (lf 101162317971504) (lf 1286173)) (node (lf 16711622837) (lf 9150359758868735950864) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 9298239971626505338924) (lf 1826911) (lf 1826911))) (node (node (lf 6198790635083801870468) (lf 3219847) (lf 107761535647756) (lf 6198790635083801870468)) (node (lf 1351843) (lf 107214464581660) (lf 9003001997752602951730) (lf 1351843)) (node (lf 14027382981) (lf 7895981166252251250712) (lf 14027382981) (lf 14027382981)) (node (lf 15638257863) (lf 131953878499386) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898509) (lf 3244337) (lf 1098986071150985236) (lf 44531361898509)) (node (lf 102816082649227) (lf 98967723991086) (lf 1044950575425060946) (lf 102816082649227)) (node (lf 12396716473473078771728) (lf 981883685282988060) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194319) (lf 81368088805396) (lf 16175194319) (lf 16175194319))) (node (node (lf 7822230220957885309074) (lf 3440987) (lf 107763279986726) (lf 7822230220957885309074)) (node (lf 102816619602099) (lf 16107724912) (lf 102816619602099) (lf 102816619602099)) (node (lf 16577650887) (lf 14228455508) (lf 16577650887) (lf 16577650887)) (node (lf 139104664461525) (lf 630578721870413832) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1409392645) (lf 114852675792889672658288700) (lf 738667307924226060) (lf 1409392645)) (node (lf 121506572230797) (lf 98966986424336) (lf 134153572876336) (lf 121506572230797)) (node (lf 102816351084699) (lf 1135006071808557072) (lf 102816351084699) (lf 102816351084699)) (node (lf 17248821469) (lf 131953073193006) (lf 17248821469) (lf 17248821469))) (node (node (lf 13624270987) (lf 3244301) (lf 738671706776043540) (lf 13624270987)) (node (lf 125906229502117) (lf 94569274638371) (lf 1098979471933669432) (lf 125906229502117)) (node (lf 1712265) (lf 963869286505037848) (lf 1712265) (lf 1712265)) (node (lf 1621361844068098148) (lf 136353669906516) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 720655664502898824) (lf 3506491) (lf 990873289130475540) (lf 720655664502898824)) (node (lf 33538124898317) (lf 107214598996022) (lf 8560226109981379395658) (lf 33538124898317)) (node (lf 102158438020456222074355730) (lf 8043735265026314502172) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 70926084153393) (lf 127550328922160) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 14429642899) (lf 3309923) (lf 936839989206581286) (lf 14429642899)) (node (lf 101716973740181) (lf 1135026963804553306) (lf 101716973740181) (lf 101716973740181)) (node (lf 1117015867253227672) (lf 1117015864165466208) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16712130791) (lf 7674584199774221926408) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4764803079) (lf 974943) (lf 8560054939110678544396) (lf 4764803079)) (node (lf 778267) (lf 878287699444989976) (lf 1098993765584617520) (lf 778267)) (node (lf 516143) (lf 136349106503696) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 1080963978207559734) (lf 1990887) (lf 1990887))) (node (node (lf 95118293049483) (lf 3326235) (lf 81367887380500) (lf 95118293049483)) (node (lf 6715398561535624495238) (lf 1597608) (lf 111057922768956) (lf 6715398561535624495238)) (node (lf 1053955576127045770) (lf 7896134288639582126104) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742763) (lf 138555109113976) (lf 7315742763) (lf 7315742763))) (node (node (lf 14161191059) (lf 3195211) (lf 801730900873592868) (lf 14161191059)) (node (lf 11611226252) (lf 131953475846211) (lf 11611226252) (lf 11611226252)) (node (lf 64327672045589) (lf 1116987276863143980) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255348851) (lf 120959433171036) (lf 8255348851) (lf 8255348851))) (node (node (lf 84122774184073) (lf 3457393) (lf 1044928579018129450) (lf 84122774184073)) (node (lf 31339772698647) (lf 6715299469142098378768) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675162) (lf 963869287847215148) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710259515448) (lf 936823494652854280) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 9739988966106397196292) (lf 8658034801) (lf 828739304498331660) (lf 9739988966106397196292)) (node (lf 6509830173) (lf 963859940656201752) (lf 936856486578618418) (lf 6509830173)) (node (lf 1026937276495052932) (lf 819747501359153176) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443580645) (lf 16912908412) (lf 16443580645) (lf 16443580645))) (node (node (lf 5301723147) (lf 3162407) (lf 7674674278363839266836) (lf 5301723147)) (node (lf 1044928033423917192) (lf 878301994438541356) (lf 936857587298205766) (lf 1044928033423917192)) (node (lf 113813078204559) (lf 810742501396021276) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429734148749317144620) (lf 9298240000213807661152) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10182981046451145187332) (lf 3195219) (lf 1098986072224727076) (lf 10182981046451145187332)) (node (lf 130853629149350) (lf 963877535123947578) (lf 130853629149350) (lf 130853629149350)) (node (lf 16443416773) (lf 123157383282784) (lf 16443416773) (lf 16443416773)) (node (lf 9224480056519836713138) (lf 1044956066809110620) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3959660571) (lf 3539321) (lf 8560280135584721895466) (lf 3959660571)) (node (lf 1107986675685179542) (lf 98967321968656) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123709890978005) (lf 116559775957036) (lf 123709890978005) (lf 123709890978005)) (node (lf 16712016057) (lf 990866690986704904) (lf 16712016057) (lf 16712016057)))))) (node (node (node (node (node (lf 155653) (lf 8389615707) (lf 945863683014803464) (lf 155653)) (node (lf 85232590957988797898440714) (lf 3416479) (lf 828760191729549360) (lf 85232590957988797898440714)) (node (lf 12416639157) (lf 1008898685172187152) (lf 12416639157) (lf 12416639157)) (node (lf 139103053766813) (lf 138550008840236) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 1188963496839159812) (lf 17249050849) (lf 945832893065166860) (lf 1188963496839159812)) (node (lf 10805813393) (lf 1116999920173121560) (lf 1098986073164251186) (lf 10805813393)) (node (lf 12027664488512300269574) (lf 1008898685709058072) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15369543845) (lf 1008926175378800730) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745239183) (lf 3162411) (lf 945837291111677972) (lf 11745239183)) (node (lf 32438747488267) (lf 13087637548) (lf 1098987173883838534) (lf 32438747488267)) (node (lf 8781650092566125297806) (lf 810743600907665436) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211051) (lf 891787499385962504) (lf 7584211051) (lf 7584211051))) (node (node (lf 117110136283283) (lf 3375445) (lf 8560226089090658467876) (lf 117110136283283)) (node (lf 62125695688721) (lf 1135009371618508858) (lf 62125695688721) (lf 62125695688721)) (node (lf 134705007206549) (lf 954863187835650102) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724936103172250681444) (lf 6051162634893771505672) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 1597575) (lf 68727732084845) (lf 6272559594774731063308) (lf 1597575)) (node (lf 33537319477269) (lf 878285499884830736) (lf 120952453562416) (lf 33537319477269)) (node (lf 16711622809) (lf 8264925050528321617936) (lf 16711622809) (lf 16711622809)) (node (lf 1843423) (lf 927840490962403374) (lf 1843423) (lf 1843423))) (node (node (lf 5033271307) (lf 3293443) (lf 8560199054298754662412) (lf 5033271307)) (node (lf 1315075282931302404) (lf 10940022812) (lf 990893079265771576) (lf 1315075282931302404)) (node (lf 15638077639) (lf 9297933715856727310360) (lf 15638077639) (lf 15638077639)) (node (lf 16577781927) (lf 116562057658446) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398541) (lf 3227955) (lf 9002902902068126203924) (lf 44533509398541)) (node (lf 8633859947400709554314) (lf 878304193596047406) (lf 1098999268511744092) (lf 8633859947400709554314)) (node (lf 132506252353743) (lf 102265050841116) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040911023) (lf 107763146154020) (lf 16040911023) (lf 16040911023))) (node (node (lf 1677910035) (lf 3375457) (lf 9002812839971183280166) (lf 1677910035)) (node (lf 133602810945683) (lf 981897981551394894) (lf 133602810945683) (lf 133602810945683)) (node (lf 1843415) (lf 16644374648) (lf 1843415) (lf 1843415)) (node (lf 9298276040563618513076) (lf 6567707497755597504520) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 11074084997) (lf 140754468946164) (lf 8117306059743079727116) (lf 11074084997)) (node (lf 720662262378037388) (lf 837759150552727568) (lf 936859778536783920) (lf 720662262378037388)) (node (lf 1126002723126591642) (lf 9297978747454954586128) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 876647) (lf 8265096203806836424750) (lf 876647) (lf 876647))) (node (node (lf 15944059559947) (lf 3522833) (lf 738671709997269012) (lf 15944059559947)) (node (lf 8412526040113556504708) (lf 107214062026798) (lf 120959433146428) (lf 8412526040113556504708)) (node (lf 58829979639883) (lf 100065759117336) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175145189) (lf 136353804124246) (lf 16175145189) (lf 16175145189))) (node (node (lf 1204243) (lf 3309885) (lf 765702099828031524) (lf 1204243)) (node (lf 59926672416805) (lf 1597620) (lf 990906274479308880) (lf 59926672416805)) (node (lf 133605361377491) (lf 9298140883638609985564) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279995991998988336) (lf 1098976173398417458) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1253401) (lf 3260777) (lf 990885382684278826) (lf 1253401)) (node (lf 101716973625493) (lf 1135030264486920288) (lf 101716973625493) (lf 101716973625493)) (node (lf 67626072629275) (lf 810743601981407276) (lf 67626072629275) (lf 67626072629275)) (node (lf 16577781975) (lf 882798994580127752) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11208302727) (lf 2105583) (lf 891789696731316236) (lf 11208302727)) (node (lf 1319067) (lf 98966247333912) (lf 1099005860212703280) (lf 1319067)) (node (lf 17181376672) (lf 9298140877041540218896) (lf 17181376672) (lf 17181376672)) (node (lf 1990851) (lf 963872586918969402) (lf 1990851) (lf 1990851))) (node (node (lf 6346382602072256233604) (lf 3359007) (lf 990873288056373268) (lf 6346382602072256233604)) (node (lf 101716168335525) (lf 131952670957680) (lf 1098992666072973372) (lf 101716168335525)) (node (lf 44535523139599) (lf 774711505353801756) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943787) (lf 8265123242996786741326) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161436819) (lf 3440975) (lf 891802890870947876) (lf 14161436819)) (node (lf 61026184060971) (lf 878304194132918326) (lf 61026184060971) (lf 61026184060971)) (node (lf 14295916741) (lf 11678318638) (lf 14295916741) (lf 14295916741)) (node (lf 8255332403) (lf 909835982755938374) (lf 8255332403) (lf 8255332403))) (node (node (lf 101715631349909) (lf 3195253) (lf 945863685296504874) (lf 101715631349909)) (node (lf 93696104730989123407855638) (lf 810733704497561616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 100067101294636) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712130793) (lf 1098953083654111240) (lf 16712130793) (lf 16712130793))))) (node (node (node (node (lf 155655) (lf 8255266875) (lf 9002920909869565952008) (lf 155655)) (node (lf 14698127515) (lf 3408255) (lf 1044932977064558640) (lf 14698127515)) (node (lf 12416639145) (lf 6420241635954756255760) (lf 12416639145) (lf 12416639145)) (node (lf 139103053717661) (lf 9150539918246993887276) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 11342520455) (lf 2105593) (lf 1098955282677465100) (lf 11342520455)) (node (lf 1319057) (lf 92369446264860) (lf 7748569357542543196210) (lf 1319057)) (node (lf 14430101703) (lf 6420241640352802766872) (lf 14430101703) (lf 14430101703)) (node (lf 7986815079) (lf 117659958689846) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745222791) (lf 3309867) (lf 891820488291565588) (lf 11745222791)) (node (lf 90068884478223274941366282) (lf 1008900885470511148) (lf 1098989372907094090) (lf 90068884478223274941366282)) (node (lf 62128917192783) (lf 8264925057125391384604) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449960527) (lf 1098953083654496264) (lf 7449960527) (lf 7449960527))) (node (node (lf 99516071190661) (lf 3408215) (lf 990882085223497764) (lf 99516071190661)) (node (lf 11216124826914795126800) (lf 14362894422) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 65426781003847) (lf 1116992774421282870) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641320629) (lf 882782501905465352) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 1335443) (lf 70926889558077) (lf 882786900220477452) (lf 1335443)) (node (lf 51131384569877) (lf 92369916657680) (lf 108864805060656) (lf 51131384569877)) (node (lf 33539064487963) (lf 819754097892048912) (lf 33539064487963) (lf 33539064487963)) (node (lf 1843297) (lf 100067235512366) (lf 1843297) (lf 1843297))) (node (node (lf 5033385995) (lf 3211529) (lf 9002947933666353479692) (lf 5033385995)) (node (lf 10773348923200854310916) (lf 963877533110681628) (lf 8117504242315940200504) (lf 10773348923200854310916)) (node (lf 1712325) (lf 7600842268271616311320) (lf 1712325) (lf 1712325)) (node (lf 66528037642343) (lf 131955220676686) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 82209907429036952849072140) (lf 3359031) (lf 7748569341049868779540) (lf 82209907429036952849072140)) (node (lf 26941055131685) (lf 981891932828155950) (lf 8117504250012521594950) (lf 26941055131685)) (node (lf 1728595) (lf 117658213859356) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 107763548807210) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691175955) (lf 3490145) (lf 909834888009039910) (lf 3691175955)) (node (lf 133603213598867) (lf 1135020368882270286) (lf 133603213598867) (lf 133603213598867)) (node (lf 1761433) (lf 1008922876038611028) (lf 1761433) (lf 1761433)) (node (lf 9298276040562678857908) (lf 8117233999950018412552) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 13221601413) (lf 140754468896988) (lf 747674507984289804) (lf 13221601413)) (node (lf 990878240020267148) (lf 13087408144) (lf 945870276460675120) (lf 990878240020267148)) (node (lf 68723570745373) (lf 9297996761853464100880) (lf 68723570745373) (lf 68723570745373)) (node (lf 106994141370981130044981282) (lf 9298239972726016966702) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9887580933094851559428) (lf 3277077) (lf 6567806583544469602324) (lf 9887580933094851559428)) (node (lf 10847144907794593103878) (lf 100066832859171) (lf 909835981346619452) (lf 10847144907794593103878)) (node (lf 12175328519692063694914) (lf 116558433779736) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175145129) (lf 136354072559706) (lf 16175145129) (lf 16175145129))) (node (node (lf 3422740499) (lf 3162439) (lf 765702103854563364) (lf 3422740499)) (node (lf 33538124849165) (lf 116561320247380) (lf 1098992666073202768) (lf 33538124849165)) (node (lf 8929188018558074372242) (lf 819749701456150572) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753663541480) (lf 108858027065404) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 31337759285257) (lf 3195245) (lf 9002812842170206535722) (lf 31337759285257)) (node (lf 828761849185206420) (lf 1135043456478969976) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 138003542139091) (lf 9150368781461153497132) (lf 138003542139091) (lf 138003542139091)) (node (lf 2039929) (lf 8560054936911655288840) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11208417415) (lf 2023663) (lf 76973062094860) (lf 11208417415)) (node (lf 1269911) (lf 878301993096364056) (lf 936846584397135922) (lf 1269911)) (node (lf 680003) (lf 756690509505986584) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 1135009372759359546) (lf 1876069) (lf 1876069))) (node (node (lf 774704907278172292) (lf 3522847) (lf 801722101559345172) (lf 774704907278172292)) (node (lf 128105521160359) (lf 138551552704636) (lf 1044956066809086012) (lf 128105521160359)) (node (lf 43435743043599) (lf 837761900137103388) (lf 43435743043599) (lf 43435743043599)) (node (lf 1126030764498567338) (lf 9150593983432754987092) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 46730922074131) (lf 3178833) (lf 990882084149493796) (lf 46730922074131)) (node (lf 91277957943850287122169870) (lf 1008913531129298998) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134705007206611) (lf 1116988376374771758) (lf 134705007206611) (lf 134705007206611)) (node (lf 16443662547) (lf 108858899685446) (lf 16443662547) (lf 16443662547))) (node (node (lf 12416393365) (lf 3342709) (lf 1098986072627380266) (lf 12416393365)) (node (lf 135802102669491) (lf 7822122127965194256400) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 9150404810258172526636) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956283577) (lf 7748434226463977652232) (lf 141303956283577) (lf 141303956283577))))) (node (node (node (node (lf 1106053) (lf 16980599003) (lf 9002956938666584981512) (lf 1106053)) (node (lf 14698111115) (lf 3539327) (lf 107764488011824) (lf 14698111115)) (node (lf 136901614297257) (lf 7600833256674315042832) (lf 136901614297257) (lf 136901614297257)) (node (lf 1135030266232520860) (lf 9150593961442522431532) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 10268844169) (lf 3162371) (lf 945863683283238924) (lf 10268844169)) (node (lf 319523) (lf 98966515769372) (lf 945853785531105330) (lf 319523)) (node (lf 14430036103) (lf 94568200896536) (lf 14430036103) (lf 14430036103)) (node (lf 6912794663) (lf 8265123229802647207990) (lf 6912794663) (lf 6912794663))) (node (node (lf 1187857) (lf 3506479) (lf 990899680093896724) (lf 1187857)) (node (lf 129204361732267) (lf 1135014320024813612) (lf 114362363510864) (lf 129204361732267)) (node (lf 1513271053890756686) (lf 12080873500) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7449731119) (lf 891789698409218060) (lf 7449731119) (lf 7449731119))) (node (node (lf 117110136348821) (lf 3539287) (lf 1098968476817391652) (lf 117110136348821)) (node (lf 63225878470707) (lf 16107044899) (lf 63225878470707) (lf 63225878470707)) (node (lf 14430134471) (lf 1080966176425508922) (lf 14430134471) (lf 14430134471)) (node (lf 139104933028069) (lf 7748263089678137262088) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 872488965) (lf 68726792364093) (lf 8559955859918876213260) (lf 872488965)) (node (lf 85837127663781805736280076) (lf 783715955024183312) (lf 120959433146416) (lf 85837127663781805736280076)) (node (lf 67623924949019) (lf 981883684477681680) (lf 67623924949019) (lf 67623924949019)) (node (lf 106390194929471084095471648) (lf 8264979110216524578862) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 11476770955) (lf 3326217) (lf 9003056020057410568204) (lf 11476770955)) (node (lf 99517145063557) (lf 1080971123422527516) (lf 990893080339775544) (lf 99517145063557)) (node (lf 1613961) (lf 837768496938434584) (lf 1613961) (lf 1613961)) (node (lf 1621357445551800420) (lf 119860995244116) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 88520417976457) (lf 3178809) (lf 9002947938064399990804) (lf 88520417976457)) (node (lf 33538124898341) (lf 1116988376039227438) (lf 990900776921169990) (lf 33538124898341)) (node (lf 102158438020456222141603906) (lf 136349911810076) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129722695729) (lf 114354578513968) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12282175639) (lf 3195235) (lf 7674737338654227218470) (lf 12282175639)) (node (lf 8929061900174174208146) (lf 1135024766928781398) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2040033) (lf 1135024765116842070) (lf 2040033) (lf 2040033)) (node (lf 7986896951) (lf 738665108900970504) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1105927) (lf 1056863) (lf 6789167508031340363788) (lf 1105927)) (node (lf 221207) (lf 1116999919636250640) (lf 1098992666072973360) (lf 221207)) (node (lf 1423205656064000028) (lf 119856431841296) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 1876163) (lf 954863188640956470) (lf 1876163) (lf 1876163))) (node (node (lf 9887652997286160605188) (lf 3424537) (lf 7674611227969055965204) (lf 9887652997286160605188)) (node (lf 127005338443943) (lf 1376291) (lf 108858899480636) (lf 127005338443943)) (node (lf 120410416439435) (lf 131951596797976) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449976939) (lf 138553498501216) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 3293511) (lf 990882084149395492) (lf 10134659219)) (node (lf 95119232770189) (lf 123158390014048) (lf 9003056064037875679324) (lf 95119232770189)) (node (lf 64327672045651) (lf 954857690277511212) (lf 64327672045651) (lf 64327672045651)) (node (lf 140753663492304) (lf 111063828521034) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 10330428896601853558792) (lf 3342701) (lf 909820588183748650) (lf 10330428896601853558792)) (node (lf 1098979476296204436) (lf 6346364587667236257808) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 120410684874907) (lf 12081004588) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528306077753) (lf 107761266720776) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1122313) (lf 8658067577) (lf 9002812825677532119052) (lf 1122313)) (node (lf 1318945) (lf 10201096216) (lf 1098976173398392882) (lf 1318945)) (node (lf 1728707) (lf 774711505085366296) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 15033860192) (lf 7852630117) (lf 7852630117))) (node (node (lf 1140973575) (lf 3260709) (lf 7748434233061047418900) (lf 1140973575)) (node (lf 128105521160329) (lf 819749693805658147) (lf 1099005860212703292) (lf 128105521160329)) (node (lf 131405666967755) (lf 1080956280015552540) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930605) (lf 9298140915524447191126) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10182981046451145187346) (lf 3293521) (lf 990899681167638564) (lf 10182981046451145187346)) (node (lf 131403384971431) (lf 1135014320695902262) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832804037) (lf 1474728) (lf 14832804037) (lf 14832804037)) (node (lf 16846315731) (lf 1044950569250971730) (lf 16846315731) (lf 16846315731))) (node (node (lf 1269787) (lf 3424633) (lf 936842188229836842) (lf 1269787)) (node (lf 828762948696850582) (lf 9297861653864642740240) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725718556701) (lf 8855274919476792344620) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249018089) (lf 9002812823478508863496) (lf 17249018089) (lf 17249018089))))) (node (node (node (node (lf 1597573) (lf 16846250203) (lf 1044909887589253128) (lf 1597573)) (node (lf 15944730714125) (lf 107214866432035) (lf 1098979471933243440) (lf 15944730714125)) (node (lf 101716973658265) (lf 9297933711458680799248) (lf 101716973658265) (lf 101716973658265)) (node (lf 794719) (lf 9298276000423524368428) (lf 794719) (lf 794719))) (node (node (lf 1138699) (lf 3227907) (lf 1098986070614114316) (lf 1138699)) (node (lf 1368227) (lf 819744752848519196) (lf 1044932977333436466) (lf 1368227)) (node (lf 1630405) (lf 8043555118842196099096) (lf 1630405) (lf 1630405)) (node (lf 15638257831) (lf 136351925076026) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854089) (lf 3309873) (lf 7674737328758622568468) (lf 26939175854089)) (node (lf 129205167055019) (lf 107214464729134) (lf 115461875138642) (lf 129205167055019)) (node (lf 1513271053890756624) (lf 1008905283047260188) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175194287) (lf 107762072412180) (lf 16175194287) (lf 16175194287))) (node (node (lf 7822230218758660702340) (lf 3490139) (lf 936839987327270950) (lf 7822230218758660702340)) (node (lf 100617462112403) (lf 16643981379) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804116164807) (lf 14362673238) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461493) (lf 9002641686692668473352) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2483134469) (lf 114852675792889672121417788) (lf 738667308729532428) (lf 2483134469)) (node (lf 88521223348365) (lf 98965710725136) (lf 936857579513495600) (lf 88521223348365)) (node (lf 102816283967642) (lf 6863008529720864587792) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101304993) (lf 136351119769646) (lf 15101304993) (lf 15101304993))) (node (node (lf 11476885643) (lf 3260685) (lf 882795696850501652) (lf 11476885643)) (node (lf 6641602578041397330052) (lf 94569275613228) (lf 108864805060668) (lf 6641602578041397330052)) (node (lf 15638077577) (lf 981883685014552600) (lf 15638077577) (lf 15638077577)) (node (lf 136905372803303) (lf 138552693194836) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7674566190327676371080) (lf 3522875) (lf 1044916484659019796) (lf 7674566190327676371080)) (node (lf 59927477723179) (lf 102266662314042) (lf 1098989367538319434) (lf 59927477723179)) (node (lf 120410953392339) (lf 8265096193911231774748) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129454063665) (lf 7248273456) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282159239) (lf 3342691) (lf 828755793683021866) (lf 12282159239)) (node (lf 134702591025331) (lf 1135026965952036954) (lf 134702591025331) (lf 134702591025331)) (node (lf 1794139) (lf 1135030262674980960) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 8560027915313891016712) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 4764852231) (lf 909375) (lf 765688909715030028) (lf 4764852231)) (node (lf 188431) (lf 107213659242520) (lf 1044956066809086000) (lf 188431)) (node (lf 1507488) (lf 138548129792016) (lf 1507488) (lf 1507488)) (node (lf 1892547) (lf 1135007173736103990) (lf 1892547) (lf 1892547))) (node (node (lf 86321394720901) (lf 3375389) (lf 107762072027156) (lf 86321394720901)) (node (lf 8486322024707362447522) (lf 113262785265742) (lf 1098989367538040892) (lf 8486322024707362447522)) (node (lf 1053962173196812426) (lf 8265096191712208519192) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255266891) (lf 7896161339924160348238) (lf 8255266891) (lf 8255266891))) (node (node (lf 12013723795) (lf 3244363) (lf 9002812838871671652388) (lf 12013723795)) (node (lf 11611177100) (lf 131954483036272) (lf 11611177100) (lf 11611177100)) (node (lf 1531287651155091538) (lf 1135001675372658732) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 7852679251) (lf 127556503011423) (lf 7852679251) (lf 7852679251))) (node (node (lf 101715094462613) (lf 3482023) (lf 93465736609834) (lf 101715094462613)) (node (lf 65424767508519) (lf 83572547584016) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956933029609626) (lf 1008905284121002028) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872496543863466164280) (lf 945830694041813000) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 9739988966106397196292) (lf 8658034785) (lf 107761535254540) (lf 9739988966106397196292)) (node (lf 2214797329) (lf 963877532842246168) (lf 945863685833375794) (lf 2214797329)) (node (lf 1630279) (lf 837761899868667928) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 1008919578309034062) (lf 15638241477) (lf 15638241477))) (node (node (lf 5301723143) (lf 3211559) (lf 107762072125460) (lf 5301723143)) (node (lf 1044936279962468488) (lf 878304193461829676) (lf 945864786552963142) (lf 1044936279962468488)) (node (lf 131405532717199) (lf 94568469331996) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429788193594314407980) (lf 630578720997998600) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 86321931657363) (lf 3227987) (lf 891802893421166628) (lf 86321931657363)) (node (lf 130853629149326) (lf 981891933633462330) (lf 130853629149326) (lf 130853629149326)) (node (lf 14295802005) (lf 131953476305008) (lf 14295802005) (lf 14295802005)) (node (lf 2007157) (lf 120953527591004) (lf 2007157) (lf 2007157))) (node (node (lf 6107144219) (lf 3187075) (lf 990885383758381098) (lf 6107144219)) (node (lf 1107986125593821334) (lf 819747500822282256) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139103322218715) (lf 119858310889516) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445854497302812360888) (lf 1044909887320457224) (lf 9445854497302812360888) (lf 9445854497302812360888)))))) (node (node (node (node (node (lf 286725) (lf 8389615675) (lf 990899679288590344) (lf 286725)) (node (lf 10537361555) (lf 3539325) (lf 107764085309488) (lf 10537361555)) (node (lf 101717107974313) (lf 1080956279210246160) (lf 101717107974313) (lf 101717107974313)) (node (lf 139103322218709) (lf 8265069181109560524844) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 84122371432583) (lf 2105597) (lf 990868890009960460) (lf 84122371432583)) (node (lf 1319069) (lf 1134996726496591896) (lf 8117459203021131530290) (lf 1319069)) (node (lf 12027736546106338197510) (lf 1080956279747117080) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1099005867796758692) (lf 1080987067951743072) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 13892722831) (lf 3195179) (lf 990873288056471572) (lf 13892722831)) (node (lf 58827026554891) (lf 927848737165393964) (lf 945866985576218698) (lf 58827026554891)) (node (lf 8781650092566125265038) (lf 6715398554930970476572) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211047) (lf 1044909887320743944) (lf 7584211047) (lf 7584211047))) (node (node (lf 86321931657349) (lf 3424597) (lf 936838889694953508) (lf 86321931657349)) (node (lf 62125695672337) (lf 1135014320964337722) (lf 62125695672337) (lf 62125695672337)) (node (lf 134704470204565) (lf 963870387090407478) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724918087124272316500) (lf 6272523563778688778248) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 1204363) (lf 68727732084797) (lf 666609713886167052) (lf 1204363)) (node (lf 33537319477261) (lf 734172510832263184) (lf 127550328635440) (lf 33537319477261)) (node (lf 9150418326558640242840) (lf 8855220860888101011472) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1827035) (lf 1008905284255219758) (lf 1827035) (lf 1827035))) (node (node (lf 2885804043) (lf 3318163) (lf 8117504218126684389388) (lf 2885804043)) (node (lf 1315106069726666786) (lf 13087506460) (lf 101162318004280) (lf 1315106069726666786)) (node (lf 14027382921) (lf 810743600639229976) (lf 14027382921) (lf 14027382921)) (node (lf 15503777959) (lf 117661569302606) (lf 15503777959) (lf 15503777959))) (node (node (lf 26940249612297) (lf 3277107) (lf 7674755343157132083220) (lf 26940249612297)) (node (lf 8633913990596238000266) (lf 13087653934) (lf 127556503044200) (lf 8633913990596238000266)) (node (lf 16175079633) (lf 9297996768450533867548) (lf 16175079633) (lf 16175079633)) (node (lf 16040714415) (lf 891802892548751396) (lf 16040714415) (lf 16040714415))) (node (node (lf 1677910023) (lf 3408225) (lf 107763280085030) (lf 1677910023)) (node (lf 102816619585683) (lf 1008919579315667022) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711950551) (lf 16912810108) (lf 16711950551) (lf 16711950551)) (node (lf 9298276040563618382004) (lf 666607515668217864) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 13221568645) (lf 1153060609606975708) (lf 8560027917512914272268) (lf 13221568645)) (node (lf 8117288054694580748428) (lf 837748700024881168) (lf 990902974870536240) (lf 8117288054694580748428)) (node (lf 33539064438813) (lf 102264245534736) (lf 33539064438813) (lf 33539064438813)) (node (lf 942183) (lf 8855446057362144362542) (lf 942183) (lf 942183))) (node (node (lf 15944059559941) (lf 3178773) (lf 747678906030800916) (lf 15944059559941)) (node (lf 1368103) (lf 12080971811) (lf 127556503011388) (lf 1368103)) (node (lf 50033081278475) (lf 8855256894083166552088) (lf 50033081278475) (lf 50033081278475)) (node (lf 15638241449) (lf 138552827412566) (lf 15638241449) (lf 15638241449))) (node (node (lf 1812111379) (lf 3326269) (lf 765702100633337892) (lf 1812111379)) (node (lf 33538393350157) (lf 113261777895459) (lf 9003002014245277368400) (lf 33538393350157)) (node (lf 120410953375891) (lf 9298167905236374257692) (lf 120410953375891) (lf 120410953375891)) (node (lf 111225898279995991730552880) (lf 1098976173398679602) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 13745439023113) (lf 3309929) (lf 93465736511530) (lf 13745439023113)) (node (lf 134702591025317) (lf 1117024662070427760) (lf 134702591025317) (lf 134702591025317)) (node (lf 104576584825608357357961242) (lf 6715398563727063498796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 7674611221371986198536) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13355786375) (lf 2105567) (lf 936825693676109836) (lf 13355786375)) (node (lf 1319063) (lf 98966986489880) (lf 134148204101680) (lf 1319063)) (node (lf 1597507) (lf 8855446040869469945872) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 981886985428484154) (lf 1990819) (lf 1990819))) (node (node (lf 702640716170477700) (lf 3440927) (lf 1044916484390125588) (lf 702640716170477700)) (node (lf 92919941079177) (lf 131954482937968) (lf 990907372917112892) (lf 92919941079177)) (node (lf 61028331806791) (lf 783718704608559132) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846250187) (lf 8043744303011894837332) (lf 16846250187) (lf 16846250187))) (node (node (lf 7748434236364146507923) (lf 3457359) (lf 909817289648865316) (lf 7748434236364146507923)) (node (lf 26941189316623) (lf 13087719478) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443416787) (lf 927837192024866862) (lf 16443416787) (lf 16443416787)) (node (lf 7718199347) (lf 945864779774967878) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805780629) (lf 3228021) (lf 990899681570291754) (lf 10805780629)) (node (lf 93696104730989123407757334) (lf 6715317483540607893520) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 7600878308063751618604) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905775456441) (lf 801715504489578504) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 155659) (lf 8255135803) (lf 8117504215927661133832) (lf 155659)) (node (lf 12550627475) (lf 3441023) (lf 97863783039024) (lf 12550627475)) (node (lf 12416639129) (lf 810742500590714896) (lf 12416639129) (lf 12416639129)) (node (lf 1135030266232520916) (lf 9150548925446248644652) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 84122371432581) (lf 17248952545) (lf 891820487754694668) (lf 84122371432581)) (node (lf 15100813457) (lf 107213659275292) (lf 8117504239017405317170) (lf 15100813457)) (node (lf 15503843527) (lf 810742501127585816) (lf 15503843527) (lf 15503843527)) (node (lf 7047274567) (lf 123157516910646) (lf 7047274567) (lf 7047274567))) (node (node (lf 13892706439) (lf 3326251) (lf 909834886801080340) (lf 13892706439)) (node (lf 90068884532266470469812234) (lf 1008913530458210348) (lf 945870284111102032) (lf 90068884532266470469812234)) (node (lf 53331750412305) (lf 8855220867485170778140) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449960495) (lf 738667311078342668) (lf 7449960495) (lf 7449960495))) (node (node (lf 117110136316053) (lf 3424599) (lf 9003001990056021557284) (lf 117110136316053)) (node (lf 1369155862660497424) (lf 14631329882) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 47834326425623) (lf 1135007172930797622) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664576213) (lf 7305541231908302716936) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1597587) (lf 68727329366109) (lf 7305577262904345001996) (lf 1597587)) (node (lf 51131384569869) (lf 92368640958480) (lf 111063828348976) (lf 51131384569869)) (node (lf 67624059232307) (lf 837768496401563664) (lf 67624059232307) (lf 67624059232307)) (node (lf 12987084341976450695248) (lf 8264961095818015064110) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 5033517067) (lf 3227913) (lf 8560280119092047478796) (lf 5033517067)) (node (lf 99517413531813) (lf 981891931620196380) (lf 8560226100085774745656) (lf 99517413531813)) (node (lf 15638077637) (lf 8264925054926368129048) (lf 15638077637) (lf 15638077637)) (node (lf 66528037642341) (lf 136353267253326) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 82209907429036952849072136) (lf 3424567) (lf 8117504222524730900500) (lf 82209907429036952849072136)) (node (lf 33538393350187) (lf 1080959575597105187) (lf 8560226107782356140102) (lf 33538393350187)) (node (lf 50033618231379) (lf 119857237147676) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856946257) (lf 6375833648) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5838921751) (lf 3514795) (lf 936856485773312038) (lf 5838921751)) (node (lf 6863008549520194945170) (lf 1008922877850550356) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1843413) (lf 1135023665605214292) (lf 1843413) (lf 1843413)) (node (lf 2023543) (lf 8559955857719852957704) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074183301) (lf 1056891) (lf 882796795825274892) (lf 11074183301)) (node (lf 990879889489035404) (lf 927848735286345744) (lf 990906273405468720) (lf 990879889489035404)) (node (lf 1423171021246398492) (lf 113259361976336) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 1892581) (lf 837769598329110582) (lf 1892581) (lf 1892581))) (node (node (lf 9887652990688889487364) (lf 3293461) (lf 765693304540315668) (lf 9887652990688889487364)) (node (lf 10847144912192639614982) (lf 100066832965686) (lf 936857579513495612) (lf 10847144912192639614982)) (node (lf 12175328513094792527882) (lf 117657945423896) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712016041) (lf 138553095848026) (lf 16712016041) (lf 16712016041))) (node (node (lf 3422773267) (lf 3211591) (lf 90163980402724) (lf 3422773267)) (node (lf 59927477723173) (lf 117660831875158) (lf 9003002015344788996178) (lf 59927477723173)) (node (lf 8929206032956583854226) (lf 837764099965665324) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 132507124957392) (lf 115455096930364) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 31338296188937) (lf 3244397) (lf 828755793951522858) (lf 31338296188937)) (node (lf 1098979476296319140) (lf 1135043458626453624) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 138003542139083) (lf 9297942734051098345516) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528440393833) (lf 765686710691774472) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 13355901063) (lf 1958111) (lf 1098955282677366796) (lf 13355901063)) (node (lf 1269903) (lf 878304192119652376) (lf 990889780730888242) (lf 1269903)) (node (lf 1614019) (lf 6346382606463792283672) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 13825900622) (lf 7315726437) (lf 7315726437))) (node (node (lf 774704907479523460) (lf 3178789) (lf 882803393432010772) (lf 774704907479523460)) (node (lf 101716168319113) (lf 783720904101576748) (lf 120953527566396) (lf 101716168319113)) (node (lf 100949364644900102929465358) (lf 11275567132) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930667) (lf 9298167936022699835476) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 15944596496389) (lf 3211601) (lf 1044925280483246116) (lf 15944596496389)) (node (lf 91277957943850287122137102) (lf 1080963977066709046) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330785941) (lf 1135002774884286510) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443662515) (lf 1098987168514957382) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416458905) (lf 3252619) (lf 8117459198623085019178) (lf 12416458905)) (node (lf 101717107859607) (lf 7895909104260166680592) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057749) (lf 9297978762848117375020) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114409) (lf 8117369107938839773192) (lf 16712114409) (lf 16712114409))))) (node (node (node (node (lf 1138821) (lf 16980598971) (lf 8560280116893024223240) (lf 1138821)) (node (lf 14698373275) (lf 107212852977692) (lf 936849882931986480) (lf 14698373275)) (node (lf 12416622761) (lf 8264916043329066860560) (lf 12416622761) (lf 12416622761)) (node (lf 1135028616763703452) (lf 9298167914032467279916) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 11342585993) (lf 3187075) (lf 990899679557025804) (lf 11342585993)) (node (lf 352291) (lf 98966986522652) (lf 8560280139982768406578) (lf 352291)) (node (lf 127008023109831) (lf 7600833261072361553944) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040927463) (lf 117660227125306) (lf 16040927463) (lf 16040927463))) (node (node (lf 9346855575561) (lf 3178801) (lf 1044942875622440980) (lf 9346855575561)) (node (lf 102815948431499) (lf 98967723819043) (lf 1098992671441977424) (lf 102815948431499)) (node (lf 1513262256791076880) (lf 927840489754443804) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175194347) (lf 1044912086343999500) (lf 16175194347) (lf 16175194347))) (node (node (lf 6641530511650192507012) (lf 3359067) (lf 765703200144965670) (lf 6641530511650192507012)) (node (lf 11289920813158002606098) (lf 16107462768) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16577650899) (lf 1135009371954053178) (lf 16577650899) (lf 16577650899)) (node (lf 139104933028021) (lf 8117197971152999383048) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 1409359877) (lf 114852675792889672658419804) (lf 666609717912698892) (lf 1409359877)) (node (lf 86322065875085) (lf 878297594512916496) (lf 127556503011376) (lf 86322065875085)) (node (lf 94905178124558541550665754) (lf 1008905282241953808) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450596896) (lf 8855274920576303972398) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 13624254603) (lf 3178765) (lf 1098955282677858316) (lf 13624254603)) (node (lf 125906229469349) (lf 1116999920441557020) (lf 9003002001051137835064) (lf 125906229469349)) (node (lf 15637979273) (lf 12080840728) (lf 15637979273) (lf 15637979273)) (node (lf 1621361843598311524) (lf 123159530176596) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 114908697043081) (lf 3211577) (lf 8117513229723985657876) (lf 114908697043081)) (node (lf 24741897609229) (lf 1116999921649516590) (lf 1044943972449714246) (lf 24741897609229)) (node (lf 102158438002440724053245970) (lf 138548935098396) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926084186161) (lf 114355585286192) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14429659287) (lf 3228003) (lf 8117504232420335550502) (lf 14429659287)) (node (lf 8929061901273685835922) (lf 1008926174237950042) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843353) (lf 1008926174573494362) (lf 1843353) (lf 1843353)) (node (lf 7986798647) (lf 738665109706276872) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1006706695) (lf 1007727) (lf 765688906493804556) (lf 1006706695)) (node (lf 221199) (lf 1134996725959720976) (lf 990907372917112880) (lf 221199)) (node (lf 516155) (lf 123154966773776) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 963870387895713846) (lf 1876131) (lf 1876131))) (node (node (lf 86321394720907) (lf 3490073) (lf 8560054943508725055508) (lf 86321394720907)) (node (lf 100616656707719) (lf 1376419) (lf 1098987168514752572) (lf 100616656707719)) (node (lf 1053962173398212802) (lf 136349643374616) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255283307) (lf 136355548954736) (lf 8255283307) (lf 8255283307))) (node (node (lf 10403094675) (lf 3342663) (lf 1044925280483147812) (lf 10403094675)) (node (lf 11611226276) (lf 131953475846179) (lf 1098999263142969436) (lf 11611226276)) (node (lf 51132995624981) (lf 1008900885806055468) (lf 51132995624981) (lf 51132995624981)) (node (lf 1990771) (lf 114362363404368) (lf 1990771) (lf 1990771))) (node (node (lf 10330428900450345598984) (lf 3285391) (lf 936842186350624810) (lf 10330428900450345598984)) (node (lf 1499191) (lf 6420151563962208682000) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 927840490828185644) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926621024313) (lf 891787497708060680) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 13745036271623) (lf 8658067569) (lf 828739301277106188) (lf 13745036271623)) (node (lf 2214830105) (lf 13087473688) (lf 891820490304831538) (lf 2214830105)) (node (lf 15369674949) (lf 783718704340123672) (lf 15369674949) (lf 15369674949)) (node (lf 7315693605) (lf 16107602032) (lf 7315693605) (lf 7315693605))) (node (node (lf 3154255887) (lf 3309861) (lf 8560090972305744085012) (lf 3154255887)) (node (lf 828755251310133384) (lf 819749701120606252) (lf 134148204101692) (lf 828755251310133384)) (node (lf 114912858300559) (lf 1116985077034582044) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429788193594314408036) (lf 9150593986731289870426) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10182981044251920580612) (lf 3342673) (lf 1044942876696182820) (lf 10182981044251920580612)) (node (lf 131403384971407) (lf 13087752250) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443482325) (lf 116560313516116) (lf 16443482325) (lf 16443482325)) (node (lf 16846315699) (lf 115455969452114) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946378259) (lf 3449251) (lf 9002947950159027896362) (lf 1946378259)) (node (lf 1107986675685277862) (lf 774711504548495376) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12839492374438441861204) (lf 9150422824656682041388) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141303956185273) (lf 107761266819080) (lf 141303956185273) (lf 141303956185273))))) (node (node (node (node (lf 1138823) (lf 16846250171) (lf 9003056017858387312648) (lf 1138823)) (node (lf 33537051025429) (lf 1597475) (lf 13153828912) (lf 33537051025429)) (node (lf 136901614280873) (lf 810743600102359056) (lf 136901614280873) (lf 136901614280873)) (node (lf 778331) (lf 819754099905314862) (lf 778331) (lf 778331))) (node (node (lf 1006739467) (lf 3252619) (lf 8117459182130410602508) (lf 1006739467)) (node (lf 1400995) (lf 878301993364799516) (lf 9003056040948131495986) (lf 1400995)) (node (lf 15637995717) (lf 8264916047727113371672) (lf 15637995717) (lf 15637995717)) (node (lf 16040911047) (lf 138550948364346) (lf 16040911047) (lf 16040911047))) (node (node (lf 18143082815497) (lf 3326257) (lf 7748524305053594992660) (lf 18143082815497)) (node (lf 129205167022219) (lf 819750800632234030) (lf 1098993770953605202) (lf 129205167022219)) (node (lf 15101206735) (lf 1080962877085319196) (lf 15101206735) (lf 15101206735)) (node (lf 16040943823) (lf 1044916484390510612) (lf 16040943823) (lf 16040943823))) (node (node (lf 7822230220957683957892) (lf 3244381) (lf 990883183661023270) (lf 7822230220957683957892)) (node (lf 133602945179827) (lf 16644595832) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798001593970114710) (lf 14631108698) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664330421) (lf 6051198663690790535176) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2483200005) (lf 139105067245789) (lf 882795696313630732) (lf 2483200005)) (node (lf 121506840682645) (lf 107214464483344) (lf 945864778902454320) (lf 121506840682645)) (node (lf 137451504287914) (lf 100065222246416) (lf 137451504287914) (lf 137451504287914)) (node (lf 9445746397716005126304) (lf 138550143057966) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 13624500363) (lf 3293453) (lf 7674584206371291693076) (lf 13624500363)) (node (lf 8412526040113757855906) (lf 94569274826796) (lf 111063828348988) (lf 8412526040113757855906)) (node (lf 1908873) (lf 1008905282778824728) (lf 1908873) (lf 1908873)) (node (lf 16175145191) (lf 119861129461846) (lf 16175145191) (lf 16175145191))) (node (node (lf 936836693155233932) (lf 3178813) (lf 9003056024455457079316) (lf 936836693155233932)) (node (lf 59926403964941) (lf 107214867431482) (lf 8117513262709334491216) (lf 59926403964941)) (node (lf 133605361361107) (lf 9298113862040845713436) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279995991999184976) (lf 7248535600) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14429642887) (lf 3178857) (lf 93462515286058) (lf 14429642887)) (node (lf 99517816152213) (lf 1080987068958376032) (lf 99517816152213) (lf 99517816152213)) (node (lf 51133398278219) (lf 1117024660258488432) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130743) (lf 738665112927502344) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4765048839) (lf 115457138689183988937637950) (lf 828739301008605196) (lf 4765048839)) (node (lf 516119) (lf 878296495538143256) (lf 120953527566384) (lf 516119)) (node (lf 2097336) (lf 8855364976076177129488) (lf 2097336) (lf 2097336)) (node (lf 1892515) (lf 12483723322) (lf 1892515) (lf 1892515))) (node (node (lf 95117487743109) (lf 3391773) (lf 891794094777827348) (lf 95117487743109)) (node (lf 8486285992611741450374) (lf 117660831776854) (lf 990906273405468732) (lf 8486285992611741450374)) (node (lf 8634058124478159274122) (lf 8043744270026546003992) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255266859) (lf 8265096221399022469198) (lf 8255266859) (lf 8255266859))) (node (node (lf 14161207443) (lf 3293515) (lf 828752495416639524) (lf 14161207443)) (node (lf 1433647) (lf 138550546030716) (lf 1433647) (lf 1433647)) (node (lf 1531287650685304852) (lf 98967724818478) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 7852679219) (lf 13154222143) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893333) (lf 3506545) (lf 891820489767960618) (lf 10268893333)) (node (lf 30239992635415) (lf 8264825971336519286800) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 1080962878159061036) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872528070710259417144) (lf 990866690986606600) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 1188959098322862084) (lf 8657969249) (lf 891789696731414540) (lf 1188959098322862084)) (node (lf 6509830169) (lf 981891931351760920) (lf 990899682107162674) (lf 6509830169)) (node (lf 56630687948871) (lf 11275534360) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241445) (lf 1080977172347093070) (lf 15638241445) (lf 15638241445))) (node (node (lf 5301985295) (lf 3227943) (lf 891794094777925652) (lf 5301985295)) (node (lf 1044936279962452104) (lf 11543085091) (lf 990900782826750022) (lf 1044936279962452104)) (node (lf 131405532684431) (lf 8855211860285916020764) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788191944845590572) (lf 738665112055087112) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 99516071190675) (lf 3277139) (lf 909817291930681380) (lf 99516071190675)) (node (lf 130853629116558) (lf 1008913531397734458) (lf 130853629116558) (lf 130853629116558)) (node (lf 16443416725) (lf 138550546071676) (lf 16443416725) (lf 16443416725)) (node (lf 68727597867123) (lf 127550597431391) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3959644179) (lf 3219847) (lf 9003001993354556440618) (lf 3959644179)) (node (lf 1515577) (lf 837761899331797008) (lf 1515577) (lf 1515577)) (node (lf 123709890977949) (lf 123156845821996) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056315) (lf 74774038937608) (lf 2056315) (lf 2056315)))))))
set_option maxRecDepth 524288 in
private def p37691 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1532a55c4730dd619aaa54c65d004a0b82a53c04500ca026aa52c6db0146193418689bd121f252448754a380a611eaa50c15b0a9d527e00e802501355276010809aa937019417054998c4e18a42a454978d4a1a844385495862210fa1cbc299072d524e14181f2a9230d241a9903aa91f11d40ad854ca91b205c220540591065012230c88708c1522e23a854ca9131a3c02d86b7290f0204a42c9c71167268c459530da60a4c342719316a7470a2c2304911a7462442a41c0f706dd520640b8442a8ff082c125547d8dd602fc193547b850a038409f5479850e1172a3ad47528ee415c199908aa8ef4d74197905ca8eb414c830833d20d94dee1a3937aa8e70deca38c7250e4219aaa37c29701460c3aa36c905116d51ae02781969d973b2c76c85e51da151a643b883aa8cf1dac3b7843ea8cb0a5c057830ea8c71a1402982c2a8c31a0c3d2545f829600fc2ac93d3279605da467c9a3119d517602582bc858b012c162545b8aee1e9a468c94911a1516602980eea7131a9c9c449099126500a461c887109106b6289828110fe1874385845b01ee10a44d289ab1416277447289111412230c4ed945306de04b409787450e8e0c043488059014600d436d866f061e243448489a313de22944db88ff0026193416781ad0f6a098c42f81f50ffe110aa2bc89328ab0a4423154538e16116c1c280f706d95146082813ea89f221c231544d8e161bd43a2544b8c3a21fc2898634a8930a34231484d81c2036c4268069006150e614d83cb28714fbe33a803927dd511e05193e8a88b19d441886fea887241447754419242231a160c28f05811f9e3f387f710e150fe057830c924327f4490543d9bfe1bd476a543b85360f14a1cc04f058550de083813ca86b50d433c8677265550d68bc867522f550ce0b2855087cb11641f254318cfe03baa17c47100d6044424c43ab806206e41d583f8a85b19fca15c3552853012c0775427816e1362a12c20d04121362a11c62903765086018820704e5313e289850d189d507e5058910a83b187431a82312837269c46fca0511bd506640988110cd5505e14682c1820a0502077c29b058103ae075801701dd0b7e14e82dea82b02dc26d5389853a4e22a09c88d08221192a08c67b0fe21b420a1c28d028517260fe85c88a0b18ac0888504a81f02dc26e540d903214fc2ed49ad935e26b2a05c28d0281502602493af0061501e40f94058e2e21c2a01c29108c950063bc816507654ffe08293fd851a04ea127c7690cd61eec3d4424d849a099412753e58c9a4f9437f53fb8ce60aaa9fcc69500be12229fbc2a927eb01fc9f9c8f1115b27fc45653f18e3a1d429f7c293055b0d3c15653ed939e23ca9f5c82f0dfd4fa601a8123019d4f9e32693e5939627f44d953e3905e156c3c453e1852600f41a882aca7bf1b6437d49cf93de273a9eec8310f11228e45189e90f114f6e3e481c107f125664ac89fd11dd4f66332865308f54f5e3bb882107694f562ac814b02f14f4e33c82aca7a309ec131863311ca282c4d253cf88da1d740a58538a79b05e49e5c8f5119b275c46653c9845603529e3c1ab0f62075c3ef93c591ae26bc4fc53c38afe066a9e0c71b0ea14efe134826706fe21b41fd53bb8e3a0dfa3fac45903521ecc1f387df125a282c4f847e5902a176a0d0c67f057d066e0d0801903351d5605a80e48e031f943fa88708dfb11cc9dd46438e02190c37e474f8e9e21943aa53bd8db21bfa9ddc6eb017e136a44fc81f087d226e39a866f069220c41c689191236226c44f89cd13861be49dcc6450d694ebe0ab815504e54e8649089fd13c523ee9d788fa8a0b1c9c28253658c561c9c284514b867a452a426c237047a036c139815526c9212e425886110994d9614e80e7006208dc11e93648013002400193a0a76f18ac28253b5920625564d18954a767217c3a38a092747282c4ec494d93fa256244bc8971299001e003800527454ec64a693af93fa26fa2c3c46f0b0d24164fe8904a75b253c4ad53ab8db61b648f0497f914625fa9d4c00900024e9e3478486a74b1adc4e0c89b13814e8e215875f0731249e4518926929f226c4a753a18db2133a9cfc6ff12bf25644fe89ca91fb27fc47e45878d02161c23d48a7914e257a9cec8fd13fe241a9cdc87b0fb54e664fe88faa72f24949cac9ef12114e4e14d82c4a7231a4435b538f935606fe4ee88c2837706ec0df8030837306f40dc8030a71b189c0838103006215042ed85d90dce136a0d8c1b3036200c29c5c815041a176a9c4c07105c14e1e1438462a70b24e45058a00a7070eec0ac83b2811302240488030a70321943d6c31306f91e9e3d686530f4d4dfe9be905306a2471a9bec34506860cb482e5145a076456419f9144a6f70d2c19891dca5731cf439c92b8a6f3099c136824aa6ef082410684dca6eb219c432847108e614229b9c26904de092a154c29305514dc614e865b07520b8a9b7c861062e110a9b6cb8f0a5e2e329b5c86125d7082c22052dd88ea11cc96e92eb25e216fc5c75369a6d21ce43999226a6d348a439e92f2a41b4834907873d2539483639c873324194d9e034936580da09ca9b1c2e506b94d86026847aa6bf01240cf5023a6be4d8401a803920454d869af8f9f007a3e0a9afc037007600fc7c2535d86a60d2419e9052a6b70cf41a4834f2289) (ReplayFast.packedGroup 6 0x1bfaa8ec27b2a395456a8a87449427201c509870b0606544e4ec941f1272544c1b64853842e20842ee4749891a140a3a1c74910a61d0aa90c10506f9547e02282c2aa3b512ca0d8234aa3707ec11a5519816e03b2a8bc04529fd5456a888636aa27095c21c5511935a277aa87c71d06f95436393837c86df1c541b7550b900a171aa84c0f91151541e41e950593d2269aa81d44b271e04ba487c90f11d5540602794ff8cfe0b0aa7ec1ab03a5539e45489a4a9af0a1c232406380c2018c13954bf914a23a24f0c263137523160968745118a2782a5dc0e5294b007c04d549193ae1932a41c8050b9151de38d8752a8bf21e4a26c5f329f5511e4ed8744a87f24f44d8541d82ca1de41da5405802a00840cf53fb907619d441e484d809221329c6c10127194fde14b94a4a7a318749e853eb853a539a9f1c7b1297d4f4e13d941ca79300e49fb53a7853a535a50ac34728ed18ce43e8632942721dca264a1180764f22507c67527c5283633a93ea8feb10043fa4a0b8c3e52ea502c813280911ee239847a94070d3ca4849ff88b6520a4fec29328bd27de370943e93df0cfca2349dd91221d422e4c61f0b9126be4479402934711a49d3499d807e4f4a4a5c29327f50a9614982a486db116c1b6430b852e0c2a187c297061d0c3614b830c8c6b187431a448388d2120a244c46909110f9e22c83e6859f0a5416742cd852a0b321b7c45b06dd133e23584ce87c711641f1437188b60dc2155c29305550a9e14982a686130a5c184439985320e6229bc46d0a6d12162348484890f11a4243448b88d2122a29ac46d0a6914ee236853a89df188c27748e59296239249ec94b127924ce4a5893291b3252c46c48c592962312131c9af04c523864d788e092d326bc4b44949935e267246bc9af11ad08164a482048027252400949479292251a48fc949123d23e64a488f89183252446048b5929222d2495c949125522964d188a492eb268c4ba48bf934622fa4c0c9a31301276e4ee89da92cf27744b3491393ba244a4c3c9f7130d263e4fb898e93d328145014999940a26624dbca0b136d22a650588a8932f282c4cb498b9416262a4b1ca0b12c524e65058938925b282c49649d793ae27a24d0c9d71341250e4eb8942933f27bc4cf497193de25c24aec9ef12b925064f78940923727bc48d48bb93de22ea4b7c9ff12dd24de4ff8936923327fc48c48ed93fa23b244ac9fd112925e64fe897890bf284442f4a09942a217a4deca0d10bd26ee509885e9373283c42f49b79412217a326c9b90c9926d64db864c936726d432648ed93661932475c9bd0c9923a64dd864c84c723ac13148e791d2098a472c8ed04c5236e473826291532394131420591b60812009c8a900252296452801291432284009489d913a004a44cc8990025225644a8012855b0a4c33a82ac8b0701442c194d4886f115c21b443988ae10e22e3c61f0b8d164631085908b2718842c944f18c4613c2268c46b09a1133623584cc8a7311b429c54fb8c3a18ca317c61d0c5d18c630e8630a98f0b9ca6354c585d253123f2c6270fc9529e17394a6a9370a74a4d536188de4d82a51c46f294552ae14f94aaa94311d4a5053a388324e8a162c29b0589517614d945ca8970a04a2554658dc25192a28c28d28a150962399424a84f11cca1354338ef250caa07c473281d53e633b93e0a7af0a849eb41a185360682a0ac47328294fe623493f8a7b301349ec540d8c4e50329c5c60527150b0e14d82c2857b0a6c15e42bf85360afa284c62b0a110c8614f8320864b0a7c1924323853e0c8aa7bc47326c1175e31385d6a9ab11bc23d44df88e6137a26cc47309b1135e23984d6a7070a849c145038c56140a280c62b0a01141e31585068a9311d42a442e1853a0b8216ec29d05b90b8e14e82e2864f0a7c19343af85420eba1d9c2a10765154623a85508a9711d42a542db853a0b6a2cfc6290b3d4e060849380876f0a841db43b185420ec21dac2a107690ca614f8328893311c424c44db88e6136a26ec47309b9153e23a854e8bbf189c2ef45db8c4e176a2ecc6270bb1177631385dca6ef11cc9bb463f8c4a18faa54c47129a9526623a9498a8fb0a7ca3e46698cd252a2a1cc6832871518e14d9462a9eb0a1ca275401854250022c3c0510b0d53ce33d87a4a9e312b40a154ef82920e5ca208178a9db050403482dea9d7074ca74c9a911ab27dc46a54e785b60b84350837ca9cb15fc3d354e38cf61b4432d87a4932726bc4c9492f93ee24baa70c71d0e99537e1058244a9bb08a47cd54db8516118aa6cc8cf13d5535e03494d305bd535603886a70931534e08681090061534600e865501dd533e32e802505bd53360da83f8a9974394912822920d14dbe109936ea99352dc3a5454d88ea1532a63c29b008a526c32780eea98b0a6c34e9431002a0b82a61c1fb046553062ac9318a637156498d54bf90fa1884a5d852f132e26645058a05134a263431982510b2152f643e85f12966238e13d89b10466252c47154bb8406203c29785c6a973205c21f46378c3a18daa5bc7190e2e19aaa5ac9a913eb27dc4fa54b38c3a09ec2f88632a95f03841264faf9ffa3e641148fae9f5b52bc7d6822d045e3e0a7d6cfad04523e5aa58c69d0da152be7d38f8b04563feaa2cc68528b115363bc854ca95b220c422454d82ca)) (q (ReplayFast.packedGroup 6 0x14dab43c15b03395a164eb88f4808f011ca6a56838ebe1e1ab40c0452cff1a0c16155fb8e1657eab3ec457100e26dab3dc29f053a0deab3cc8912a891dce3bb8772907b201c41e47ad8062534c3d6567786fa0dfc18a82d50cd559d644a88c702ed55fe07f957eace7218c436874cace31ec40d58592abef0a0407c95f70c6d59be145845cacdb00e433c808127e60aaab35c7b1035621f413f81d311a6235446b898b135227e42c986370fbe11f428586ab098159a610b88210bb5541643c9504811f04040818030810f023c0438030886f07ec4038436ab7f0a44adf566790f2179431a55a58502143cad256658f7206bc1f35663851a5986211964cacbf0dfcb2ec865270d558622683032ac137d6226844b1be9596e2f98234acb306ac3d88590acaf515c6d05641a8ae58ecb208da0acab0e4c3be83d2ac83594420c828d2c9e5904b29d63b18fd5946146845cac9f106cb26c88d08c95906b20963b1b495906146845d2c8221e414681052c8a0b1cb1d83ff080a360413f81a92c6e24c44d688d70c6e075c2858075282d591ea1f94faac83591cb20564b8c6e58dcb24c9331361591e146887308c5590614681052c8a0b1cb20840508b90e760dc8031073a0fe2b22c37f10ca118ab21c3a108815906b1d8105051a118c432837f2c864e24b0a888d2af6565476d96411d62143476c5643ac760a34231888d2b2a590ab20c27f0c6e26a44979640ac87142c13f8637135224bc6e19641ac6e363ab1fc01501d9502605a829f281158f605a80ecac770a34b1cc41708b93bbe2f685eb1ddd58962009624ac6f10040d487b307cd58d6b1a83510696455ab1ad06b068a411ab19d19124c60d0c859543da87a3b42b18c56d0bbd58be3d8962713f226b44c9863704a21642b16c457100e1c244db562b8382167ab14c27f03ad589e3d887da9bd306a40d58de8ac4b06a4b0f415f82c6057c13956238a821852b10c34b231951469ff84bb28a1587e43e955b84fe556ab0ec015003e03b2b0dc20b04e558662ff863eac2f082c22143f3a6e20fcab0ac7270222141ab09d14f20c20cdc8df55e7835e579ab08c3bf2aed5836b068c5aac1f082ca46560d9da6144c76b560b8ede1ea2ac8c9b72b215826ab49607a71e04b2b02c1af0f72098c49883e491cf239c096560380820392a73c61d0356539c31b55f9abf208441d7560180b20b3aaf4c7272bd157e6a0095f9076157fe295950d02221c9ca3e95fd89461422afdc3850e895776aee8232a7af0ed49eb87790bb557e63bb85daabef13bcafac967135557ce0ac83aea88f17bca2355f1870e356aa82d4fb2a0a20eaaf7c933141157b6a69837eabd711d423985d8abd304441bf550983525422af3c7b907c95796282947d2a19578e0108196abb357640eb48c590ee09e437a80c911895786472896aabbf09bc9db55cd881a119443188652b995776470893aabb71c2c16389feabb3235446d55d783da066aa23c6f5070e144c43c944b2a0e26ac42b9446a97f016434894beabab012407255d388ae24e4454843703460e4c1fc55d184de1772ae7c9c113655736168837f04e20feaae5c8cf12195436088950cab930c3c02c95c7914a2432ae2c075058e570e35582fcab83025c0a055bd830616ea09ec24d26e6092cade813caabf0a24aaf55bf912618faadec04301160822addc04300c600c2adcc1e9008656de031809aab6b09bc0a055b38922140aac5c27b02e2562ca5955b1841a17fc12555af842e1102ad6c6510cc21ea2ad5c2bd057e005c3288324ab5303c445455a7931e26a2ad2c0f90259568e929834f22a554b6442952caacb013c1615539aa720c44231826504d25592ad0c26908c5567e4c589a50c6d56764489448ab37069c0d283972b33249c450559782d2074a21cc1fb087108261038209006110e62258438ab2b0a34a275593841a092a1f9c3f30765239e0df88e6ab2327643a2558f840e060c124558d8c6e562ea7481d8ab131a043d455798e1603dc4d289ab283e06fc4ed94532af204b2ac3c86310d22122ac2c6ff2b0723044ea55818f8221c2abfc71509dd1dce3b98870aafb0a1cabdc89108c551fe143947eaaf30cfc3a25577809e4e4aabac6b72ae72704478557190ca0dfaab7c6e9065155b613c95690e27112c389556b8d9a5382ab4c5f310f218d2ab3c88729b554e6188886110ca110c1379538835b0e140d65565aa72558e4358442aac307ec21cc8070871557e447863e830f22443a9417d830e05f4018555d91265512aadc63729d2075aa83c87f2a0e512aaacc075058e0beaaabc37906fe1c84193555583f6554e11a88df134e18c2aa8c27103e5024604880df0285553e0dc83faaa9b03fc278554b8be65472aa4c8210bbd551e3668752aa8b0a2c2108464aa87025ca0b551d84f6144c1c380c9289654744d58257037e04b2aa0c0df01b200c23dbc5df0bba14f430c4713900e07ec22b85f310f209ec30e89a5134e24e446f89e9087210dc1198235107a20ec9fd80a30db61d7c0a486fb1396241449088ed061a0e5c3db8713136d54fe00c83b2aa7b0124073553b82060502a9cc31106f954de04b82c0aa6b025c0a155338d9a1d3aa98c06505bd54be34e82deaa5b0a24305863eaa5708342ee55298e1213baa93c26f027954962558140aa4719dc1a894f927da) (q (ReplayFast.packedGroup 6 0x3a424c81350262508ac20c0a30db60c32c1fc5cb09b95dd623580a52eea2252c1ed557064160ee9d7819e827b0a1409e58398d2e1a6443858378ede0ef43d458358f660f92c19c0b501620df2c18c6352bea13c2c17c027003204e412080e6b05b0bcca18582b841a176ac14c86d10d61deca5b406b80d609cac13c2d707f56096142810304e5608e0a48d3cb0431a44166581f8e6a3a2ac0ecc0f1bae143c6ee562b8ee60ed2315c62b020e09ca53ec5672c5529ee2f394fa933f29ec53e866a92fb267c4be46058dd602fc30284dcb0371c7c3355607870a03dc28996072895606607c85110e1213c2c0bc76f0f45605605a8326b02721944358842af232234bc8580f83fa603ac08c27b0465599e140850f2ccd603e13d8234b01b21f4b13580b89c63ab2c04c03f2f8d601e3af8396ab3f21f413f959f2cb160162f28cd8ae57052cb955803877a0eca9e6c76f0f4934f601f93cd055534ee69d8d3c857f1a0c1e382beaf131a0c1e382e505855c762df97892e39510e149899d288627da751c683078e3a8ac00c95511ed5b8601b96e0afff05640cf57fd8d024d82bfdc3e927055fe611688332f8d5fde1729462ad0b5a14155549b85d6526abfac2cd2fe74e6445557f1816a0c92bf7c8b512ad5fb61f483b0a75b19cc9d657ebab9e1ad2bf4c5790c215b3614b866f2d995f9e1e594e4a933159ca4c57e582a61d9cb99438d86c20e32bf1c027032d528e34294a2afc3054c1cc57df89c65f22beec4e313962534bb157db8d22016416657d98f6626dabebc5750c215786af084eeafab14cc2408894aaef0f14abb57d382b20ed2be8d5110e895f3e33997cd807a0aa2be5c5bf2e755f2602f8695090d5f1e3ae94d927a95f1613f97c390fa53ecbe0d4b50fbd5efe02e8894af7b263c46d57bb835609fc43c94eb29f55ee602c8894af6f39d468a85e71ce55ed62b280469a0708bc68157b3817e1bac26f57b18ede0ed22c7c58f0b1a13b427589e0af5f007c07257ad8aee211207ec50d19a903ee07d80fd11295eae4fa87deaf531a0c16257a780a215f40ce57a582ee5366a6c8788af4734fc2c456fb809e5beabd0c8bb115d5e7e43f851328965e76a888746af3722ec44e579986c20b32bcbc86704d6118abcac15928d552663b69498a867056c2a54d3f88ea50ca69dcd3f0bca34eabc9c821042e110abc8c28b084a1192bc7c5210a0d5e3630e85ef0f0618cca5a87daa88351041cc570182be5c02a93c2652a4d4dc61f4937107655e2e02f82ccae3b0294b8e57898c9214e2bc3c179119a22f24c0c98112515e1611493d4af0720542eb57818ce60aa2bbfc4ad0e9d5df6192865905bd5dee37584dcaef319bcb89957305515dde0e285baaeeb01dc065577382460352bb8c0a5019d05462368151014222520f7c1ef03c209cabb7c60f041a1862bb6c60f0c325dae10685deaed304848715767abde0f9abb2c6d90e661beabb1c0a50db2133abb0c68f00b6121abafd3dd045227ac46793d4a8df1b6c19f946eaebb0fa4170575b902e2112bacc6912c015d5e34786b6aeab23f444c575387d20ecaba8c98311a205daba7c79d10895d363e4962aa73f029436c939f099d0c5e18b821308795d2e0a983992e7a0aa2b05c3c32c150e36166838d2e93246c47f5747804e03b2ba2c8fd11e15d0e2258788ae8326dc4f887deae7f009c074573d924223bab9dc1530ece14e2b9cd6c313755cde00783989d471fcc3d44ea18fe61e9a693cea11d46179c693573593ae2742b99c399125623aab98c3992e5f248449f55d78af2575ab96c6510cc21e8ab95c5bf0a715ca630b85af0c295c9e44a88c6ae4b007c07457238032009c07357218bbe18529eec5590eba4f72b8fc36107115c762df84d0ae3723bc47b88f1112e22cc4e097198d1e016c35a807f0a22121ab8bc027076d5c569f686faae271a3cb88c7330d695c3e34793acae1b01fcb85d4850d695a7e47289952cb14eb639e86b4a75310acb4f400989c600249d693a8ae131a3c35a4c5f89c6317ab83d3ad099d5c163b6948aae07198419457018ace522ab7fc95511d15bf64518952add700d4b7556fb8d060f2c9c956bd86465af419056f991665bb2b7bc96713215bd60a98894ade706acb1396f1a78a074ab77c5cb0a915bb602d8080add7048403f56e98cc21e92b73c76d02b615cca4556e5802a00840ce56e3aae61acab70c05b039a0202b6fc3b1075e196c01082e2adbb02d419456db86ae03a2b6cc0a3019d5b5e32c82e2adab1bac05f8328ada71cd435a56d18072252ab67d5cf0d6d5b3636d88ecad971b8426756c985ca50eab63c5372d8b25fc4a955758ce655d44a553f3a7e60aa2b61c62301fe098ab60c94f11315afe353807105c55af632c801f05c55aee33b82a927da4ef2b5cc01f01cd5ade05288f7117e034ab5ac4f30df9120e3478482ad67172ca0756b1815e1b8426856af814a034ab56c68f11d916063408580ad5724c446b81d2ad5323d44eb8784ad4f1db43d145818b024d82b52c1650ef20edab51c9cf0dfd5a864e786f8ad3f000c002830f272e0e62b4ec17729b21e1ab4dc66f0e6a1beab4cc0a301a55a5e21586db28dd5a5645d88f2ad2719ec3d4535f84864d7ab48c0b506415a3e347848980b61222b46c03f02ee4f2c155568b8b2a523ab44c76702a6) (ReplayFast.packedGroup 6 0x9c409d5195a90a01fa8adc28d08c9412e60d8fc1870a3732304c6090a553ef685581212021386e6e28385181d37d629181408e6f009c07242b990ca456c15c873708bd340ebe0863699ff070416883fa8e6f21ac43287370cf61a0c8b783491a06118c9c3826519fe37d470d879d1bbd37d66fa8441077a377a681c7370d0619ec8b7834910ca3ef47e084230842118c20b9387051a03ac8238d0328b61e6c0cd90c3045233ea681d16f10d621944248d032315407e27a86fc9f831cdc7de867b0d0645bc1a488651aba1e6c3ce959508c64e1c14580eb0336411cc3090c29f7b19ec341916f104620d48c58fbd0846105ca2d4fbd8d0619ec8b78739230a0d244328463270e0a34075904730fa12ec7de473790d62194422901f232a0d247e087372096386a39bc86b10ca211480f91951f820d241ff87390e6e108ca2b8463081a09d48258e1d1c2e37bcbd5c0d50c6d412e418904aa3271ecc3ef40d593521eccbd540d181aa000c068504b8d8e464a7e0c3491ab20d2443287391aba20c48c9918908c64e1c14680eb097a412cc3e8fc0a32b407c8b7919530d221942319387051a03aa8cace010e7212e48b4501f90d6219442286530ca219fc8ca901f06960d24199908923b602d4c329814a03f21ac4328845232a0adcc21901f1062378285ad4b50c6d407e8ca82ef0cfe407c15b886508c64e1c14680eb311642d2c21d19505de19fc4328ffd08c64e1c1468c13024203ac84451958cfe1a148ca8349258d4656c38867f0d0a4b1a15cd15b232a0ae4c0551958cf61a0c8c842b9a2b6610c8ca82b90d8e4642c32c86b10ca118c20b9387081a099414680e52a7e1102c28c7b32e810ae64358865108a19fc15c9851068e0cbc859920108c64e1c1468754b0a319fc177901d056e0ae44328463270e0a34c288755311642cac28c26510d621942219878a32b21ac432884522b6610c8ca9865270e619a8cac86b10ca21148ad984330a246546ac984310ca1c0ca2b8463051a35746ab8bf7105a20cca2585130e7f26ac4ed873eb0a321ac432884530e1610e979867f22e1602e432845ea2b721948ad845eafdb0dd4394515b8d561944c3a915b0e6a5fb41a4833330a261a48a380b5064a1c9c1ba86fd05f6459cc40984322d2602c8b25855820a0a140a05851b0ea456c15b87351ced5fb639a8e00a2b761d4355865122b65fb4341917130d20cbc8a680b5064a0dd417d8041012e03a2bf6d15b30ea1aac32a865110d621bc43288452fda45c4c348687065e01348a69815016a615407480ed05f604c404481350416586c0ae8440afdb1a1415c82b72fda6144c4492c930d70d1c84d5851856e1a14432986f30d61cf498a57ed8d0a1944c378347065e47acc0a909aa2b761d43559891082e456cbf682fb30a212ec8c358518e7a3802c24c0b501d15fb632986510c9e21acc2883e90766008410782e306ea110a8adc41731221aac6ef873d230e456c25d82faa2b745c4329865130924534bf6915b085637c2b93d72702f16156435804d30aa620ac48c2b71ba9623e132826f02756236a2b852ab113194c328886b10de620c05a832501da03a41bb820b02726222c45c121181d6226220961b07d605741d958838886585c10980ecb0f337846e9844b270e33eac3ad87930ea21ac4328d51310621143409178b10f0164bed9885afe601fac41d87530d219448b8832f229a6054432988330ca61ac1de97f8b10761d48b8832f229a61a405a86ab10ca1a1c026938701d9620609b987f808203a2c3ec12117ed61ee1428244b0eb61d4c3cc7351b4561de27a9414b0eb21ac4328683108a61d4c37886530ee6194bfc83b930d561964329864b0ef61946e084491b2961969c39864b0eb21ac4328683108a61c4c3758738356556ac38c86b10ca3574c388d4f30ae11041dc8d4ab0e3112c9c38ce4b0df1a14964438f86be0e3abfcc86b10ca5fe2c36c75f02920e62c35ce8b089a4e1c68f5869b0d20d241a39048b0d340f41a59170b0cf37042268cf4b0cb0e1c231828d181611345f058638c72184ac30c22919c9617e1dc8440b0bb013c1e282bcb0b70a1409d58598292601ac2bc26508c561561ba97f0b0a727c43ed585190d610fc2208375309f02f4192584986ea0c8abfcc46304ca1102bf2c6530c9e0fa4bae8021076d213614e884ca71b09bc9c657c788da5f92ba5c5592f8d5c063b3974aa9335264b8047adacf61eb2b3bd4712ced58163109604ab1b09fcac654e784fe539aabcc3872af14fde19f93f6875719941d5578d8aae5fe2b88c66f2e215dce43a978caebf19d4baf56d3806a5dcab1ac66f2da557de28795f687e701b41f95633ac6a58cab2dc27b2cb5284e2248a12945b61245164a7b84f629eab03c2812c0d603e2f3980eb09b00fc155572b8aae5caabc2c03b2f095c4e3379712aecb19bcbb256c388b65b0ab4bc33d2d2d3bbe2f38eeeaa971134aa546338c3a18cac20c87d0fe9609e19f9840af1f06f4c134a7d8f9229f2bc0c0392f015a2e38d978e886f112c21b56198ad25a2aad8c2892c3155a614495b0aa2f09ecab449f7852e27da4cec29313390bce1799516b05b0114c16538b910e4e8a313c6272715612e132826f027d61261c08abcb08f1cd46ac58098ab26022c22cd990a1e3682c21c6570caa193c020806701da)))) (q (q (ReplayFast.packedGroup 6 0x2194a6d58f78a5256fac7acc75070e2f4ac79c1af0b2163c60849556b1df105cc0558edb1ca6242c75ce15080237aac74c86510da106c3fe58e787fe117ac72c41708bd621e13f887f2be2636c39f98e5070e2ff40d4905127c2621cc3758e584fe21fc31b89a512c618745fb8abb157e3534afb80f9303211640d4905127c222a4bc5805f30de01e40a380ad2ea9638e432840508bd63862878da8aab35564b1258df835261ba471c8e30c69637628998dcb1a3103422f4e13b1a2384a70dce1b07060e1c60f58dd8a1a3052c6dcc03070e354ac6ccc05070e355abf5c27f04fa3012af8d7eb2be1635ea0d94fab1ab21f46df58d39a2205c472a57ef9bba4f846e84c3980b65a3cbf7807e96af2d5c61c58d198ce0e0472358cf97e60e0468758cd80ce140a614c383070e30a2c65d8cb070e0e146e558cb984a0e0c60b58c9b12a5e2ac61c1a910f65894b14873d11ae27e48c958b988b21ee4af79664b15b06fc0955899850a18aa39fc50d04fe1cfac46c39b2919620612a93d2b0f306a4c1a5745915a2262b25c3933069546e13d84472a35524643e93e184fe592a9e2c87f0c6d4cee0d481d2a66321fc317532fa9221e22980c5fd0bb90f9e49783e6a56f1a3caba52af80b647ce8ca9708a3774ebc0e151b98f6610043ef473f90fe1cfc31b41d98cae5d3c0ec51b18c6e26a44d2892f12c613c4c6a8e08a1531234394505b82c209ca828c50d2c49412e41a8831256d3ef641289b69ee7085c107854e894f00e4bc0805b27e90ae6459807e83b30ae4c5c98c103b20ae4c5c84a71c013dc60eb93c50fb525a609481d68dbf07041fd44a7b1822194253845f10ca551439386df00ea1384363866d05d61034211988120963dc44b487390e6a46e485493e111de225c4a697c92ec64cbc27c933a9ee3142c28f98c9070a2f54b128c1692d319b44b4803d055223bc44b8f71024a304a7b8c4e123765f24255933092d342cc39e90aa8dbf1b1c15182ff082e386a253c6c70ca219b4327872906be3ef436f87390e6a129c1758375121225a49f088ef120a609c29591f292d314ac85444a78cda25a49f088ef27323dc425384b123625e2c9804f71a3725e2c99784a1262525a633690a920a2129c25890a1319a5d14bc546df9f7a1944327872906be1b1c43282a30cda1c0c82d82f9121211941ba8275319e00f415488ef11e623c4482891b13820e2409281190a564d249578f731ee247d439d80a313ee0c3432286df0d6e1f444dd89ad12d218dc2778e06a0b70d7c363866d05d6633c01e82a911e6246c1c4812520b6129cc6850a5a9ea1e9a82dc66d055223bc9cc835f269246ecc5693310942630a7dec6510c9e1ca41af86c7054619b417d83751f7a1cd4c3c88ef11e6241448d98d320b61b6c8524fbd8ca2193c394835f0cda632cc4c82a911e6246c1c4988d1f796356b1b8de6b1a70d7c1ba8389304e04847e658d1855223bc9cc98d131a612ec9a458d3b15a12ec8dd58d189764cc2c67d0b30e7a12ec85558cda7c24262c3cc2a927c200e47cc50a5b04e27dc18698792149632e01c803d1f35632664696251b95631e43588651091630e98a873d264d62f6b5088f2b1331cf4c4c901caf171a54bc558b58a1a355a0ecc86528920762ba7c865289125664ac84d084a321ac432974e83b30ae4c5c98b483ab076412881d4b16b62d4c608d58b16b630c34098b5068a0d0c84d423384aa08cac5ac86508be630cc5d879d2cba62d4c4887270cda1064a2b98bcb187219422f866d31856316403989cb17762ec6be58c3b1221c9c435886528ae118c9c38845051663046ac8ce5317b352c20d8405317963061a083450686422ac5ec29317ee354c55f98bd1aae31d46ae82a71ab6353407c887f0be623dc22c81a92c4a4f4403c807703ee62fe0fc88a4b17b2fdc2888d52b177352c1c38bfab1732194c5bd38701d562d65f0838719c962466b598911ab150bea54942f06f162ce73f8c390a1e3a1ac58d8af070e4ae2634ce4b070231a2c57ce7917b2100461657eb98120e1c6df52b99cf2396c2008cc0a55f4ae49588735255d57d6afa97eab15b017cc1058ab816e03a26b5cd6b070e0e0c5fc5043a30e0d2c821589380e20b7ac3ac06d312561c637a8da6afd74534198904882130424c3848fb8d225f6c47d86b4abeb0d2c1999038a293461c199914896b71a44bf54b5787fe21943818b5b1cf22d5c7438e7f2a8a103430e828110fa03e46608e5b2bee18dcafa845903521ecc4d489a5125e22a44db9637306a053c36e9874b1531eccbb955f59cf23a1c73f887d0502143c27895f50c6d35ae60383811ad5629e61c83811c5162966168bd9186e39e40d487b32c4a21fc13f86371352235449789f503a658dc3ef9887806e621ac51d34b0e6a4d32c50c8ab00fd627e39a9314a27b44f4c4f57f5afea01fa89ec73d0e7244f2c4fd1330e6a44c2c4ec7b303522782c4dc87d04fe18dabd7c0152f5d62660948c12b12f20144db539da73a0b32c4ac90312aa4fe2ba4c2cd2e920e22c49c3ef05c162465fb83851a916226c488739311162468c8873d230d622639a9184b103371c1c28c10b0fb12b40a04fb9806e3ee2c3cc09d09b561d63b28695086a5ccac38c0b506f161bea758636abe357c460d58678d221ad2c32c159076561869d78196b087) (q (ReplayFast.packedGroup 6 0x1c7439398b30502105c43e83ff0c5a1c743939911135227d472d87b323261f6c3388b5699ff0e2424080d507fe105c1c3872719fe14346194cff870e18b41af98a48903259c06ac3ff1a961c7424095f101aa321c393871d1b52301c43e871d0e4e0d7c381984f310e33fc6c5588790fa6384c2780f91b1626949f084f192c613c206ac3890e3a120443e872706be1c0c1c398db31ea2ff4286827f310e644439a80d4abe31c7420298ba9a97352cba795f0af8364443d897c0abe31c741c481d910ca57c4a38980b082e2d741c38a3eabe30a7c14e837904d2119420b8b59070e28ea6a5d74f03b21c741c48d4b10ca0a7c14e95a106f1352ea38893194620e1c573492db06a24c449689ad11ae27c431981d30ab61f6a240d5f11b7d0e261c4848110ca117c1c4841b1a9563ae36682feb09f0a042878636871363e41c4581d8cb61984394581b8fb619c4bf758198d9a6412bf7c7b30352116c43a8277125a22a44db9637306a07dcc924389a8ae0e22be3c1a90f666462b97d72f08a55d261d195aeabbb50a40778045028557361fc83f7037a0b7aae2d84f08810e26ba78388ab8709c40a0558b84e204fa587c27f322252d458747258a5a1c926edd78130025a3a1c4c8650712644c6ad4d55882e39e21c4c865071264ec6ab438990ca0e2422f4b0f90fa2c3a1c4cd550712076464a8d5104fe0ffc43e840d082e37446ef8af315e21c6ca5b981d322226a44b28ddaaa872194c2b871710d6110422182a107460c9401594b69aab21949c388651aaa117aa9bc4a30b3d35561ff8d55081a105c6ee8e79191e376467d8dd110fa06a4a754d5587fe356c6728d5710fa09ec63a8d550be252cc0b8958b29d6269c12a81a911be08c40908c11080a352aa10c2992f8d4efea7494faa36309fcbb941978092065a70dc20b1c230e6c2204e0f853a0a841fb4e0d8dca5fc2704d4b50fb908ce13b94fb1352269c46a88df0466074a4dec999137937b634b86d09bd310dc22581fb2bb90e26ba783889bcf00e49fa97809baf1c8cc0d438987123406432872b3122639470d438987121c747004cff92ca26a264ec3a3088113c6c6484f0993721d43c187da99330ffc4844c97803a00ac0764c9185225982637c53f305530560d8942092d714a4a9b4389a8ae0e224b2c9f518de1df4b1347e180920662392c77d0ef51c86435886510891716432886d083e1e343fe438990ca354423f83888903219423fc42308bd0e266a8838910ca64ea1c4c7e10e4e35444b2896710ca55141af87030c3a21fc1c48e0f194638246f681ab04fe11643dc8637135226944c7892f136e16442c9852d090211fc2e28c1b2e92456c1ff96648b8b1874435870301f257dc45484c30b8a07d42ef8e10871321fc3f087271aa225944b388652a8a0d7c3818721022a59048ad838907fe24744598c8f04fe37a4aad986f006e01fc02b805b00b246c2390c87f0fc21c9c6a8896512ce2194aa2835f0e4a1c8464c47258c3a21ac3818c9719222f5464d8459035e1ecc14080f90c6e57dc4d489a50986263c4db88a90b2217140fa852d0bbe3272390c7271aa22594432845f04fe21fc31b89a913ea35444b387210e4a0d7c0ec83ff082e37443d993e10fb663245798af10efa31bc3354967881a573416893be8fc316ac3f0886d1aa233fc4329545194638546f6887f0b4606a4c738e0d29d64e1c68047e18e4e35444b287cd0fc1259628589651c0e1444aa18c1692cb142c28685132a8630523f0cd5110da33fc43295450e4e5fbc3f08c9f1c0e37acc758965182e59046ee49658f6606a422c862310f621ac38180f904fa60644b2896b12ce24bc472885f306a07d421a839331fd326643d827f0c6e26a44d289f512c6379c6eb8401161f4f84b1295c523251f86bf7887b1aa22194aa287270b462c3c64b8c990fc226944b1981917aa59046474b0f90ca51244328d512a8a21ec13f8637134a258c4d489f52fde21b467f872706be2c3c1638de72c4a01d46eb84012b86464a6ebc3ff082e375cc0c98a49bcf3044c0c8de6b27763946ee57ef8b160d7cc648b0f90da354467f886508be551420b8c8f10f65fba586cb0d161e19aa67fc40d19fd64e611d80ec873f0e7c1fc4c6f8f7206bc435886d131e24bc63754eb84fe05c4a7594b2aa4b128ca92593784fe64444d4898f11aa1ec40d585932c3e074c240803700fd31be2c895e70a5a0e4c3bd47e1a78a4cc4a59827f0bde31bca7a8ca48fbb1f8442887dcb2571fec22f5149b2564522c9ac20d0a9d64ce0898272b217642c609593181720c92c97c5df04da167ac95c345325564b613f81a9320564ae8fa832d230d64a614280ecb24f158c2ef592590060b2cb995923829634f2c7fc4411be55eae13d97aaa9db54c4a7641d983b25674c7f592183f662726edc5a31bb5647e0fd81a927a157d6342868326554df69be95f4b23b573cb845913b1ca39e2c7fd91331fe646e43298e518616466b7887dab22f1eccb3e5913b1fe2194c729912b22b1c746555913b2260e040ec871d1c45644ec7f886531ca3752c88c87d0c6d643e285874eb21b55f4075590b8a1e37e2c84c0270042044ac83c86531a16416293874eb20753ac318590183820ff2c7fc1d90e3a354460083811ac963f62ef85630c3163ee5fd83811abd61163169844b1f3) (ReplayFast.packedGroup 6 0x3352654cca91a07389c1c28e86995321f465494fb135224bcc3c8e5698835d3c17886c7082e10342108e7907fe515c25984a9097203546208cc790ca21b41ab8463016a09941338e252802167a620c0d50b761a5c355886506ae118c05a86e52dba09d413282690e523894281940129561dbc1d681970b12178461b887d29f652d46204ca990fa09fc9e387b10252340a5edc87d17b60a0431b89a913ea464c663838519512f6e43e8bd12f562f6a671d3f3010131063ef91930f623102657ccaf19c60e145ef56b986ae118c05a82651c49592e00d802901cd591e39e9840ab870054b5c55b58ebe5f825fac22f17e9562e0c08244aa8721ac436992eaa3703fc1b8505b90de057482d5385855e0d72997c0bd1be94bae0ad8198a2b74b8c39a92e09ccf21ac432884518c21ea271ace350bbd39263b783b29c83041c2814e358bba150430c4e31820601ca717c1fb3175389643584411be90a9601c93f50549384ebc7839c9beb1b941944d0d83fa07ec7334d0b850a038409d4d0784ce610a680ca5905f520364358865101932c63c894ac87575e3c1d54c6584ce570a392c87d0e49318e14f829b06b1318643588650c022122626c2af083a0bfa624c35b08820ca261ac15918693116c548d10986b30d40474c3d8bda3b2261ac66507652966435886f10ca2962619c6e309b5309630a858898071dbca304bf9816602c41394befb08a30025f6d4f501d5035643294db01a92fa6059993897cf1b941924b57817a09ca52cd49705c5290e11b80ec947f0994ada4a3d84da0fe206ad74f01a928e600b8324945f009c0cc4a2b8aee158cc144a278802592a165c2672b150356165838901aa0e045ee44f18be65584513893b06962384a8d40d581aa0b2c278496590d62194422957b0ede0994a4644f197ae0e241c3991519610b2e165838909e22592513c44d2ac24e1441e49658596035471e480d8f1e2112278c38118b50e7e2f899028597515c1cf9595071213c41c0886505963014c728c36859720341cf84f101aa53d41c4838110ca117c1658be5082e2f82165c86508be0ffcc52887d04fe187438d882307120e040ec870316ae25945138417180628ac5178bfd05962ffa513ca39147a30cc6178c2d05970c0c0fd81a905952596432846304ca1c6c38b845b10d6550c221948d186630b419280bf280203fc0d485df163a30d2406c39f1a020354aca89649013041c04b8df485971ecc22d80ff2d8624544fc89bb06e2464c3ed8809101a0b2c338932e92cb2194c4898e5314e0e221cfc4f1073e2594ace83890702315a4b2c39f1a02035443294491c250e7e1c484f10702340406a81d910ca28fc5218a592a865674432938710fa09fc30e845b0e0621b45138bf517c228a45f494b7082e201c2328267073e2f9c3d98401315226e45f689650b462fba52cd387319e33d4524c41722b5291e2f28e72948734042788a3f148656741c4838110ca4e1c5f24a4390ca51241c4838110ca4e1c5f94a3f89e203544328a3f289221f413f8389070207644328bf92a86290c1ff840108ca099c5238c45187a17ccb239560948f21b41cf83f91c1e52dc1c98a59149210dc2f9964694870764aa1871b10fa0e241c0845b10ca1c0c5ab98e31486302c6318a5714b231846268c45082e52dc07f81fb0352119458e93d104ca4bac6324a4390fa09fc30e845b0be653ec4d489a5125e27d449c95611486291c61e8c490f6661e407f89b70fb61d943c097ee97f32194c764a3f89e22194a248a3e963b179c0fe93d0947f0e2468080d510ca629cc73871b10fa09fc30e8389070207643818c3b31f628ec51f8c33147228f42f994b701fe53ec3ab89a9134a27d449c9561185e2c7461687b33036464a58ec86510da10341d4846504ce0fe2278c0d510ca13c422f84171ac913c606a8e2701aa2fe427889698802387a278cc2501aa25a45fc95950e321c6c38b887d03b21c0c60f8b19163a389470f850f309e19ac07c93e1135226944b284f0984b03546808e2897f32194c688d6492d32194a24896907fe602a4b4cd0101aa2194c52896917f230949c38d0c984b1c6c612957d17c6341c6738d0b082e62ca612c865270e34125fcd3871a1d25a6c52838903b22194381827712d21c6c718954317f230947248e411c5e38d443a88070c4603e422c992097f363945fc58bb8be6635cb2d58b38a1e2c3a5fcc87d17f235bc6b38d611ac617cc07c8459323d38c671c8c1f1c5621f438d82770e0617cc70f8b19163a3894a7d94b70a1e03e44d4896527c26324c18496984ee391c7269891184e38c443e85f30352629ca7d841713522c3c46a8968b14b638c1c4886531a263ea5abc87d16ad53ae37283229a03035443294491a012d5e13f85f116ae05c4a5994eb068e5bc64d3825511be08c2a5ed6f10fbd0356a5e80d50e3a2194a2b98a4ac9721d4b2558a59b72639474358878dea39eab25c27702e21e0cbe354bd90ca5124a5e55f182e235daa5ed4bd10ca639406a945707120e1c61b54bd81aa515cc6c537b8352592a975c5e12819355619991469a974deca3a4b57a9d609545ab4cff87464baa637c60318dd1c9613f9911135227d4435886d2b3e1c94b1340d590ca512406a4b5782e252f2240c401161d0356c0580d51aaa33fc38e8c5901aa33fc24084170c5a))) (q (ReplayFast.packedGroup 6 0x4f82bd5c67f1bd95e3e8a2833926fd0e7e13d8171073d5d3e19f8353228d5d1ec5a8d52ade336842868d98a8db27bca369826ad9702bcb6556c3851a11829f9c03927e601f2b0fc67924cd579e3398677264d574e3489574ab5f15a49754fed8eba1d7c7f655999f52402c2ac9004ab0b1ccc7f15555809215bc9755553a4761564919551580325d1aa88c9d7296b1d743c454aba4a60ce48e1549384f6554a128c2510f2252daa26c71f281e3902a1fc05927c14fd633b93e180724fd4155505b8542416a657c779195d4dee01f8fa8a6bb19dc15551b58db60cfc0519585019d42a602d80592369410e821834521560d0c8214e61a15239829add1c106724542854d35b238e0cd48ac4eb5a37e0cfc9144e6786764d748e34e61a37e48a419c914e9ca7179c75a4e3585360ad40184d1782e209dc20097c69a27422c8ee833722e132ce00d802901d932a60fe85e730210f8e3d983e2969354443a14b4790fe545258bd7d10c610c4618883569533056c3bd4a95aa2e50fc21c4a65842238d24b2c69f215123ae2ba94a288fb21f485a980c84bb1b8c27a84d683f32194aa281f8840b21bc3728329265e02e413941f990ca4e1c65481f901aa09741ad820528ae21ac4618c630e361c6438b86fd08fa37d4475802b0c222034335447d90ca118c132845f081a515c9c2896508fa523401783b288fb318c38c871710d60814a56847d0cd523ae06a825d270a21ac10294ad06b6399c997876d0bbd11f6432886b109220343b795af0c2107e6a2b81f8840b0acc1ae41f9962e32a438d80d503f20814475847d0a1e332a23ec71b0e5611f443298e518e111f6a8b89a9125e17cc43c828110ca6394195886b0e0621b465c8a6514d21c4c07c9831196a11f422f846307fe10341328267196611041c994012bce167c65d48eb90ca63946614205ae9e2f720fcc86531ca32a438d96f1295651340fc850f1cdd07e6654871b03f221f443298e50e06341468b845b01ee57dcc838d1108022a6454a827f322226a44fa892f134a21f430e8d111a261ecc0d493e130f2464c21489b70fb622a4348875f029e20144018781015a081447541f990ca639c13f991110fa219406a98e519521c0c5a380f92bee11ac0fc98d11ca107e613f9911135227d449789a510fa187422c87b3035258949f098792cfa1f6c454807700f20a543af814f073207e4acc4b47935224bc43298e50e361cac195886b168e2d243898e6108be118c20682651ca64dec220544d90ca639473d53c784ca11929acc05f059d39960e388a89cb7574c4d24ca990ca4e1c6544e2f87d20bfa654c86531a232a2714c875289934363d889e09953515c43298e71c5e035468682af1a0638bc06a8d0d055e524c71794ab01aa343415797c1050264444d489f5125e2694432846304ca21f430e886b2f1e396c68f8e2908b21ecc0d4962530f203dc3ed986f02420e4c454877d0882087c3908ca89c5f035468682af2e9e30c2710c48d0b3d343606a825d06b932b646889c8985f0104073425da8ae09725edc0b506ad097612e8b1790ca639473a472585fe0fbc17d46978e7a1ce49ac425d8d2e587cc87886508be0354656835510d62194231826508865d3c316961f05364e1c34b874f17b61c5cc3b82b3056210341ff8c2f05026394aa2871b0e321caca55887d01860cac31b89ab037e097408e80c32e46039c1d7802b0cd60a0443e8637135606fc12e89a50c3a1c0c73d8b1708b6344c3928a6514d21c4c65a472590fa18dc4d2886b0e4a3432689cd11322e344a686c62d0c3a17cc71781c7115234340fd87b71cc932b620683ff185e0a044329545270e587c38d94ab10fa1a5c061974f0c6e26ac0df825d00ea5f82617d61f0d2e643c432845f10ca03549c3961f295618b434b974f10d632b414d83550e9e118c5ed827504ca110c0618865270e63945f28c2f1876112c9e34cad881a2194aa294ab0d2e5d3cb61886531ca55546164b1b8502644258bcd0516362c5cab68e2084bb0a04095825d01f203dc6564bdb85622f6ca5a561f90ca551443297ab08bd097643e86372c3e26ac12e98acaf575bc41ff840d2f562194c729492afc3570c68057ab90ca0354c72938729561a5c43597ab2f83144c73b57ab850264444d4892f134a1874bc78e291cb6347c22d80f703525554c3c88a906aa0e4c0fd843f1cd55e3e1409911135227d449789a510fa18741c28b1b162e341470f84590352630c9f09879232661bc08e807700f25f6c0a488a9317e240ab78d74f32355b0e43298e517b155664f48836aaab21f4aac93e0a0b7416c01854b58e2e61dc435886505620acca56884901ce52dc05994b4989b026462654b5901a1db42ef8610a95763bc73c4e2f84fe18c4b789902996321ac6588251296d32a643e8ca91d1639ac7178d1e99530e142898d051c4232a47155493994e0e14660469790ca1a5c22f53c790fa2f946178e2f1875395e43e97c0998f5c8c0cb4caf82ca153a0c4c189292528f61cd8a3d088132a62f995548d2f1b3434b4c4190f260c25edc02b01cd1ca6132863e8d2f21949c38421081a105c36382f107fe5d3c73c8c4128ae12cc25484b90d2e1aac06a886506ae118c66380b50dca5b7413a826504d216ec3948e250a060e4ca0094ab0ede0eb40cb85890bc232a46578bdb0a26) (q (ReplayFast.packedGroup 6 0x3c0630f86210b963afa773c61f0c421874ca58ee69dff225c4bc84830a6a3d9a77ecefd1e2a3c3cb0c96d092b73d840d98f411dfe3df4780895b12f6253c241935c9e03154c2ad94d500a23c824adcf410a6a3ddc2b2895a9dff3d840d9857529464d840238f2b1eda3c640918f0892b718747c099488cfb188c30f86210c3a3bc42468ee48a37169424c41b383661a143368f410cfa3cfc77f8f011e4619b43428f3f1dfe256cb688f3f0e6613347bf804d0cda188c30e88ef11ee23cc478889712f225d44e789c10906146c35d86b5022a191479c849d1ec93ce6328866d016e5acc074832b0df2646c3c185351e9d256ec008f38899b188c30e84cd0a2a25bc4ad58018e66188c30e882f1e0b14544b78975139a271c37b86452e213c060d9867d0cda1a1479f8eff096a3c0277fc7330c46187425a8f051dfe04a4c00851a9e0b1ccc1a2993b054e23bc44b8483093a3c12c9dc6230c3a04a4c9d97809e7f1a14311861d1e563cfc39e84b51e1204a4c9d96d0b27305640ce4f6d8c4212d424e8f091eda00e461c4f7f9efe1ccc39e8f3e9eff1a14311861d0a2a25b444b84831efe4d7624e8f6c9eff188c30e851512da225c2418f7f1e764d727bfcf7f1e1d60064b6889709064d7624e8f269eff12d477e803926ba23bc44b8483093a3c5279dc6230c3a1ccc28a897711f253e233ec1b30cfa3dfc285874f1e76187439c86211d86169476845f79e064fbc7a542ad82523cca0d9c5f71e82188c30e8f61055a06cc4b699390a293cb61a7944492fb651c29a80e70ab260020d9c651129a25e42668f55016e5acca0a84dd1eb217440d942ad9e263d847a086230c3a25f428b897711f23cb433f8f25007a0ab47a54f2d9ec23d0430e862312fa145c4b6894d099a3d544bb88c112f2225c2fb86510c3e18847ae84831ea212ac78189ef006a3cb405f983f1eb21d7429d800f019e606e1a98f4a8bef3d042fb8f5d1ec219fc7928f5b105e606c799594f865603aac0dc6230c3a1ce41a2981b0a2960060248f1c8bef3d043298f5b0bee3d82b0cd80109053e062d28eb68bef188c30e87330bee14547ac896d12e6225c4d084831f023d442ad96191e396536311861d0e661452ca4c62132923acaca5c5af1de16526310861d0b5e3b027c0c61f0c3a3e0229ac61f0c421d7429a594784863c749ee8f4a83671d7432b86550c3e188429d8535028a052c2a98f1d0092090c01880e7033206cc0f3862a92fb049479945f78c3e18843ae85550bee25f429a45f78c3e187441785550bed651605b8030b2731ce47994f81905e17da7b7c12332413d8e05880b7276d3d067b18f40899b188c30f86d909993d06c9c8f411f013d8ec9c8f8112da225c2418f6f093a3d8ac9fc07f116a25dac9cd9451e1a188c30e993f12a225c4c9c8516b27f65147868f630c461884c9f59459ec6651425b8f80b28b65144b688971ec6120c2508f6e8907188c3108482b28b3d0425f8f809e8318743118f40b287255c45a96e0b27f127cc9f4f418a2a1cf47a05941912e5a3ac9fcf6f00b61212c9ec8f92f0164ee28d897111e564e60948f4083ff2414055830f03fe22521cbc767072d64be443845eb24b008416b83ae89a31b642685921806a01faad3c0530d0a4e4a2c9d3c52b4e164ac8fc87f0c69646e41886750df154c6a8f864f2a61243e14b890eb22f5b549db4809851a2022c8ac78b0f2a375abbdc0bf2ef518fe447871b0c7e09a4283573f80325cfa9b3d36705c52d365b08b4d32231e0c73c47718eea1dc443851738aaa45cac87c91911711dae13b827917b91da63b5876910e1641e13c844d019208d2c82c6830f55640e40285e9106d0dbe07f836eb1ff0abc1ea58fb8d9e107c15782feb1f3223420d94d6b1eb1c242888744995b32b40bc42bd809e0af2042c87f0502144c31b4083810a000404146a38d4621c2c77c893270d63b6b3d803129a601941bf58e38bd214bc9a741f3836a07cac70c03f05564f2e9e58172b1b71c2c4db58d98cc24e0ac18d8312469635e1ea83cd0ede0edac67c5e90f064c92ac5c26904de0384c3d958b0322023ac64c41929ad630e306884ab17f21ac430874cb16b1afc3629418b1670a2c23058adadba0d5ac53c0c306b562969b492228ea721ac43087508d871b0c35e941882f722243a9417582f600140ba5893878e518a8f9c05b0e6a19bc8f958798296052493e5877aede61ec30c5809845608bc86d575f8cf260229eec67527b94f8e01d975e87e705741f94a138706284a9bec5e327c50cde9be8336afa31b94be8555584865552601c3c118055e561df9794a60320549805845910e6392beac40130f15d264109748aa9b1c54aa64c6f903231ba67fc81b19fd1b7e3e486deaf1f1a9cc4957758dc661daba7c0352ee9163e311858eabc3188caf0573388d25f52acdc2992e654dfe0d4959aa28b12fc3a74d13ae9e344a19bd1452f1e4dfc19b906c9bf337e46ff850d1c015d3eba78353067a0d3c81c574fae9e40f419c9056ae9f0d44ba7584390d621b42cf826d0bb55d1eba38d58b083156484a5553aaa64372b78d6f11b4560c686e855b2475606e4b789cd0c85604646089d50c85602e082813a8d431a8416e490f8dc2243c4fb4b1790fe2c5abf7c56b29455fb6ba685baafc31594a6a57d18d425fb2be0c67300b6) (ReplayFast.packedGroup 6 0x140424293b68a8b13e4043876d10ca218c28584ff891a13f60d9850689f3167427f808709f215dc2d044f98c3e167430e84f90a8a13fc2d18ee889f3151428584f90bf2165439444f98a8a13e413784fd10b221a42cb85da89f3151428584f910d614f6246850689f3167427f861d1d6e151430d850b0a7a176c13684f910e2166c28349778822535a4b7c5350cd6134c2ee459d8b4a1516ca484ff8b3a13fc30f86210a161514ad88ebe8a8b13fc4b7859d0b6e16742a284ff010e1df442d825304c221543108ccf12e705c464c991892df1884696459d8c3a18842ce467da71616ea2d3c217104211022a2c6210a8a18742cec4ff1d81151627f86210b6a3b1227fc4ff0a8a169430f861d0b563bda2a2c50b0c3a215413082530c3e216c04385a70216043c27f85a5091a0e742d68553010e1df442d861f04a6098442a861d19c215143e6974d0eda32bc3d493db080e36da1cecbb717721df4340867b098216b403a8ce11ee210041ff8e951d0a36dc3e48093073913fe2d284ff0a16169c42c859d0a02134c23987c50f7a1f2430d80870ed2041c30e85ad0cfa2e44335467d810e1df442d825304c2215430e850b0d0219ec3a584c12c1a01d4747867d19a51676434859d09092166138861b0a1621c4246859f0ba6140227fc86d0b4e09c427f859f0a8e021c3b68475021e042c2d2885892a70ffc23248598e3e1c8c043861d0a16189e5c8866b00621a0433d84c1012636822d3c0870efa216c42c825304c2215430e850b12a6169c2d285ad0b561234281968b0a0e11cc26984d510da2e446698ed30c4e1db433586810cf6130403a8f7107fe10046d08e8f1cea024c7094627972221b4239974d3086167c74785e10ba2099c0dd84012f8e1f6c0b4817113e634c44f486271daa20dca1e80e30489256e13382449033195c33387a28cfb10047b845a78a161d2440c8553010e1df442d861f04a6098442a861d0a1611cc2d285ad0b56123433e8bb71dee33842838caf1bae1a0433d84c100ea169c7b849538e46125c2834819810e1df442d861f04a6098442a861d0eda19f62d285ad0b5612346708ef72e9a151674a8401323205c47428d431b6e105ca6b4211842200c2242c26f09f6177a156c285286d021e311861f0c42187428582ad090a021c7788ee50a8a165428085030b072194ad045458a160ab424286230c3e18740438ee50c423bc433e84cd8a02140c43681b384e2167a043c2ad010e142c2c181b3099a1404281886b04de177a0d9c583055a142c4a985010b0611d424281b30c3a20642a28b911bad254e04384cc9033188430e8ec08f8320542ef47298a02140c43595d08bf3175c2ec886b2bbd17de10b95488b07188c30e8eab090b16d42d280871e82187c310850b0b6e160c7798ee719be1e0c77a952d110a35040b8848507fe500a2c1c5af0b4a0ab47a086210a1617dc44285828bef3b1476387831d65160e2fe8729260114d640c881d0cd50ab629a85a5010e160c7ae82ad010e160c7bd81b31e8218742fb8f750aca3adca6a855b00a23c7a2fbc61d055a021c2c18f7b0a6a3d042aa85f68b0712cc2c145f78b463ada2c1cf41055a3d6c30e861f1d923d2c4198ed5102a221c423453b8cf2155441994b48a6b188430e8ec10a160ab4adf448590b6094c130885529790b260838506855b142c7a081b3010e0b242e5853509663d642858f41010e0b242e584cd036614d425f84b30c3e18843ae8f51090a255c4a988b512fe14ec002800d1e060ab403f44858c461884242805b1e0514d629a84b51eb914d67ba84cd1ed6188c31084c11e0e160c02d85352d8a1212266c49d09523d72164c2c90c3e188475f42c98592133227cc86d09f2167a2d3c3ff08024f6c74a45a18c3a3ada016c01b005a066228ac017145d0b267a085151e8206cc04385cb0592160c2d0847309aa169a2c1c58309663dd42ac8f1e8b4f123404381b31e82188c30f86211eba3d647a884bf0eba15647818f1d00b612144ab8953116a25fc29d81531e860a842d3859f037601247b78f128593172c2d285a30591169e34c87c10cd50b262d586230c3a3b7c04381b31e82094c13088550a163bb42d6848d19ba5d34b0a8e931c8a1fd48dc8401059227e446b81d70b4e4d84a5184b31e523c5c33c812327c1169e3108f591ea214d4b6293f88b4313342698f410a2b188c30e8eab0b4217f42d38ea51d621e0c75744cd8b4a187c30e8ec8890716542b185cb307e19842a44087934217e424184711e82256c30f86210a2a3c4c2668f55016e65344b6897712e625e447c89d712de25f47ac875d0a6a14ecca385530ab205140a98f1d26be3d0c02482a1077e066404385f71e4925be2ca8f00899b1ccc266451593423d044ad87330ce2188c30e851512de25d44e689c71dfa1914c0d86fa9dfb58d479949a1893a120a2fcc483093a3d6c7a0895b105e1ccc33886230c3a3c12241c95b0e66188c30e84831e1e3d42241c95b0e66133477e8f410366188c30f861d1dfe14544b68973112e26842418f691eca20bca7b85f91e2a08bc7a64eff92b61ccc7a086230c3a154c2b28eff12da145277ec95b03663c647a885751dfa528c79d8f269e33256c39986230c3a3c3e241895112e214524becf591eaa3c4c05b897c9dfb011c9b094a31df93c2602680b701cd))))) (q (q (q (ReplayFast.packedGroup 6 0x2bb45708ac112621bd492492590b7e497ab26c2872c995fce1438460af8f24c41c45783ad020a1c237938728ae1174a7a888d2f062b6c20b8b4d264a2e4c5d0979d8bca2e3abc1c6650caa1e8c77287aaae6f5cdc5e2575b8a1e144c5d54b0f88022c3c20b8a9aaeab2a7cba68aacae7b218423157378bce2ef27c8cf971f2a16fc7c857178056198c4358817064e0df2b8ac47308ea5e0ab7cc709168d231656d88c5173655ae448956a9923143c54a48c5918a3242aaec88730ae5232648cba1308a2d12462d69d19222c145c48aa7070e03e428887091189324643b872b12ce5a74a9c8b7717122a9c5b3845703f6201c31180f90a221c2413c8c912df25c52648c02f004a00ac00e955d192229dcc4e8b9eae2b112c29592deadf311cc23a96f931ca21842eb8bb9ae2a17b42f98bb8ae2b2ac42f28aaeadf32a6c2f98b54975f5be42fa85f3175d5be655585ef15615bde0ca8588add317fcb40483d889620f2097c281025e5b160df89ab01095a76393847108e60444284568b84da099c124514bad16452c8c6568b866a0d3c8fe56858e361402b40c20d2bd559d64499448acb7523440b83c3108d59260889364ac8b4dac9c354138822117a3dfc4110f7e0fe413394128d7b193c32d86bd199d588e1438248ac3309fc71496492fa9579e2028ee0abbf4e24af455d18506586aae0c5f51a6156c63b8854e980b30146dc551f9ede547a602cc05070a35a2ac0c1a9080258a2abcc5ef1b4d55265fc9932a97b31dc1c28bd2a8f73da4231543784ce09c4b22543190c61192a08c8610ef54ed6af48c332769500e32896e8a7f309a4432837ca76b1bf41bd539d862a0d5a9aec0e706b945de3b6854e8f2b579c8bc866f22ed1e2e3c587950cd54c4e989873d313d4c4e9898739264d4c06af486fca2b74da48ad52059ada0e1460451bb9b4231fc6d28d991b0241446d147bd8f7a1f242134f81910e5d6a7bfc68307961eaa7bec32506423dee37484409eef0cac0744f7589c21bf27b8c3c705de5a027b7c4192cdd3db6b11861894cb299430a4f6b93020e627b4c26906fd3d9ec1980e89ecb0114157809a9ebb041c08084da9eb71d7c1cc4f5981b614527aac71d03f12f6e5ed835c9ea30d54bf84f4f843e051c0bc436386c627827a6c42b2e6e0c3a7a1c10506fd399e3d881ab0a221c2407c84ef2dee164250ad475142a399a7a0cf41068261a27a0ca0322b20d348364f3f87121d3279dc7c932013ce62468f2b8a460b22794c4b924f53c9ebb093b52fb5216601a88588b9f1b9c2e784dc9e4b5deca8684d89e4702ec27b84d88ba3174411c86109e4301a41be4f1fadf223da78ec4e12ec13c662e5854e9c2320847084f17884259ba11ac1fb089608d278ac6510cc21eaa787c2490b020912783c3612fb53c16330854e8c5318a4ac04f03887207ec54a893b0a16238409f80c32cb53c0618098a68ee71dcc1db4eff8eba052cb4e4efd8d02535277bd1bd240a10ac9094ef5850a0922779c05b0d2a01fcbf996009de311640d488e49ddb334c07ec0fd19951bce3c086f3106d3b9e13684409dcb223420d845e88ff223423f4ee3abfa1412770c89108bd3b7e2879516993b206c64e4edd902e230a75fc88d28913ac644684629d4b22349c34e958c9e196c3d54b498a262d24a254977911a25da5abc32101722d5a437c86b10de2194c1c94109d270e14385887f010a144cbce4e8590fe021428995789c8b17342a44e139ce2644473d4a7794ee29cc018439782a60e5a6dbc1532e7a0e5a6a0d0b30faa42da69cd1bb04e53386434859e99bf20641e74cdd807a0aa4b4a80ca99b7196432886d08caf197c32b86d0999f52dc3a64c99aeaa0b325dbc29500b20734b3a4b918242033a517c03b0452034a4f9c6772e2a53e24d0c9d528892616330971692ff1b6c37f497db012409c116906092e734ac75e85f31d6d222e027943090b70a5c051889490b304848f948558cf25a14a5a485182961564427c75d0a711e8602680e6861b4e7418646278ce65e04ab997568c3722443a645fb8be609eca8245f9841a0a242ff82488b4317a4505459d932e26122a2c26708c913f6428884f0a5e16442e38485933226321cec28d2b81021e3118087073a187c24286210b4a3b82130c4171211094eac5947a810f021c28595bf0909021e242839d010e1df442d862304a6098442a86210bf617fc2d285b50b6e34e476e8cdb12e63b8a10ac76d0ae21e8a108c215042113e6020994489ab0f042204485873a188c30e8eaa873b021c27c87eb0b3a0e742a2886510c2218c310861d0a163b0424285f909f2219428586210c3a167476084fd0b2a141c087839d0a0213542698547010e2e4c2a2864f0c4d13f630e859d0a16021c27c886310c221942a2839d0fd6188476084850b5a13fa242cb911726159c24284fd1cea134c24b87a10cd513fe27f85ba873b16843e6854509f22194043885b0c3e094c13088550c421874285859d1de212342d185070216043c1ce85f9910e1e8a2d0c4f90b42187c310861d1de2222c77945a18b4a13e4043861f0c3a1fac77b454589f2224c30e85450c3e142c27c886310ca021c3b6862109fe3bc22a2c59d09f2142c4308865010e1db42a285db04de141c310861d091a3b022cec89309f11516310861d0a8a3b0431d84f8890b) (ReplayFast.packedGroup 6 0xac00e8a76961b1c2c5d54b0b96765d345a74b0982a62c1e2158399272e519257ed51113a12bee105843c815302a4bdf4af390f22c7256ec87931752b061cd83f707ea21a47734ab98e161c24540cb272d3a2e2253cc69526b1297e4348844940f2dd4ba68bb4933f116422d8b20927b59e456241b588e211cc0da47c188e611d43e0465d88e211ccb4246098502144c58b41b58a46390208cc119036a1824082828d2c821974a9c945708c62194a90830115362d8459f8b551277112c781466997725cdc55c465d992e5142304d595023116fe2fe9714836b0464b208655003a06d44b382c30b7e03841ae45bf836a259c1428105004a00ac331865d2cbe5974a9083272c8a5d7422e41b5ac821994017802b0cc619741d981b52c8a0c9cb2e9520836b0414a248d0b28f22194a4d837e823316fc08c8669036a24ec5538acb149a2d74b4e8b4b0a220a1c2f086650caa53d4b308b610f4a39e43d9893d15e60e1c37a925324ce18245a6493d90ee5a745a587090c4654e4c778b3f16aa59f44d2944a92772934b4e94572afa2aa45588a8f0a1e59e452d8b0f156e23762118ee0836b06d4abe8a8f04d72244c7241b5949a06d41358ab5151e5a745548511082e24245588b0f156e170e446845e84d729342f098f9035209f422c83d72d3a009432e847108e611d4a2b9479270e219c20b886310c22194170976b286e0dfc2cf80f115c61874bad8635134a258c4548ae715ba2b7c5708ae92a52170cacf41b5836a09aca3c841714b919a608c88dd0cd2259c2029479151d19a654f9479082e2b42135c41928f106d67b78a5a82370a1cb3041198b7e29342f0826b0cd206d408c811b11bb2cec4b38aca823754e4b4e847108ea515c08d8bad170e2dd45e280f908ae07ecba695e70a1e2ed45e5887f29cd046eb4e811b16d2259c56e411b8236515c46e8b6d12ce2b8a46ec2790a1e545c54a89a70602237c1ad80c30469046ea9c8b6512ce2b4a08cc1b50cd254e452682790bc25a74012865d08e611d41eb845903522d14a2b893d02322de45bf862301f2143ca8b89a5115207d40fe8b7d0bbe218443598e508c60b847b441198352116413c85e12d3a07ec22588dd174e21e49e898bb0232045c08d922309763f4a46ec1fb0352116413c862301f222a413188dd127608d47808438927b09e45d68b87178a188c07c81fb0a1e3bc44d8944b31362f2c5e7871188363b820daca4d2d3a06d407c8a791ede2d2a0dad69d127a19a4a9c8a4d04f2178438881b5151229b45378807089607ec53594572bce101422f8a811506218c72d944a836b19940178f6f076a2d9c145840f036a50c41fc4711ad3a24f4a9c847308ea1c440fa81fd03f62df453785df10c2536a49ec61d0c42188c5d38a790b522e8a388d53904f25a7449e89b1133e3dbcbc88711035e2b04a2b8b4b1dbe2d52388c4591152098c46e893b167e2d8450384592d3a0d7c2338807089608d421c8437072a2d2c73c88750f6620f49fd8a090e224fda4cfca791512515c76f8a80927b11641eb953904f2199401286550cc619742388475127a23940d181af14be0b845608afb14de267c21c859f060221b41bd4afb9ede16b45a74ac1951216b45da4a5f8cca1954331865d08e211d452f899f0b3e29ac43198e494bf11c423a95451ede218c2cf8b4e8cd3293413c969d0cca1954331865d08e211d43348b07162a188c07c8ac112ce2bec22c9457161a143ca8b89a513622bf477888a914be068c0d795451612218c2cf4afd88e611d40fe81fb161617dc57e4ac1958219a6526969d28ae19a457185e115ba032413c850f08e611d4576844d2a2e269c46f8235301e2b4c2fb8ae08cd355ac3344a0394fe17dc5374669949a032410d802b003a03945cd838720da1bd45d0426b843616fc015801d28ae4d740728bc127762b8cb4e8a4d043609acbad802b003a03942f0992f17824eeca68888704f2009432e9413080a118c33482e104d2280c1bf87032f8e2c5c573541395964eee332802f0caa00ac331801d12ce61141d993932aba0c9c19b4bc1958261145794669aa3a2b9a135cee1110e1994017802b0cc609ac4b39845076655745e0426b910e118c38e826904d65c5c9dd887107e219a29aec88704361954015801d325e118c1349413277653841768669080a0b0c9ae54138b7e559ca9c9457149a1784b4e8279005e0094015801d08e211d45cd8b8917262ddc53b887f0a1a188c07c944b08ae07eca7389b1171a3bc49b5d74d16cd2f0619395a12a1d29464dd87b30f622904ba68a50977f21f431745bf8b7e2932498c88d282523161ff992e8b7f2314a7a85be90cf219c5e0887f178d219e43d887d177d16feb4e85bf12ce0a1cb3094792f0611bc23a84170cca19543d285892afa108401783b308c64dac433886510e6515c1ff89312cce5b241ae80c3046e14ac5c98169004a168cc0080f11a7160065b3969d08de11c4140975b0c6e26a44d589f5037e04ac03a84c10d56464cc6f8cd6ad930d54b64937306fd599e1ab96c906f524c632a802b0cc600749c9832715e639841c38b5c8b7f55f4b40969d08e211d42df93872a72515c4398863111a2b745738aed15c22b4c5718ae90c4603e43849667100a115c1018281134a26b44dd88a90f62068c2cf8ade8b7f5a04239847515ce)) (q (ReplayFast.packedGroup 6 0x288c59b8b830402295407b81ad1de22f1caf38b7084bf17cc43c827b29f604640fe88051352235412f836b099606a420081d28997267c59080f727a206ac568436b90f217cc0fe827b29f6269c46f811919521134402825f0462031c4d289972906029422585c713d226a44c788d508ce11c423a83d72e9a579c1b581ab2ce214c429981d1024601dc090811727a2116c42e8a1b16665e7c58b88a50de61a3c36c88e886d7119c5108b7b176606b455b425f90f253ec4d488d504be08045298ee12bce0ffc99d8a4084bf21e4a7d89ad0c3a11c423a8201146e116c3858a5084030a3443c94fb1352235423884752892218c22e83ff080a074cbdd81a30352167c5b54057805e0094015801d14ee2e7c13f8ba110f203f4316861d08de11c4239847500ae234c46a898b1352626ca7d850b0bc216240ca8ae7177217dcaf585d70e522a8c1368869155259f42cf84e72ce22ab202bcba101fa154c237847108ea015cba6836b040206542c485e10c06097c3d88b8c84bf11c423a974d143e21e413f94fb135227d43ed87810efe1f7c4c7846704be132cb1481d30ec259645c64761806e1a2c0a593d5118e225c4bc88ed0a6e1c34bb09670899706ac5c6425f90f209fca7d89a913ea1f7c3ed89a5132e263c4d6861d0ec2281c26581d704be06ac4a94a0784fe21e4a7d89a50c3a074cbdd825f12a7625c5d84761acb22ec4402950b04b226ea265c0370efe26a44c789ad08ce11bc239814b27aa231c44b8979109e14dc40296711376016cbb08f53098e2252100c27f10f2154c233846f08e211d450b8ae7155a06acb1481d300ea05a401b85890bc253ec4d489a5131e27d44b196712cb208043ed87df0d1e016c0a5878127aa1aac46384c1112e25e447688950a16268c42784cb01f61c34277436b84fe2e841ff811928f20dacb288a2886d72a4c57383ff142e21e430e84671dc22ad43858e85010a06b44d2967d1545015e02b83ff080251e454f405784fe21e4237847506d616242f094fb135227d402b958116cd0dae0b4819503a606a454f405784fe21e430e846708de11d4497805704022d9c0d487b32faa46e4b1b81d30fb60a640a486710d2201640b4803727aa162446385e12732248447694fb30420dac4d2870f2cf908063b0877f0fb5015e497898f04fe596402b81d303522b4202bc27f10f218742a9846f08ea05a401b85890bc253ec4d289b100ae051c0bc88c7124208044a9820315a20dae3d997d51eb61f6a100c46708e611d42fb86031546285c54f82012f7258da02bc9970bc200dc2a9847308ea542c4a985f70c062a8c5738a9f2cfa1f7cbea8ef12c6e0dac345814900ae0b340bc88cf1205254e2d18bb0906f0e6c20283d08cd30ffca3c40fd81fa2e820e4c87d08e211d43ed980d02571ecc50340fd8232254c07e8577106e18b423984751432175c334847508e6175c43c877d0c3a04ac5478863112207245428a7f14b6298c541880514f6112c22d870b134a26dc3d887b3158a29b20e4c89108ea11cc2eb88790c3a09fca7d89a5155e112c10f8b9f04fe53ec4d489f510c60724c0687db0f662b14568c5a316d52b1623884752e9a101451e8b7a956f11c423a8b212e9a2caa0e4c86307fe10040e48ab7164a28f45904ab790c6116c9e880f101fe4dd45bc8a3d16d12abe55b8a93155e2ad4573845b100a636a547cac531ca2a3a562c12b14ba21e410f944931ca527c5688a31158a03dc22d93d095a305a4015801d038e039c7d64a198c5a218450c95eb0cd22b4452ed8e514b92b464308ad131ca2ba2568c8790efa09fca7d89a913ea2b44c7387da95a31ec43d998e508e211d456f974d15a12b9e23884750f621eccbaa4a1990d61ffc43488790c3a11c4239847503ea09b4137859f0a1228642f98a5b156e2a4c5568aa904fe116c0d587b11449286613288610ffe1df45378465082e5124abd8ae914ba28c45478ac504fe38a450c844b15a5286650c8467035a2b9a41bc02b0cc60cac5a5883702320f1c1e0832502562cfc5a7c43d087e09944308464969721e4316861d08e211cc23a85f31772296c55b85f72bd6175c13f8aa303ea09b413788690ffe21ac22b85090b3e2aa455681ab0f62289458ac1191525289638a9738906f0cac015866302320c948a5812b88de4b1207ec9530efa15dcb40979d02d221e4238847302562c1441b862f29f6142c140827f144a567472080fc906f5a0443c89a713d2588c10588370dea2c5441d84492afa2e02540c20b2c4504ae01780250056007453b8169295e11c4239812b0a16588c132826f0a06313cabd975b14a504ae0b4962310f209fca7d89ab037e26940b4824d018652bc30e81f504162ddc52684571502399409549538aee254c0ca8b4a969b55644d34b4bad025e74237911492a715fc4a94a6f8bf6541413f8a5a92a721e4316847108e611d44a9910121fe3c6c88291070be62ee452d95eb0bae09fc0fa826d04de21a43ff886b0b3e1424556858f1551254e3be862d08de254c334911492a721e4238847308ea17dcaf585d704ca09b443488610b3e29bc2258a5b156e254c5564a6f90f22e0c5378b7b12a71ec40d5827f12a6646259fc44d08922a8a584c76716112cee3818500906f20dc58ac807100a2df2540c0f901ee2a020c7c18f08320f32587c02f004a) (q (ReplayFast.packedGroup 6 0x1e0423a8473036e2e1c2fb8bbd0bc62efc4d489f503920ffc4c7812b0c5a199432a80570f4611c412f8b752e9a2ed4297934f2682164430984bb0b76068c0c4425f88022a2478b8aec84ab2e7c3038780836b1e045cf86070a3e2e4c0da8ba0843306dc239847516ee17dc5c741b5973e16a43c085ef177e0954b4e84cd036e14840da8b77143e2c9c5cd82191499095628f87810b5206dc5cf847308ea2eb45bc8ba710ea17dc30e85ef177e2e944d489a5134e26b4402898f13ea265c4f49903106e097c3d8852f0b220954a85483790ea11643d987d91376326c39683ff1dc22eaa28fc51f099b11c42398475106e13345c448378f022e7c30387810b52199432a80570f4611d49a085c18b824db23c0c057171516a602b8b8b036e11cc23a85a9173e181c28586650caa015c3d1846f08e211cc23a930d263e2e3c2978b89099a2e32331c7b310cd181e3c18ba08b8306dc23984750b5317dc5bb45a180b60a92298d4f50c1d1216a3c965101cd06de5cf883710ea201c332865500ae17043d1845708e211d40db85312dd22e2c5c787830c3e1214ba68b8d0f62638c2d0899b129218e431d89f50f0226ec3ec8b9b0e061aac3a5448580ae2e2c41b81b70a622e7cb748b8f16ce1ecc2428b8d0b52187c43a880708ae2c3c2008c9b13e226dc55c957d173514c62988aa6836f14c40db8a9b0a622e7c41b80571556046401584290cc60ca43c186650caa17043d1846f23da14c45cf88371562015c5558783175e201c33286550b821e8c214802f08de11c423a8f6f0b7629bcba6842b076e4a120dbcb93036e5a0441b86650caa015c2e087a308522e7c017802b0cc611c423a8b8b171e1d143c1937d02322e34194974d23fe0edc94d842b25b906de41b85c1173e015c238847308ea2e2c5c9860f2ed621a4469974d0c0e06da469c47308ea015c2e0860f2ed621845a298c90b7506de01780250056007423884752e9a167c5b381b714ee219e20091b08c1b17245868b28890b183424285a0908f188c51245318436199432a80570b821e8c5cf846f0a62185c41b8b8f319e2e2a41bc5c1174114c6a2b821b0b82015c23884750c3214c4af5886910c209b42cf805729b616ea3e0d745010117062e087c104ca513a3efc7b1137a282a28fc51f17111706a2b85c08f0321ec2388475157226ec3d887b326d62e322e0c5c115b6220c02b86650caa11c423a957d2cf2611430884630f52099c4238ce10b751d162f18b8a8c1b14bcc7945c190ce115c5cf805708e211d4aca8b8b17262e6c55c8b8f149a4df430e85e3101e512c2e08b8c8c0f1ecc5b345c98e121c5459945c1ae9a2694bec8b668b1f3d5430d84b913b914c623984750bbe5dbc2eb447da7625d5a10cc4670efe06b2101c513070e1d120ebc47108e611d4894912d09c6447a02bc057173d03f613f986e80af168c02b8b8c80bb0a2cabd40578b66015c02e8a6b110e297202ec05700ba2d14501984515c1017602e8b450c1a015c29888d303ae1e043cf81ab0c42162c501802f004a00ac23784750232221c23e86250c0e0a444848589108e101440b899f043203f469c82032b5114c602e8057168a1e7c0d5860d08de11d40eb878108fa181c484858907fe565a23ec88731ca2b8a0ebd59500ad017602b8b450f3e06ac30687b11046154c237847108ea21f413f805d022a06d423e858f12a6075c0e981690b12178431989a9131e27d4b2c96710fb61f7c298805b0d5619c450384c10f12142c4f588b3326d163e03a89532c5111f613f887d0356188446988d5131626a4b2c96710c66626c53d85c1142e2aa427488da83a353a4319405d968a183402b827f10fa1e7c0d5862108e211cc02e816908fa626cacf986f1352269450c83ff11aa263c4cb81fd0bce4f4c08c81d12ce2221c230826504d215e4423965b0ffe21ac2e485090b8e2c742c78117149d171e22b845b164911f623e85c7145111f613f887d035607f453d85e71352269c46a88df03a208c4091847c80bb09fc43e879f0356188423784750b12178431989a91362263cb388a1903fa017441b850b08e211cc07884e90a062e2250cc9a9125e26945148a17143222a407c80f715525a745494a1983ea080c551948d311a0e4cbea8a9e942f116c58a405d84fe11bc3cf84750b12178431989a9131e596429889b110fa06ac31081fd00ba20de58e8ef108ae116c08c8b25106e2c8202ec46f0f3e11d42c485e10aa6017423ed8451461017613f86331352263cb38805d104603e4462847d1cae281e33896fd1345280e300971492a70ffcb61460d80ae2d14306846f08ea1e7cb7b485d850a0384c0545c78a16144c28785c715691e0613b827d145104ae23884750f6204aa3bfc2811d09015e02b8b448ec311c423a87b10f662c2a394d61710c24e1a32ec47308ea26dcb3e8805164a17dc59645c78cba2aa202bc5b300ad14ce44894d686df0b1c1b744cb8c42187c5d8405780ae16bc5c9420188e611d450140fd882e2b4a02bcb0f1742015c2f9887904f653ec4d388df134a24e407e802b0cc611cc23a820102322c9c5c785f716ee0ca411a956101860d6c582436b8896530a100c21b0c5a11bc23a85bd040205a4612425f88e211d45b4974d174508060fe85f310f209eca7d89a711be26c430e846719520464226844b04be) (ReplayFast.packedGroup 6 0xf64014801b079a039452288370702414a12dc29f0536096c2239147065610cc659865488670a7c12d8447237d0f36aca802c84b7096c19582a1053e00b4a5c83cd0f765b0c20b8a8a879b0f64ace8ab307060a7c8df425b865600a400d80e504b62a92101c70b10fe514c488820284b7111c306420187b20a6c14e829f229e451c1b09142836b1b3417d418f8ece4ea4b80402d836a197455e818f036a00b4ace8ae4836b00b4ace865d051a117420b8af1172e063e1ec829b053e0e0c730402d87b20a8414f8ad7125a063c01681b516de080457d8b630cba2bdc37a844906064772100c18f005a2b5c496829b053e0d5c54e829b00520a7c00d80e515ee113468941b5925a55f44008a9d0f322bda016c20105360a840da83cf079a00b42bf8818836b2b5c1008ee1031e2d6443b83d90e16242451d8b5301ee0a04289845f111a39e40da8f1714cd06d60da84348403063c56b83d908b6108420b842311a61c2c43b8a3b1cf2299c07b87b304fa08040da8b3d100e1e0412d885f1412244c499945308665f523c0c3d90e1603dc13e838508b63cbcc4e41b587b2116c150829f036a10fc21e87ff16a1080651d818f07b21e0454b844d08962bc459e81b518c6515c10080c32c0e2d4a3c0c2a105360a7c57d83570f01234e5ac957d10022a5c5788799889a1e620c7cad714ae063c20b8b5e831f24b45b9847f1dc22f24469818f16bd24b6150829d081a0fda469ca8704fa11fc5e6887b07b20e1438580f705420a7c20088d3170a515c77b8bc3082e144c21a48d390f60f64385845b05420a7c0da843f087a2eec3ffc7ff03ea187cc4e4867850e564a41bcaa101922912400c891270e06223ccc32b0052006cabe80e50c1900b6c7c802c831f0a8414d84192716063c66f402d85420a6c20d9791079a0f3c3cc802c8f772bc459e8447152d1e065788b3d08922d7a21ad89b135224bc4d889a50c3a11643d997d51de22cf421a89b68ec3482421591c287b30f6414e829f2cf6160c1bc4745a68a460c19c91f08ccb35548b8460d85360a7c3068655207a0cc48a34655865a0d0c82b460d85360a7cb0943d987b2197457743d98cca2c7c32a8a6107b22cd42008ac30c1a2c6414d829f082e457c8e78339254d0f66561832b0cca2c7c30682a100520a7400d888d0846598c51a94d715220394064904d20ee0f6483846658cca1034561466585420a741fbc3f707ea218c2a246559ede2c62306cb190caa183459182a105362c641e783cd0cca2ce42258a9131f2065440c46658f3e5fcc9c5802c8cbb0a6c14f83568cab105c561460d85420a7c305c43d04ca5cf421f41b5842e06d2212c42508321e9a303c40529ad1726181870b2a261d022e3c86910c64f1c22045c182e23452129c01d04a516fe3d981a911aa24bc4fa81d32faa1f6c0b496548b533b4c757850d1dad147e220843d0dd25fc2266c41728f1132e00e88890d92532223accc10dea330a239c24308e302dca9e438d80b61a541c6446f86660e32233c6910ce61ada222d24d24aa438c4fe91528807144c60943718f761aa212fc26904de092212acfed1fea1d9c80a4219a6821d9c9484201952e2d4c2f38b5083af17ac2fa85f11df107264be94ca836f420c96f822b220506d6150829f104211120c4d64b18c504ae2ef85d9102a186208cc88d31c9007600e847f15b5015e1aa82fe805f0ffc770402b8192409a012c87929f500760c4801d154e015c5c581b50232583c1c9802500562e7c0db81c9004a071409580570cca00bc23884752fda0eca0e4c1b50232205c70d8b66836f09fc43e87b3035224b20dac1b716ed00760db8b77005e015c01281c5003a086c0cc802b025611bc23984750bee2e2c30881710be244520c4c8c5023100ae0958b92804b0464a7a8025003a00bc0158a770b5a062402b812b172608643a2847508e606dc5bb85f708de184498c412b8b4a0464095952d031206d45c485b7154e015c5c5802f004a00ac00e8a77033205c40eb41b5823204ac10c952d154e07f40c48b8d0b7e132c5cf802f004a00ac00e847108e65a747208503164e2934078845b04f216dc53b81ab2d3d04ae095818980ae17045c5412b823222140db8b77102e04ac553860b109104ae31c8057171608642f5821b005e0094015801d08ea16dc53b819902e244da08ccba102321e042f48218823304645c98781173e1e0c332865500ae1e8c2d4846f025618e498b412b8cca195402b87a308de4c9208cc11903122e7c2d48781025617bc5df89a913ea18b40da8c9b0ec210140e441b5831206dc1ff81b5299e2b4c5608aca836b015c316818907fe072423884752e9a06d4b3c85ba839311c423a974d036e2e7c02b87af0f621d845bd839b299a16ea0dac47108ea0624ba683d70c5a015c0da9777080506d65cf887d0b521e0409585ef177e26a44fa82550fb206d4270860d03120f5c4d28963283e26b431186650caa015c3d1847308ea24d449b9399129a07242fb82010cba26ec07f957f2a9a2014b588a7906e1080623a845b1ef22cb42978ab6839306dc5cf8467143a171c5c089bb0d5e1ab44018801136506265cf85a90f0204ac2f78bbf135227d44d6887d036a188c0db8b6708b21ecc3318c9b07fe04640c489bb100a59bc10041898e2a172449e8a6282572d8412a8b9f0b52)))) (q (q (ReplayFast.packedGroup 6 0x2d419097f10cb20d241a08b812cde51e422e87552baa580c1328015218a0bdc7df851f05c607341cd8bd90702329a5c4d651170f3b846b54b8197020d041a49160970b08241394b8382b200c25c0d15f068a4a9a5bfc82f106a48aa5bec06131992dee5bd90490cde411a5bdc6730cee42ca4b4ce7912d2329a5bcd25f249241b455c925896e7410c5b94b77a08a58848aa4b758422176a5b9d15320ce0d349114b7190c621b43a84b6f8cb20ca25afc29516bd2db68aa91c50672497a5b5c67930992da60b38443076114e632486d30a7216f426f4b6788d211b491f49598db225625b2c6d3136518368a4860c96c700ecbc380d096c314d42ee4afd8cea20bc57e899a96bf1b6423586750eba4f9c9ef4ab9829608ac01d8ab9118e05e25aac13f3096059c047421387720d720f1c21303b7083c01840638092076c0f18b0f16aa039c11b806296bb2c14b0e4b5984d25542365c8890d9653822a2c39b0a892d5e18d82132ac60df25aac02d161e01240be80e696a71aac9b486b496a301b40348272969709bca1293770e3e141a5a2c1650ef25d4a59fc3552f512cf6338939096731fcc2134b37896a4b2259ac02703392c2e585823704e52cce2bf96e70eda16ac3d445858b0a4d7a596d1152226155488d4b2b817a09ca2fdc807089617ea594c28729bd2c9e26d84d90dce176a592c139143d01aebcb806a953f5e5c54f469faf2e1a7a4cfd797133d2c8ebcb954896435e5cad84b1faf2e574258ed7971a711c06bcb870083df5e5c0f74b19af2e2d5a3b9d7970ee52c56bcb962a961f5e5c5fc4771af2e1dc23b4d7970ed12c36bcb936696175e5cc1d4b05af2e6092580d79730712bdebcb961a943f5e5c50f415faf2e057a50dd79714352bc6bcb95b880c75e5c0314a05af2e2812426d79710991f9ebcb87e695df5e5ca034aedaf2e4eba438d79710e109cebcb827295d35e5c11b9860801f138c02d993f0a3100160078005019d2b6e3388adb0f0d2b9e82682e71f15191e2be94a2828f051c10e8178899f192432384cf0016121a572c229069a3372571c69511d92b8647889c12e112b7e32986d095bb00e4aba4adba74a2792569cc9d0cd52b461aa97f10ca20b12565c35528b92b163ae96cc95870f1cb3f4ac18cb61ea2263c897052a5f242639732957b0054af14ab9929a25e4b8e4ab7867225fa0c7c42b031d2ad66da966b19152ace4d581bf15092ac662793c4955f0654b1145e598ba179462a4aad9b4e17946cf4aab835603f2554d80519a12a9e2f38d370bca34ba2f3c5e70be63b3a523ca471cf52a9655285f11ca52a9669785e31a552a8e00a97248c4b189444288170d3d1ee644187508b8f1ee4c794545880a171c51e83f910c21512550c5592592160497b4a9f808256da52dc67f14b52a763af867510621b6c3c489e3120a24847a64a9b85e2516254bc6852aed11f623e968e9527073477f4a918cf61fc49e64a8f842e2084bc9844114f250042fb4a47948e39d2545c0c92c112a2638d85212a8d2a1e45b9698950b0a04096495f92fe257cb584a83935a021253fc8df320d01ae037806a94f7085c7084a79817e1bac192484989ba1b9c4244a77af2e525a537c10f006129b607180db037529ae3b68a679ee65232531c5130502540a530c6730072297602d8129232a5c3a52dc2f12875295e39a873324452956b7f848694a7052c29c4a51902a211238ac7152a35290e0598a42949f50542fb47fd900a17944db89a500491e2e43688650ff91aee1dc82e52fca0b0a35cc56f291d1a8ec4a8a788ae31db42b8948a8c831aec32086b88d3f1a7c35145438a861dbc0b3401d803a1e2a35ec01d0d79293600e95ec89f3007427c496f803a25ba29ac01d0a69291600e8cce842300741084a41803a63b2104c01d041128ee00e958a8d8700743614a37803a553a51ac01d322928ce00e98b49463007482d4251803a0942516c01d1c6928ae00e8cb0945300746eb4a25803a28aa511c01d305104f600e813c8f5b00743d6408f803a023a510c01d2ced05f600e817c943f0074a044a1d803a51c250dc01d2b75286600e9540942f00749d34a11803a52da506c01d28e5213600e884c94130074a11424f803a093a501c01d283106e600e81b8836300740d849fd803a4e320ddc01d0375022600e808880630074018466b803a19aa4decc2918d1267e00e9833182a580a4cdc82f0c8522f6508882f117a23044eb89d50f121924506499782921d7cacd498b84f62b724bec0b51c490eae33383aa92a71dd4722494991224fc249ec673309924de17395308c7f149431f4935810e3cda499c0871ead0f6600e835f07b2534a496c4593139238e13d88e292230a649bf48d3a89a0b221d5c7c30755217e1508c3489e321e427848378c4262e239fc7090e7d2006197971e8fff1db4a4c47bb88b258123ccc87d2c5d1e0613b8e288cbb5434a17460da956454a21ac107276d03960d595d8805b00b4a7a80e4886757bcb1b43cd83e2026a12dd89b040310042df89a883132214a2a40e58cba00b4072825b157903961008189005a0a6c014801b079a0cd419d959501ca40ea1e6ccb30c1908060c483cd065e0cb410043cd805a0f34aca8a32879b00b41ec8115145a096ec228af0831300b412d959503122c0212dc25b06560a8414f802d2972) (q (ReplayFast.packedGroup 6 0xcb4862834921750d061a2800906560bac02680e93066076406a85b129a90bae19682eb069245e2175c32d22c501961a28009065601942338137228901961758349065e0d14020832d0656019409b8b8080cb0d140208009005a0cac0328109086a041404598f10062083c1a04435868a00240328109099d0d0601698f106fe21ac0ec8441075a2872032c2eb06920d14020832d001200b41958065086a041409a84ab2c2a0d0405a8031230e45f40af84b722fe138c32a84bf31111956b208e7e886b0d14020832b30920d061758349065e0cb48a642eb865a0bac1a2813708690bae8a28345065a45c41999147016a0104004802d06560bac32a8105026a022cc78837f0062083c43583408cab0cb421a8344899f01047bb42eb865a0bac25f916e85d70d14020802d065a45c41999147016a0194018800906e645a439c832b0cde0bac08a813502be12ac8b5961522ca11b434784b722ce1f9c36c8ba90a3225b444b894d099e23b225bc0b50dd651f452784de85d70d14016832d22e20ccc8a380b500ca00241ba83730656580c25b82eb28f112de020832b0cc9119e38e983330fd0d1619698688687316c628878318b90d065188440865b002432a810508ce0d141a0832d23ba0d0c84580b506564b2402684af096e267a332c6650135119e1a2834100120d7c19592f30fee46ac32a810506fe03543e68a1f273226fc2334a1fafb65e2c7ff84ab25a91fde32a834506820cb48ee80090686422c19587f6933f64a40a047f78fee3ffc1b992f3143e267a550c0491541287e09c8a1e95432c945218b50943f0454be0952525a9267ea0b87f786ea0dcc9798673016a00b40208065148204d40a28a1f02be442c97480ed043608241248aa11a791996141899e8cab0d141a0832b0686422c19691dd171e4b2223ac4a325790e6e443947a801f0134074400996a656740048655001e0d245cb400f8caa61a41cd800916a60a3423187f708ea0cac8b88333228e29e4bf880b50642459c3308cdb081a19947db8115147e45a428f8739270642ec8b18037093e003c8b24b97896645e25a9c32b0caa61a45a9832f069245348bc8b8f809a61225a9c0090caa2e3a332c4af22c511d625f8008886b0cac8b8833308ea451a004c65530d20e6c1958b5300122e5c1978349229a3834bf880b50642196430d8435027219946d183831ac92e5e0048b530caa61a41cd832b22de45c439a8333228e3834bf880b50642196430d84350272368c332c2fb081a0b8c586820b2c3910d619597f10cc2196405a83211ad60bec20b840d05c6005401087552ea65912004cb530caa61a41cd832b0e9e199451f8009065e0d248a6918714f23834bf880b5064210d432c851f172e0beca2b96f0972f0fa458682e3050a58fa004cb530cca28fc32a98890e9e61a41cd832b22e200241999147016a0c8428f8b8917270bec6d146658caa62243a7839b065635ac17d8423081a0354b5f8009065e0d248a68fbf230e45f453c812922fe140462f40098caa0cac8b78fb722e245a48b28129066647cc8a380090cc92d4e25d865530d20cac3a7988916a6025c09a84ab08c621941648b93065e0d248a6918722fa29e45cf917e972712ac32a98890e9e0cac8b891690666451c53c87e71b512d4e32a986900820cac5a9832f06922e06c24914c96a71954c34832b22e20cccc24914694c300dcbc647e7a2ce138c8b2466594f2459a32ac65509721954332839b05da0bd41a2834106562e4c53c92db25c63ffc8d5803902522e5a332c39b0caa63041a2832d06820cac8ee8e0d2fe2196432886e90fce1b44ace8ba28cab0d14196834107360cac32a8665082e1034c6084bb05f64774bf880b50cb2198419082e3002a00841d9964501d9199632a8345065a0d041cd832b0cca63048ee8fff25e63834bf880b50ce6186c32c832131220454146813314c250fc8d54a61b0ea0b7c57b961c8ccb630409b8b9a8cab0d141a0839b16a6103432a82fb2d7e3ffc97192f314c24b5232ac65506560e6c5a9842301aa00b4020809705d602343328a79016a1d5425583210062591414382090a020574591466580820cb41a0832b2292476c8cb98ab0d2247545c093ac8cab0e6c5a9840d06860d0419586552106422453c90810cca0bec7c596bf14c241fa332c2eb209a1a4433293ac96a70d141a0832b31822e845d1811518ca28fc1468b0f04e6040c5c9977d1ffe4b8c97991ab007219cc3488059232a2d4a5d1c32b321a35aa5d0c34506820cac2558b9b026a5674098846310ca141c5c98a7925b64b8c96a84e326d236a25cfc4e31b512e6e020832b1ad655ecabe828b297504fe146813e972f016403f88ab112e5f7c96a849f25912e4e1a2832d068247725c4c3e92d7d2e1e02c86912e192e064df88972fbe474c25091d08ccb26fc44b97df20fe128483e4475808261221cdd6510cca2e245c0832b170e2e4c5cb82ff05ee3edc36686c12cde51e422e992f04ca61a48b880b50eaa0c84aea80150a3e42ec171839b039a11d25cbcb93170e1994195809328f21d54c344b9397120cac1a2834328f203ac8454b8d8faa4232332cb8d171219925c7c4b322c52e365c4832d068a47725c4d651171129de53b82e297172c3c0744b89868e0cbc1a08b8920720caca3c80ea97132e24b28832b1e82) (ReplayFast.packedGroup 6 0xe0a5d5c3210646005c32893929753103417f485f809e217a5d3c56529452e9632797e102cd2e861348ba0974704e40998272974364c432c8b0c973f19ccc704b9b8c3218542b185f6972f54540cb4b8f8be65eea5c6ccef152a36425c0c4cf26ad2d5e40d866a8c5318a43e2866a96a717cc68a4b379cba1004661449389261aa2592ce791caa52447404ae79cf2330cb1b8e5c945b1f5423e49bd8d1e64724c5c04b30911fb62b38ea28f8f057ca4547c38f8e1f0c33547e3842217723aac6e710e11b3e328981489ab1f8c3f68870899f156c991438782be1dea1c1c02703850e06b23949086971fa43fc8870868f3d443289428866702e4089432f85060912084d4d902f103560ef81e704e50026004832b01aa5164084945d068d0b7620d965083b3117422f82692ae10426195800901aa133c06a80090656516402594290ca20b740848f51065d04260ec8651005a04241bf8a4d06f60c9c08283a12c8a1d5206ac0d528f2002419584172b4e0d1c1958009082e569c16e804b058a19440ec832f06665fc21a4ca3f1de90d06c47987a86673d0cc244331898216542dd40d585ba00241958f17066619fc17886cd0d9e594422e845f01aa0994133826910c621841bf83fb06820b149c9801700320d24c588330869360f41928441068b19841d94341866600241789651329e352ca2b8f1700120cac199982d05e21b34b28992f08ba099422f886105ba1b3c06a826906fe099c43183fb137a653c1a286c106820d2c1c183210692007c26a81290702129484143838d9e03541bf86c1305a2b9c51684a900e50cce199838306560024ad3834687070ccc4c58f1728ae0b7420b984531ca0bf4770845d10c62184432888d011a0994133826907f60dfc4de84ab0d52352c1c0c00906560c0453c8509068228b4573834907020e1c7268d0f1c8638dc6488e4686930d241c18bd708023082573c31f056d28b651696430641262e004832b012e4ffcb28828d311e103420b8463027621840808d4b06420c9422086510cc254fc9c9433386560ccc07544f183f6262a1a4cbf31896319c63584f1184d0d161a28349070239342268d0e86932fcc2268c6a8667002416e832b2ca2598c20b80d52b4e0b147a186512fe20cbe199832f069247aa569c4b902850cce8e8833325912a86221881f056d0d2e7ff834b1f15119e2339082946302d428f8320943f11a423592cc85bb002419582dd0cfe0ba4a6281a1080a24c477094b085c300b44418a3310890b76170800906560b74267d459068f0d1c26742dd85ba00244cfc2e528f124de430844088cf04940908ff885bb0b7417084668ccb1c7430d446788ce00241959459099d119e004832b28b20d1e1a4986a85bb0b8416e800906560b9417383472b4e0d043328ee1325e59bc22e845f04ce218c44689bd08ce267c1a58fff25e604843ea98af126e4bda4cfc2e120f9119e1a28467257224de60183f88ccb0b8400482e506820d1c16e82d11dc259bc22f888d316113561a581211ffd119e3328e78868f002417282e105ba0cac1a38d4b06823b8422e98e504ca099c4318861111a135423389bc886b00b44418a2b0e990d1e00482e705ca0b8416e82c706560b5416882d31a960d041b9843528fa3b84a2b966f31ca22341a389370a564d9424d84ce926f002449b834b1ffe4b8c090936918b124de844908b15ce420c39a87e7825231621a3c32b06920d1c8598f9b0fce5794855873d02525834776840118851fde2d894a28fcf14ac2519364886b2d5c21a8a2c88cf1994233834b25e61f5497b466586920d1c6a044d5878213541fc96bc899f41f41a592c886830d041a4834720f5119e5c6908886630cc4197834720a910d6107831c85c30b74004832b086a50a4a2e864f0ca20764075990d28f20ee4c4884052c8a0b84c0a8f20886b0024172947905ba653a1a2c38707062f8c2268c2a85bb0024195846705b90d0683b834b254d0b7621a832b06820b741a2828d099e04ec08081032efa352a198d0770662473a32ec6150c3214d4c9346558b4616542e2c12b0c21133e004832b05ce516459b834b20f910d6004832b086a119e33f82e90972577221ac34706920cbc004832b06820b7482e9651051a10d4045988f16a110d617282df2efa0b6c3278017080a4e4a16ec34100120cac1a2942928ba5944327840505b90d161a28008868310d425d832b001210d49ff802d02720d1402581052852193c32881d9306654840768327068201b457b443580120cac21a8467126e531c25bc4052ca1119e004832b08ce0d14a2c4467801210d426083452f1d10d6082813f020a0024016832b009610d417394c7026a577432881d930662904a9081b9302a083c1394435801200b4195985508ce569c3429459086a548406a85c514390c7618e82b688cf0cac26086a708ce548432e85ab01a9119ec2a843586560024025963c856f00b415b8ad2868b0b94b28434185c20824196c1b904e50bae134824880cb090411d8272801301941a2800906560cb408482eb009a03a40768105096d0cb60328345065a00241958341022a0414175804d099e3edc8b88333228e02d407682850282119c257849b086a45bc8b2803723e5133e1a2804d00120414032832d06560cbc1a4914d016a03b425bc28530f9119e09c8aa0886b))) (q (ReplayFast.packedGroup 6 0x26c44693872b85383691192552412470c54e9252826f51e407340619aea018409b965098873fb40184137827e018409b840528ae5124432959d00ea12ac16491ba892706ec255859e80cf124c5014061827e010404d806128f2570a030c4bb080a04fc020809b2b864514a2b813f0082026c030806700ea4e1c432850716fa310a689caed03392cb66898b2d0ab6383281cccc318e22a5465a4755ab3e368226bc75509ad3c66c1f86611e313fb60b0815d04e53efe3aa84dc94a3294430c4f79a97a321a769ced3222d1eae3b787aa9eef0a343154c9b910e326a3aac6e30ea93db65fd8d7d0a2635ea5becc4f16f93dae7b59830917b156c45e4f6b8b96554a756c5cb0a9504fe09f8d74989f313c62c850f1d5936666cc8da30a2230027b4ce6f1cee143473a41d583aa09fc9df4f659afa2fec1c28d5e9eb7140c280961504d209c410244d58dd21b9426a4f5797ba33542898cd29e8339dc61885131ce93cfe134845c9e6f4b7c8538229225d3c869da82129c6b169cbbd481d8b4e5574b22861489b330cc26d84d9103a135251bd5df2c2904fe25584bb027e242474280751e4201142e1845f2ca2117443188651c6a529c1348a370a0e46ea797c86308bd3c861ae8eb8887710ec78dd703076d3ad618a8eb49d575434a3e96489a7300f401f902c96fb315c75585111da12d562a994a29483082c69c4403a1c6156c92a413f883604fa165ce01080637fa129cf2f2da9084ebbd85a72da904fe25d813f28ae101474280750426612c165828d1e41084ea2b835d05760d6c7b284ab00ea2df4621413f9dce12d40168e8500ea2904109835d008a0f14202945709763c6caca984b05960a3409f825316a93c6e25d92310956515c1ae82bb06b62df47b24eaf90da21ac3bd8a2896fb01840168bef2c2a2df4283977b2daa5d245144a41805a3a1403a840528ae12ec75c804530ba0ee478d84051d7201141dc94c7148203bc3288f369483590471a8eaf07b22904aab4f1bab2a612c165828d027e61ec5aac62b16aa3c6c0474f379c6a35441928a149e5f169cbd94eb997ae354256fc65b15bd3ade75b8c510a263ae2790c62b23753c6e7b681c91a4634cc69a8c731a5241446984f03870a358277fd2051b7d3bee51485069df328741bf4a41aff22902776c8872b413b9e0048d509dbf368c60085131b413b4e994855b26413ad616c866a9d5f0064a4e4e858976451273fc9792e75374e67d8de10896374a5b6c00916d92a4e2ac8a92815311a40544e65b10e375242fc3bf10bd2e861b98ba0828f00ec0a34ab78cee2ada535c56d14d52936b3d8a4c9cc3002479f4e5b8012398272ac0092d3528860168a20941b00b4506439180120e421c5c009071538460278e10977721ec5dd498b86aa262a729c27b28bd0d1e1aa83469c9b1dbcc014c0390fa52ca548c3bd1521024e2e5856b0ca2137401386530a9d0236049808d1805172600485c8976f00dc5db4c99852a3262423c45b108d07fe14b81fe871b00241c646f390f61bca4f9c35113e5243e235890e827b00b409e4a2b805a28aa723c5672d4d3916282978e871300241c44bef97de3682721d57d01cd38d600b94a49c53454491c835120c5383e0ca953c971b2e346d04ccf8ede333a4c0d73b13020e5a3e1c3f91c1e06e20bec02d02fa0cba1fac7c3053a0fd2712c5df0bba15ac30c4e1bae6a1be2708c3bf2fa6194c1614e0d8aae4c7a6ebc31906ad28de7078a36971b2e346d34db599a6332466c8a9518e536a6bb8958327bd367e016808e88df0164348846e947728ec6854d6b9a1e2e6cab74d559096294652886109a971e6c5084d459bea007c52c4bb397660f4a6a0d6bf05f51b0e01686c30fe252b269cc0bd065134be91292d31ff646a41c691d89a274c94a608b2c969b18b45a64d0fb1fa1852670c1bb0b2a01ca66fc15f16412d364b985ef0be234da31ac879169a18d266ed877295d33461c984368c5318a443846bd91121af2667c76d02cd2bbe57783b699672d4416f4cb18d8a19aa654c0d701ba00c264dc81510e1325e0c08191006106362ac92c282ff06340bf803099233cecbc7974c8e972184435874a98bf19c45c34ab984221762552c557157120864108c5e8bd72a947648eb70bd634c2634c7690f45319e63f8da51b4259ac6ce47c58f8a1aa2249c7c50925317e2ee85df0ac6522a621cda518fe3604b128da0986b00b400e8844810719bc34880829857178c6a24a398c9e196451c80ee984f19cc6134c298af61e9a613c039255d2fe6ae28bf8984b193c32d87a2952700dc5494bcf80122f3a610c6e90645305619e9058980700b40184bf986460c84328801701dd2fce00491bd24360cf49094bf1a0be486c1a99212942b28540048eb528e92f3e5e7923897c70024835835324c52f5e0048f41229e41841a89228979f00249ad4bcda382418c19f923881075c2c0414bcb8cde48e25e4c08f30b52f1e33b961e811304d40444bc584fa2fc25e1c40117f91f0e3e183f8978306a4b55963696b312fc5ac4bbf8f860ff2045c08b2a752ef633f9428977721f443a8efa811304c4576808896af077c5d64a438092290a577c87115de2d5a5dcd14126ae4d4499e92a102925f2c3b38f6a976b057c2a84bb3ad4a16225d8c1bb04e52ebe441874c975b2c3c0764383803e) (q (ReplayFast.packedGroup 6 0x2a72391d51f00c1043e08795b2892f1c8c24b46bd84de2e8232fc65f0d790dde3728376880f101c7354b8385422e0a2dfc4010b7d33760708cdc9543005467046558b4a19523fec61f0ff929562348a5488df1cd4237431d863a2a82585c04916152ba61328ae8909302dc4244c35910230d2410c217104130ae69d8c2b1a851c16382870711d94fe68298503074a29ba98cc6c10cd52d865b08653291d129625280729c0f4c6417d449189224e0a60bc45f27f21172288d8dd182e1444703463397a218ca98fc569263d452e8a58c6ca7cf5f047fd4f379bb234642268e829bc308241254d17802e5f8a1d8c193030600c20b0c3b302c20ec267dce791bc2323c67d8dd91ba2644468b41b7836e3cda2a8c249040e08342a84f97825204947cb517b82aa167a1d7c15930ca45ec1d7535b9b7636242008c849d574d6c2d38eaaa7a70594aa94bd184fe2f429e6c88731a14c060648dd488274c0453c437786ee64c20f9c41303e51d863b092229d17218c74545f58bea25ca9e3c4a50a114efe0f580609ee712cc25a82fe97673dcc803431386262eca9ddcfed075d4ec6ab38426a75f5fac5e84c3d987a3b529d6c48f0e4614029d3d75f24994e969cb92228a83009c0b3854109b91a869c496490d41100e201924ea72f4954419924ea6eb1404281806914b106de9ba81b6a7234ce48c191f1268e510c897530d9fbe048c834525b87764c325b0d433041a2d82925c1831099376e7ed9153247a376c9284b09a422496c8e48b0924954e3e17a81f0840b0814284538d80320eda9c5d4570c314e0e5378506a6ff08448e74cc18ebe5aa415344f994de13e428141f183e2018204bc097012b02540304ca799822f641c28ca6a6fb35bc6e083851815206e305844310360eca2b6c56d2d4d450e09481251f192cae11e91428b070de42c1837a88cf119c5954f5badaa3d6a9bac22d045e40c2175c50716960baa9b6d3b716f94dae98096d4a6d3048460053679ca232dc68a8e7b144e39c28f9c40d1cd32c3417d4e4f9a2231c4a488d1c99ef0f641bc4bb385a600c2429cdc31b7617cc67b462f9766214c8f9425b84fe096a21cce4f196a524473443e387c634742258e8887c739e4317843913522694215892f12720f8c57384371a212c965928ccca0730b1c1c04f03986239dc1c28e229a8310346a04ab3956618ba72ecf031b1510e63179039134a524449c8e5d1a2210e47274d01881a34023edc87d0fb54d9622b98c4a6bb0eec2d34555a46648ec2aa9234826b04d4260430988560c229add50d2ef659229acd2350aae48ca54cd88f153261ea0bed76f02fa1862621c29f06e60b4c1898c42a69f036c0718030a5d34ba4bc7533d87d25b7a99dc197198e05540ab8ba296c3523ca19865b16c14c7e2ca854ca6335afc260530d83da64e2974c4072d7d4b76afe852a882b0b8c20a82dea5b709bc134824497930bec20a8b0c9533060c0c98bc8941b0dec506837910da21ac1ec815915314b361ec837ca5775e4c18b84dc8d435e3c16d86a100d2142295ac70b137529be0858a6ea55f01a428351f3af460f4a354c8650d51430e11490c28f8b47cc5f04497892e1f12197c6192ede07b4197523f847e08e41394b35802e2cd2902c6792d520aa28ffd5f3270645ee3bb9616a2eb06e41fe50af845242ba033c86b00cd40168029174a2e71dc4a4745f599de17d46d35005a2e645ea7b9d0050aaa402a657d793195e10fc21e87751ee547de669933b1d1d351e13f96f89a87351c2f48d42a3e7302c2258bfe9b2736bc2258d92a3bb39ec68a844b1cbd476e4a184549d1721a443686289cd710240304d1f9a3e3a2c2258e6aa3ab08f45c551d3a6524c6c88b51cf8a6a177a8dfcda12af2366a8ded02d2377610484e51b1803e30ca35ac0590d221ad28d5c52128ed2a2e1408a8a969b2d34ae08ed4a32f048490850b590fa42d443e87d8976f05245db4a0394062112233c467024a04a47c55195910628ac3a84b2ba0c2488c0918fd2952702e4595473780321cda34fc7d50ce22a4a2cdc59b0d3d45fe5088750a097412c95d8833256945f62d3860ea2f333bc0648c00a2d748ac914882f2449459e813812321c53c8605f8f20a2c30d8447d5137a26e5c228afc2432a7945365ea8c1b182e12046084b5f8d222d7a8a5ccf7080233aa8a4cd5b1aae31d46728d5d2c32353219fd07d23a20cfc96451478af218628a2d90b1bfd450e0c1823700d600c25efc27917bd2f46140827b17a11ad6a4386b48f371e3c3cd866a8c6318c49c78d67950a569407b8d66a26f64f44e4512985761a1a88fc1811099445602594fea20b30046d08da517de36741408e5695fb155457e50c590625d2a85dd8bd055142363478adca1033fb41d94bf180122fc283fc7131ca51f2e580866a8d3f21c434f87caa0f7002491c921f06a6418a83bcfe31f6a0d447c4507195da1f82722ce452951417e5a8952e8e87002437a8742a0bb1c2c5a3505b8dea486a82bc105326105860b08442876b3fb41da5055b0e2368a829ca290a0141462bb8618a09b412411490c4976b18545da85889857075c2f78c2aa08b09dc4235043ad9a47da4adc50d2df114162829097045a40b2282c22f0452445209fc26d12b504d628294a8813708442ef40618136018409f81351d61026e030813f0082) (ReplayFast.packedGroup 6 0x2a642048bab03924f0620b8d1497574d9c204884b05362a640a18009051a105ca2b813b09464f044fe82b11ba910269b3829b1532050c31c9465243e4ff420b840d27fe56542048bab142a374aa32c00927fa517e20b8dd4a7fb050c31c936705362a64683988f05620d6c146959508c64ff43158861011e1bf453254558452426a186d7592365017e1b0805f06194f0655393c088df11bc7d454518d220b3a237d0d108de44629b3d88f30f6105c9b3412b8b2e04aaa26c63914a12e6e7bd8b9aa6cf598c9f39595081a4d9aa21c7ef15be5a4a734ca3f1cd148fe172945ca2fb583c8be4d9f9b3e48faa17c0e106814cbe137932f322d3deec988f7b163150668ad98a4a7eb22144224777a77661943bb8661064a110a8e7c02d0d0e280a5b7c02d0b4e2dbc8e753e7acde106478b8d74a7af191c7b953c1a78248d29e7c2e506aa0de2990d23526421cd499153c1a00e4bfc84b932110b24c8a9d7c7831afd1a86bbd86a0a5c30294268525d8a8e04aa6f3cfdf24ba379c8aa4b5780922d5a967c3371aa1463e5968dd8a3174d0c807932d2f82460a840d7f1146219848404d93aea24f3a678cd9319e101c614e8071006145b696992ed27ce45b2882c64f29a9405e5ef867523164f8480b501fa032463499a97c126a537c68b492e11ff25f0496745fb8bf637c2560c64f15812e065c0913a9f7b3a2c2cf4e6190c621a4bd695869c1b38349948675264d38363378e0c9ac7487c6b192c89c1b19c4995446fa19211bc88b4d63a58e3fdc8d3846f23a12d4e73d8b531ce9319e354866a951f175c55344099f022a3c30a43b5963e092410383b508120eda5fcc67927912fde7f0926327ea455a5efd01b231e4fd49ab4b29978e45643379156831f1b6c0c748bd8cea22f255fc2731fda02f20b0d08132620582519c72d1f79288e91d91c1240e2a7491c4843a75e5fac642477b84ee2f7a32ed22524c2497c9058a9d238918be929922323860cf4706453f9b2a358c1c28bfe86b30d6401685790a7e220c4218a33317d14fe29f86cd0e9e14fc36683590a4215a42bc85af0b6216cc317861b285e3d5491a453f86b215a42bc85af0b6216cc317865d005a22443a787510d8a288c213802d11221d443a786c514220ea40ac93c1270e55ec13293d70a7d19762d985b106b216bc2d184bb02d20ffc63343598cba1d541ac474b94661d2a3aac72113b90d66448938706b219743a786cd11224f042d7853f954e18545f7931086b300b432e874f0d8a18bc2d885b30d9a22443a98b7110e2284421385af0e5614fc63785890ef60ea41ac81a101d62f5c55f43598e9e1b342138b71005a1b14448875310e228443bd83a90e2e25241ac911531590d663a786cd11224f043a98b7110e21d5437e8c3306b2005ca7f47558e9e1b1435f94188cbb224432e84b9317e211232ec8910cba62dc44884b929c2197473085b10b66168c29085270a1618bc3aa840d17ee2ca45478aa70c2a48d25fbc62f0cba12e444894e10c361c5c1918b9b942a37523aac7550b122fdc5948b9b0c2a1bf4bc94bf791224e1c44894e10c361c5c1918703317e55ec50a826517ee343a581c04b05851976abe84b9097616c4293862f005a2244c5f861b29c21c8438c8b031eaa2fe4bba95c31a020acc158865d0fc63056553923497f3186c7aa8721317e2fe40e48d1497f355ec1ad8265203e343a581cd750c5f22443174aff97a25f0a317caff0d9a18bc2d185b10b5e1aac1ff93c122092bfe317874e8ed71dac5e88d30957f381467e8aff160637c483f8dfe8c5f16cc3174abb982a426a317c41709722fe434385b10a4e18bc0168abb0ad20eec511861a95771a1c1e988910e5600b421a8a452afa186ca7083a301d653ac19b8aba8c630a043184abb98ea33946ab8d5b15762afc6ae8d4f0e261e025fcc62f321a105c25c98bf077218bc30d87170e3a2fe450a8d5097ef130c6ad8bf71aa6355c43e95f6a87747ac051909a9c1f11a44de462f882e18bc25c86ab0b5e16c42d183ff13ba1c6c8824d9d91224f02512d2df268e4d149478a9d23e118be3a785210b5e16c42d985a3144a0d5c37e835d17b6383c1e98357317e52b4abe861b080a5c8c38e862f017a35aa512c74f0a160f1451285890eab14b463f8d9d0eaa3692512c3b9057600b4512861a9f83515c2dd4e1981d609045c54c1b983600247e08e18a86f5cfc9ba5431a86232528eac0eb00924752a18ce031bca52446ff542f9122118cabe82651a2e2a9c6e8cb270bb1323e73c8c8f1bba52446e854259faa048c83141e983d20182a11cc951bfe38146f28e030cc637ea2a8c5510b115066016865daaf655f4132865ca82700540108490a81311a497c5367a6ce39e2a03c5f318b942b680990ad024249529bac04903394c36256849d0a0540c62d985b90f4d3e5ea3c8aa68d53218c3544ef9900e201474c4e97984a5a9c8e74aa78bce2a9c69843178af613020edc43d062e076a2f2c5e518ad0f8e73c8e4f08720f8c225887d1d1139ae09090309c533e5c9864d43833a5a1c8bd4d3b9cea39c42f78e7a86670dcc199448f891e3bea006c8b3001a0202670c44b1d2d30f6996900f2306189c9a14b5d801238a2545cb5d15450cd60048a8a831f0cd40c745e78bce30f221dd64926e902f605e843a974300b477c4a9d867a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc6251877482734f9cace8c751ab6353c6a68d5d19ca35246ac8d5310f61ecc40381fb0352411205ec50b0a5202f4374944910c2221c1ae835b311e0c04c2f8b8c817b1ba40998139080a5904aca846310c612b405e83b906aa182c2518330892b18644b98cf125890cc61aa80d9027204cc06f8529005a4f9c3bb85bb0c3206ec2cf815f14320cc41638495306225cc32e47778aa61ddc511921e8dc33834995930b22324a0c8f5846b0dc210ac4cb47778a162e346b28361092b4f9cace8da118fe36946d183811b0102f606c802d07a61a1c1ab8fed092a286405e8f1b00d6375c64e8c668dd3598c04843e380fe5214bab416190c65042048c09102c22b4a048c16102860f8c20b816101220a3420693ff0276623c68386e910be2e6a374c1610a5210341f1850b27ce2f5c17d82c728610fc6374832487c70584c47841701224f9c1ae936306b6013c15983e303362cd4b439939050a092c42e8f2116de0fc4aca860e87e30a14c47863904950f8e63193e7153251acbca85292b2a0d6c0ad93e718c62a6468b84ad1e42623c146846327fe21845b7844114ca2a9c8ee8b5f243d083e43883f114ed065e142824b030206446cf4161832e083c6328a3f05da024452d8417005a01249f3959d022a05845cb8a8b050a035c1219855170632a41d8862b1462056c72d86c729aa50d46ec9457176640146fc84a921524f220b0c197041e024420b80e128ae56544048160841f065c176809114b6105c016804927ce04cc09c933b095e2ba413980e101ae06e4b2f9081179e37520cbc777082e00b4048804927ce065c5cb8a43050a035c121884b18ca61540a08a8b17060ec47bd820f152e3754004921f1c26499c19e91c8841f10341f191051c0d065e3bb841701224f9c06c80e1032e066c10789fd06aa515c404959502b628fcaeb86471ba22a9c55092c493fb0bec35383e28eef105c016809100924f9c08a813302724cec574827315da038406b81b9033a32a42a98b512cbe0bec8408777152e27f46b143f389fe1bf2107c57d09810586ace95d70966083a048c09115a602440b0841707e6515cace8809096637540048f6924610fceaca841701220bc41ab80df01c2515c016959d0966058414684631012502c43086fd011e2994107429d805a2214501420f96a63da498841618972024610781430122038406e8285082e083c0b08a3f30aa3bd42068e0705f60a740a0808f18ca28fc73486bd08c6193c32d886107e62da2527cbdf22c50f8e51f828d282e47ca048d595082e083c0b083e301220a342068463282e502c17d8a3f10c25b7c35e844281230f8c1508417041e058404882fb147e31941f48b45051a515c2319417281618ac43096df011e0d5c6eb86fd149e29945538bf718852e964e4891f07210f8e2068161082e083c5d2966305f60b1c6328a3f07fe4f9cace8115051a515ca0b862b16a6350428f8f6907c637c25d2c161041e2e94621d4171c0d2e960168ba497ef567408a8f69093a462a5d2cc65147e02441469417281647cc5d2808e97bf469ca1f8ff683870a14a93824480df01bc0e14bb58e662e1a5c0cb8124a111be23791589703454c7ed97c124792afe7f0924100b62fda1f9c56b29a90e1e09f8b19027e2bda189cdfb1bfa17a4702420f89460a34a2b820f081a598420b816105f612b4163850b27ce045464780090ee9083e0b0835d081a0a34b30841702c20bec163829d07fe04cc06f835708c6218c43084ad0d0e0c4c10793bb07e62afa107c28d08c62184a2b80e101865654195959d022a2d4c1c3881d088245b480f820f143201546f38bdf202e20c4c0f438796a6142c9f383e317010c4e14e8c4306260e1c5104b81a7ce142c73c8e4f087207ec29193e72b3a39e45a98e4f08722eeca498e7d1c4e32fc7438e891cb2188c38480ff04ee4d923bad2371faa4544be0922c892b0a747f68357157e01b450c446f9fc65f049214161882e0582204c63930610cc60dd84951c610586204804b05ca0cc4146840d08c621844328f4308de569c9c986510ca63d440b085530eea27f66ea8009144511be146846310c25654a2b804b05360cac070835508de28fc6328141088618ac8ee89fc95435654146846310c228fc22191dc93fb567408a8d6313fa3da491149fda2b604542ba849d13fa2a9c697446f851a5654a2b8aa1095a04cc070846f23b92a862568775822a358a237d79301b2038430a858902be28645508bb51a7e1dd421f43318812012c172829b27ce0a34b30840d28ae118c43088651e8611bc51f8c650282023c5c095a727261944329816106612e0651f828d08c62184aca945701c20d54a5186191a76110c8ee92c488df0a3423188651e862184aca945700960a6ca51846f272619443298f5102c22e0467d8ef5040e08342a78b2d231e002469d865c99f70a3423188732b2a33ecc188f37243d33ee9f3800919f52e069f3976f0c322e8c06b81bb0b7511bea51959528ae03841aa86191a7648d408a94572b2a038430c8d3b258a4f9c5c08ccd1a3e182c1c9846f31a634647408e792c323a0a68fcd191cc6112c7414b81ab3a3b4c5968b81195e1cd468f43318662059a3e3c5990f8d2dfe4198b7f24cd2eae92f883124c11026a78840896bf002497692f123524bbc96c92e70e6a2d7a204d3670536) (ReplayFast.packedGroup 6 0x518c908880107224694174929f0e7a4a4424d992100b64a22031c2db169e1a947fa806320ea4da490847c5824627bcbd099208d4b2c141e893bf05b72c1477082da88e312c47fa42db85b648421c5c12317690b6e582965100c641d415782db305a3fd409082e900124a845828c190e72002448485c307ee59bc8a642db80c641d4950929f055e1cd40048b4f183204847fa8125824a12ec9484063969e012c9508b0516d20abc15d83552422473493a83d102d2018c8d28a0d06c23b84a2b94791ede64bc305937d0a7e339c42188351bd1018e9508b6906aa2c141e882af223e018c7fa838b06be54f400f82df05b61a941fc826708b9018e03194a687170f4488f92752422473419587c502524a44238928b13ee241c48c838b0e6a4a7c257928496d303ac5829478969f2c14b2847c5a8f264bc5a787c4960b2c145628ff525422da452d929f0cde4a14bfb95a72422469439a869100b223ecb1a8361138e473445983552dd641d25b4cb05158a3fd49508b6900962dbc94f866f250a5fdcad39211234a0d5439a916123992dbe17894fe96d34a1487c927520ea08a495094a30aea4a6c126884b16bf20d469b4b458b965dea582d285160a12cc94f4b05a4222b147fa83c521f200dc950866f250a12b49488a5d160312749444ae99d7e01ba562c2ef03e1034e05193951176273ca3780d3089625fa55fc2ef0dd12a86004984695335674c864a97ad2e10ac485894308a529de7df80271641297e173835c811b2f6c046474994de1d2251dc02d1475293e0168a98943b28746fa4a438e422eba4fec37306ad26e69e393b693333824c4d498f8b4656b2175c2eb282926364318a5e90a7210441f879716021b423e5c841107e1da43e547fd879654041788ee08c6f19dc85d46219b9238041c28c1285f30be4030450d82aa2e8a277c03d2d6e5f32208c03d00723e2219bc6792d520aaa196c7f3306d0a96b4c958312fd096e0a580370d1e225c4bc870511da5d8452984c501f613ba12cc86529ad08cea0096692bf107562368ac4830b56741ac4183848641c209ec87904fe18dc4d4898f2ce227d4acf87b130e6395c555980d2ee601e43389709029632b2084c75f02920422060c7b1100a14bcb2c898d131e26644dc82592a1500ce0168033051a4f9c0308463111a04f40c18101020604140478b830302056c0604183851a04ec06b8237176104f61468463111a4f9c030802d00660614047813b0486060c09e4185851a118c446945727ce56f2060cc91084d010e6ba8043006605a414683ff27ce567408a840508360f24b2083c501820184aca846328ae21cc4318865030a35a46c48db9190a33cc6dd8dbd08b61c2c0d487b304ee289cc8c85bf178236b416385a30afa10446d888270c4226e20c2d3e707fe05a4ace81851b7e214c6448d8d1b865eecc968db30a1a3ce46d541858c3a0f141e483ff27ce56740c28c77190e31ec6368c8b08b61c2c3d9827b1ca61ff44d28c832cfa4d7463e4185a7ce56bc0b48115030a33ac6c785f3171e07540e882331b0e068c0d3844d0b46167c1528d85093a40120c2c02d02d206a412d81d10a1617d411c8185011d08e69f380610281030601683c50836010c01981950302030465480d7046e2c140dd813da7ce63dc2dd40c1ac82106c202828d28fe4de41ae8b1931ee04f4291833713f9010e02183c5065a090c1ae832d0066010c0c08d9f032a4f9c20d83c5048600b404796750b7616640dd823907765654b2080c093fb567439f93e72e8e0cc2060d17d13fa0304610976c93fb02fc967432da8ae0cb239fc73f10fe635239fcdb910f636ea0e9c1a903a309fc0e881d28adf31b463e844718e910468b192cb0cf2293a196d595228d010e9f3828d00864f9c019856f051a10442bc9939033a2bb40828c911f81092e9f38061028506462b496868307065401693e700c20a340c180439d62109a019c049009e0d740198049009e3ae2019c03300864f9cb31841727860242019c043032253d40c980332cc61e9c04840338092010c027959d06ba53d4146813b01e2623c683862b0286142c9ff803302d20ffc24a94f5051a4f9cace811528ae092c9c38bd713fa17844398c751ab235746a48d532b1a09fc555873f0e1630e462041838306064c14693e7011e04ec57480d70659288e9e1857f214915be2b7968694071b6c187405f8d2a017a4fec35d17ae355a32fc74d0e2e197cc5f8c3490bf5674600485da59a0b8a17ac2f503d10c9e01c8ce283630a7c0d88327064a0f6458f4777ad7e4abc171446f90fa096a05ec5091d56084a037c0bd00de0d0206ed5370b7501be20280bd01ae04cc06e802d02720a1428586e927ce567408a938728ae53d443988610eee082cb228af70742617c0dd806f0662002482a846f157d1dde05e86e927ce4e1c43994f528ae590409c850b2b3a5a441a394591dce48e424ad0551aa10d1e72d83319a9a356c63a825b1aad04e6a1780bdab2a1ba405e84050662590414683b90a52118c4308347311e341c09d985f0c563dec50a8138868f51649f395152852012c1a3865301da2eb4c4180b701660e0c3db86150b46153c5968494866314a405e86e907a61014b20828d07264f9c231886122922f5c9f383932292002429181150eee0134198477781da02d472d98830271)) (q (ReplayFast.packedGroup 6 0x542484aad805a378244fc6791981223e2008bc0903b227c95d4715a8ae207231fc29f1d691496292871b111e1404283863f02161dc47df85630b2e5bba351c7150d465532012c27f00492a7e3639318949b04145d04a0d8aea56fa4f9cfe1024649424b7c039007e3eaa353d5e90d4e58524acd6b30b961984791854f305e057a3f3c7390fcd197688d84b30cb92476a06896e8cbb197425a8fb28e8b0294a7c89590db20d4427785ed2a4519768758745025219723a2d13f22821d1439a866f174a5c223a2c49d224919762569134864f016c01c832705524f2431382cf04fa23bc43d96f3328114fe3398733277227ca299c05b2d825a3a0d9d5432ed6142443481b280db570c034806d00c9101e0918c5e87df005c05b937e86b31db43e3418b81d6012407480b70af200b42b48aa3157208f4ac7818b032a101c2bf857d0b4616bc2d8835931860fba1acc3590a650fbe551823d046e47541388b1d00926124074815502d219741f7840d153e4e1c432853e8cbb535c4328f6316fa37545238744880f0124c55865d080e03aa354c3f51ab9101e25184b90b5e02c42bf857d0ad2101ca6b853310ca4b72203c195047a02c40aa802d06b2101c34384ff0a55197602480e88a7f212c1ff8a4d31220fd46de8ab51b8513fe757850889e347b4992932b085620d469342bb85325bd20aac155057603aa1fad16b16fe2eaa15dc2bb078a51e215dc98b02aa0aec0ef91d4875f0bbca3c42bb857608f40aa945d07ea046ca2b846310c613c42d182bb047a0554a2e804902c208dc1d78273070603a2278c049166a344cb7285bb022612346a143f5933e160a1d7c15504e2475215dc0eb02ab012415d82af1e2e0ebc0c88154875f283415d415580920aec157816108fe3c5c511815482c33c5c20694791a2e5e540b0415586aa0aec78b82af075e05520b0c40d1e5e1f0a0aac355109605542a982bb1e2e515c15982af155a00b40248169198e08dc11e80db28f20fd4ac78b2b270e492c1ff8a5b0d5221cc430886502c213c433586ed164e29bc9c182730a16068c523865d194e03f46818c3682ab0aec23f8f1728ae0abc1aa804903364dd4b4396e5046e08f4a3c938702aa0b9443188650b062c8c06e84fe89e300b429a85df08e6176a1fac23d04860124925958f19ed0aee1aa8b0107fa0f1415d83bf09e22c1422e865904ce0fd2278c3fd077e0f145809439155a0d54061947928ae3b94c97860b182e117422f826510c213c429f891d22964d6c2f98b8f16ee36fc60496071ad92e3e63b8c872c0e2f4a5bbc40117863584b038d8a923b322c6c784011b8514fe909921d24363bdc4188d9689e3030c9be84f1123a11ccaaa972089e313c48a5844b0a7d13c68a5853f09e230125a7d273105e49ba1fecb0107fa2d3c5b4d4791d4a109a5abce5d17f90ff6580802d16ae331c1aa804901b64e1c0dc886310c20ff4b0b8e1096af0d545808b030c9e24c4a2b94632a0250e4556802d00922d3c1218237047a492c9c394f516a232ccb43886116ea54345be852b1b4e2d5c70992e496af515c29593971b36644498898a31d952d3e5808cc6960b51e422f8c172f2a218cae64b0183da59ba556cee103da0f14abe8cc6941b0abc12185792e464d7a500c579033125a64df89c7120a22cc18780030101247682592a9254a20bc9534919adae0ca248bc00916ee41a41a8925e81bf45d41fe80df1a0d065e1a0988f1a0e065a483c105047120e602698aa90032ab46d047df8a020ddc28147d7a63a4cac2ac91188fa312b42c447418dd20bfa359d45522311a96958907925464acc87d93e32555187e0f194808b9357c467440879426021c37a887b0e161124403861f0fa2172230fc80710f659f44ec8a010e821f5441c43f788ae0fda250c831152d11c65fd8d7b1afa581c6af4407961e02d41f591fe87ef203c30f87de875f0ebcbca43db878a066a1b4c22919f90aae33c803905550d9ebab97092ec25a3c73396ec85cf101ca4d4063801204a49e44001a422018c94f87d7000245749088063253e19cc00482e725120d9c948970f139223e41534367a50a00048ae8063253e484400482e725120b3c23842e7a50a0b9c908849b252204a42508ff485cf4a1417384b51fe90b9e000915d2422018c94f8009094e2c0216dc1e716ad0b3e3399136844319cc02d8326824b22fc9f4406389664a12000c06300022c1493a92110012117422f9479325e099443084411ba500060318b0524d2000483a835524224734092929f222a0ba48d283610b8659bc60b83f712d10496582926900c6484495087351dc211742e1845f2cde099c43183f92571000600082db1fea0494908400180c60b6c7fa82f3253e0cac93a8b0524d23d1c7a28001120e0b9c4009211234a245c48e891f0d224e6445f89c913aa0b34167836706d20f6c1ee92a10cde1cd472a80d10d661b5c11086a4920f0b6c7fa8b05108759bc030480180c60bcc94f921107221f5e39a92a080034844000800b00c60b6c7fa82f3253e0cac9508735019e643c1c846a5844e1f5c4f042db86560b6c95092852422048401a927500c6518c352929f05d2469440088af11765dc4790928a90030164b7546a582421cd41c8891d117e0344114864721f10b6e01a832b24ea47348cb96d9117222b448c928500c6) (q (ReplayFast.packedGroup 6 0x212c4198c6b157e370215cc4ad078a001488c428f90662fd2113c3550d9d03461e2800509664462048c84b1b4d001627d82e7051e0f1c1e2865d093e20c41dc8005205a40a42e790250122126c25886fd294640bc7c184e1095e154c02d8a072069024600283c5051e40b41e3865d093e0ee481485cf0d4e4092002c005095a0b9c00280530d0a2ecc27d828f078e0f1432e849f1062024433a82270aa61e244f589ed13ce22fc4a389cf0572190c39c852503920342292c123096a25fa15cc831036e1152113c2e7000a014c3428bb3078a011c24e84b312fe089c0919768844f25fc1e3884b051e0f14126865d093e20c40a18bf50a49001627d83c7078a197424f8831012219d41dc90ef0572445c59691110e66190c4e589d313aa274449088bf13ae1e145aa910d09563ea401a81232da6150462f8005044e223cc034b558e66190c4e689c12e252cb61e282b9222e2b147d490dd10b2128c88642b9878a4e3c7d484a9078e197424f8831012212e4886805b2222437409180350e72190c15c89d292ff0f141e3865d093e0ee47d285cf1f421a9e03882e68a83048c01a88b5118201f400593e88a4b448489c885921c901c637594a300a60ee41e2829b017e1bf4bbd82131e421a9c39394132c2a0844172807130ea150227dc3c7078a19741dc875f0eba43d45d390ee85cf0f1c1e2865d077213ec173875f21dd0b9e1e284fb221e0f1414784fb078e197424f8831012219d41dc846b0db21bfc4e589d3117e40b487790dd014a0a6429293e51f521a2425582e7221a2b8c86444fb878e0f1432e849f1062024427d875f12fe1b6432e86752946154c3c496a313cd25fe1e383c50cba024424f84fb0ebe20c487086752946154c3c489e7139e190c39a8739225612bc89345cf96aa2a7227dc685051e0f1c1e2865d093e20c40488675077240a487886d9014a1bfc4e989d1117e275c86c84fb0eba43d429297b51f49149601a8b9089f71a1433a87890aa6011c2568fa527d243ca147c3c7078a197424f883101220ee414784fb12fe1a14bf793610a7a154c29285cf21e243d436c875d178125fe27d83c7078a197424f883101220ee459690d112fe43ba596c04b07720f1c1aa853d17d23814328948d302925fe41886750db625fc4e586e3920a248437146fb85e250b2371c75f1e9913ee1e383c5093e024427d45cf90621d7c54e8bc10db2434a29ec98b157e50aa292cba10e6a1ce42928a9d21e612bc87b4525a1aa12bc86b44fb909619744188e05055e369a147c04b078e0f1432e849f106202dc37d94a3165a0a3c4258bab3062444439c8ed92b3a390a147c6fb165a173c2e58239016e012c1e383c50cba127c418828f055e0bbc37480e8851f02dc2e58f252d661984b7794270dc61944a51942901c214f427d90dd29ea183c292937c8473509c05b804b2a32039c30882af020e0a3c11c45cf87722ed405b85cf087e2cb45ad86fb29460f1c1e2865d093e20c40488bc30db62a742159553179244b439c8e9f295a3a6a5e4c65d0cea4444ada87392d4224925e1d4a321a12cb61e383c50cba2d6c1dc8bb50df6528c24f8b2d153a4342596c3c5078e127c37d83b9176a2d6c59694a30cba19d486886db0856128c4ac910d2226508434784b923a52cb6a51865d1062212c5d58b2d195e43442158e9e975720c475e4b5b8df6528c1e283b921dd1bee2a9849f01220f1c1e2865d07722ed45ad8ba117562a7437d90d70e7212e486a4bab878a0ee45ad90f7096643ba5adc3b9176a154c24f83c7078a19745ad8ba1974243625adc3b9176a154c1e383c50cba127c41880910e6a1bec86686db17821d7487a856521dd1bee2a988310cea1d7c3c489e7139e190a24fc091078e0f1432e83b921da1d7c5d5849f22021bec88490fd0d0a53dc2a98b5b21b61cd45e0882f0aea441a5e0c6751c361e22007c00f0dd251625dac3550dd638d4c0a4b5b8da61b6ca0790cf0b4e0d54c0a46fb878a12cc87e449f878a2eac1e3865d012219d436c8b5b055e0d5486d90cf176a43f425791030e721bec4e5894d2d96138c24f90fe976b43f425690db22121cd45d8c74f1b452d6e36c846b078e0f1432e83b921da1d7c14c867517620b9417890db218e442439a8b5a9763516487e4bab958a2eaa571c46915c52eae1e290fd078e0f1432e8fa700a61a14048902b006a436c0908bb122022ecc883884b105e40ac7d390db024231745d58142976715d423d4bb18cea36a439c8735220612bc8844bab895e126c88490ff10b2436a048c3c50012436c195809128b20f1400490dc81230f1c1e283531756002420f82ef204e02444c54bab80120f1486d833d21952e8e7fb833d1f890e1e96d838692df25bc85f80371f752e8654e90ca8ad70fa47264093812615aca6a801700323c625cdc49d2c29063e33b818e972f37e4ace9144817702ec53784da801b00fc5b5968d001a23da5c7c0e717b603aa5bfc1490ebe5e925bbc5c32d4d04de0138136960f05243af8b0694030ee4a0e450d8092090c9f38a0102ae1434b914a1d84821f1c0324907920e53b230fc02d0c3d0aee23682ba8e8b19dc3a24491853e2872011c02309211dee1ba8d44866709ec3bd406980d20cca595c46b28112c765e482fe85430a849fc4b059a820bfa27cc04109f12ad60248b2a8923) (ReplayFast.packedGroup 6 0x1cd42518e0f2579039623580af297d001e33a8005000600dc0008149000e04240bc882f118e2484c36842901ca08e411388eb210d08e647591d881cb41f411391d0800f00141e385530ab61564a5192c520fa4744961853d131609541aa86510ca6001a053c4a9258d001e82b8a1c80072b14001900911d62b140018fff078e408400283c5109640642ad822d1066402434280070a7a08e2003cac51ffe0f1c8108001000a0ee47e78007085619c45d9901d06562a6a001c001158a00141dc83c7078a000c800875f0cea029ca51855301ca3fec4178a0f13c62484c3684290936089c7e18fd30db6281c39c87351ff212bc7fe449b9f163eb401d810881cb23ac053cac51fee000e0008ac5000a0f1c1e280a7000619d441880e509363e341148353054a2a5c2ad8fc5200e2d145179002893720c4bf7884b1f5a08e61268d3681cb00140018001014e2b14072821b045a095411c94a32fde154c54e8fca8473401c12a8fc517462a745838553200625642e5823881cb000c4188001158a0014072849b1f8a2e8c3e8c42b1765126e1e3853d06aa02d44c586512c820c92072cba7014d000e05380050002052456283c7078a03945b1900b0d0a528cbf7853d0aa63f9480d8fd1001208b441a8453127e251448288cf1406000c0bc425580960d54b1e40e59f3a08a407297ef20150396425901b049a2d7a053c0050002052456283b9078e0f1412a8a610fa240540538f9d007608a424d81791fa2231c4bc973b0b7a402cbbd88eb201a2a9480d40a7958a0f1c7858f0d000a00040a483ff16c60e6449589832d12029c7e8853d0d0a402a053c149073224949ca8929119e0cf436d93a9140605dc0bc8f4f014e09dc0724b6380022b141e384290856089c7e847d1878a0f1c5628a610002001433a8831054a1f42530c553294656623e8c8310cea0f1c56283b904aa00040028a9d0f12278c490897930da10a43e88f8d1f2a3e1c47584ad2e7601c47c847d180022b141e382271f8a3f24a5184b311d612b4b9d85af1f9a212c7e5874f1f8e16f43998eca844f0f1c11346b18c8a1ac2152c03b04520422113c2270a79000656283b90fa200042598fe880031f4425983b9240e2f7c5b183b924ee0f1c0008a6124d61f4433f82f1000a0a9437d91cb0db600245fa991b0e723ca25fac9cb27322f4c8d187fb29610a960048831006e19d4839822927c604841528a2f24fa22f48e59279168a49fa5efc3b9078e00049358a612b3a1f4417088310972481c93d812918b92f4e02d86952f312d8e25487d0969f06142954a618fa20ee42599282913720cc69b47d187721f445b187d111d60ee494083b9158a3fa41dc83c70002298441886750fa2226c5628005078a2d3c3e6806f17a6481c39a8bdf24fa158c5fa90730242316421a834297eb158c39a898b12b24eac37c89cd1382128cb84927697bf2f4c41885590eba4f8c5e090730db6262c8e54bd3867a0d4c8e5898b20e52d3e1dc83c7000229844188675240e002439a8641138a270c4eb89cf0f0a1924c8d4a618fa20ee4475926a8fa3226c1dc83c7000200141e2884b0fa22d3c937855b14c11f4644d83c710960ee400083c517a64a6441887d1294649fa5e9c3b9078e00044258005078a156c4198a619d7a1f4628587d10a5a16c42d785b30b463b6c76a8cd92b3e3b1a44dc3c707720014562889b00022f4c530927124da2d3c5f44a61878e0ee40028ac51136212c0008bd317be2e9c33a8bf5252e3fc4530929297eb0f1c1dc8005158a226c425800117a62f7c5d3849d0cea2fd47f7928f250e00dc52e920a97eb0ee41e38001000a2b1444d8bd3106219d45f48feb14c24a325f4c3c710961ccc3a78ed897bf000493f928124d649ec2ad88330e663b640c28ebc97a74a749398ff3253219c401b978d252a2e9c941489b8772226c5b1c8eb2505226e1dc83c700022b1400288eb250249ac44d84c08907158c75680270905247e0918b62871f487c39981291caa2e1c4ea91a7123e0e3c9744bcf8e6a1ccc927489b8ce249ec7f49207241a00dc094889b170e0d7c97491a2979308a43388fad214e00dc24e909f14ba41a25e1c3d717412d5624e8b5497675cbcc3642b9958a0f1c195800928b20b947e994190572488a517c3530db20294a229583145d2eae1728e4497430b949c44b9d94ba48aa5c8c73524c1001e7f98fff1f9e1d7c08487892742001a5adc33d085602bc50149fb905e27ea5aad2d310b24892596cb2d045a08a48584b2da11608ac97749a190621d7c3c489e31342279a503cffb1fce3f4c417875f13f700245e049a19242273cc3684470c8525fe52e921e91a34af442c921e918348bc7ea906308d6029436c89a1111f23444608173002601dc06646f1a5da4d5441893528d9f20bc08446a78d4e08b411590888d4f42bc97645cf8296364a2a0c75f29dd06368de8229031a4b2a122c2870489149677889fb237113ee33a92c8889f5cc422744a1a606477c250908e8963424c11492c0840f081c2ea8f0526ed127e114803b02921d7c215944102f1126e0a4803b04525a5cae5817887c72c1c98542e78de22e7447642b9a4564184203919884bb016c1f140d18b96097453b4005878a001488c8005078a0ae48998ac51f620344874874f227a04a447583c5000a442c1e3865d2276)))) (q (q (ReplayFast.packedGroup 6 0xc0948ac507720f1c0298685096612b4bf0849d269602449a08219266619bc39a97090a7a11b43479043137d027e5ff959d1b29024609490ac810708a4b694007878e001c96583c7000e4bdc24e80830cde12cc97a4083878e001c96b8003078e001c0028037096612b497a8b9d25c9001e0728091258e12a400280010006001c07292bd013e02449638083006e05241dc80a704261bf425c9614814f016c23480c3067e474442d88b72da6029a04fc0050002000c00380e5047202449638083006e052414c92bf08d6029444789612ec6027c95e84e3014f12e4960409f81ca029c048c083000a0004001800701ca13ec11c875f006e0f1c04f92c10e66101c8d382e512fe024495e92c525d225141af855928da4b0c8e88595168a2eaa04fc4a311a1020e07280050002000c00384fb04721d7c01b81490532020c04f81710f12278c4f58921117e6164c3683d7085204d496382f1095212e495e92c108d2016c4f7889523a2029495f96d5146e1bf209ac08301ca13ec000875f000a027c0b8878913ce273c4f289c113d625d445f89e30006001c11c81c70456087409a92c10e66088c37b87d30d6104d644b80050002000c00380e5006e052409a92bf09464af4234805b2ec2216c27086fd23a104d600080e509f608e43af829908d61b6424d88ec813f020c0728005158a0004001800709f608e411592c50436030c01b83b9078e0f145bf8553031a027c09a944d0c72218443287f90c321844a56806f0b4e172c29592bf25ba13849cf826904e204441958b19067d04d696384fb2582048c39991b5080e474426091a7168a4ba42ca8134813f0f141e3800501ca001c06184fb000600dc041800116fe063411c822b258a052414c84a9257a11a402d84b92582048c03e91b51156474444a8b45014a4afa041c0e5000a000c003822b258a086c06180371046027c04184b10c720ae2041c0070006048c002800101ca020c963809f104608ac962821b006e052414c82b9095218b495e846900b601f445588af112a216c4b880a523a2145c7ba92be8107027c41180e5000a0004001800709f608e411592c5043600dc15c862d0c724b040918733010614748d3896d12fe248495e8bc330b10ae630c86150aa6158c2de85cf2585027e11c882b104603940028ac50002000c00384fb04564b1410e821b01860f1c1e281c702e20ae445b896d13c65a0c3e6809f258e088c258806f0c72186430a8563169e16f496184e12e7625ec4a7976108e9088e7a481230e6627bc28e851923a24f4427084e50dfa4afa04fc00502e2039427d80010572278cb41896d0006001c11c81c7104a20ac411822b258a0874111821b1e9600dc0a48299078e1aac178867f09524af4234805b09724b041c689571256004cc2c809f0a490e360918f491e960e3431685af0b4a145c75984e909ce34321c6c6ab0f9a3d2c30c86150ac606142de92c3296226048d3852509d25f2215cc0e5000a000427d8171078e0ae4b4189e513820e3496382f109521fec75d84b9030a16bc96097ab2c1a0b242d4438d800a0004490985907ae225c11c88251056000c07284fb0ebe0a641ff8b3d234e2e8495e84692d1e1a3c47686d5106d0ae60028001124261b4214985907ae25349cc80e50006001c27d8239038e2094415821d04463d2c3af803702920a643d982b9258e0e3495e8ba1234e0164bed835f108e5d8c95f84a32daa4b043e291d0871b225c23497610d1e03ec47686d512590ae60028001124261643d980e509f608e4412882b1e923d2c3af829907fe1aac25487f52e824af436a8ae284734b24072c00701860014001803700020524a5185530966039497988eb095a2cb497182b9123d039625686752946154c00380c3000a000c01b8001078a039447581b70d9e4b7a072c4b3000e000c1e3812301ca2afc3a7941918b103964758005000e000c091868500a603bc19588bd09662d541c740078006001400380e5245208e425992f2847300dc33884ad093a4b8c52e92d481cb4b24003c0e50972039425980e50cfe0bc4003821b00060f1c1c684ae81231784417809081cb001c10d8005000600dc0728239174e23ac24e838f0c5e420c15c9085210e1ccc57e462f878e212ca51855300021d7c0028003006e0ee412a874f28321bc48eb8a250c5e1b6c4fd46f18cea1bc49698a5d24491bc64178ed8871f0f1c42592ed105e1d3ca0c8ed8847312b4072c007043619d4000875f0006001496384af0472039496084af0db600140018037071d08e636d8238895f41f412a91d081cb19d401b92c7257a25fc9604007927e12bc00386db0cea00043af8005000600dc0a48299158a0f1c3788a072e9604242a9855b29464b1c07292c4940f0f1c0028ac50002000c01b80070db612bc49f86f10cea1d7c0a48299105e127496392c1258a1ccc4a2855901cb4b0c2ca8483257e2eac07291a6928b0014001803700020524a77817907ae23245d089c130ce469a378c6750ebe052414c84c1294623ac2a9810902f220bc37888c7128a5ab4969493f896624fa4a2c46908da287c969809325a124fe33f82f1095e001c00183c7071b1fec25492c1243e04a439c92bd071a469ca58959d05c20d0e0c28342895f12e42568675000e1b6c000875f0471126e347847484734b1c0008299243e) (q (ReplayFast.packedGroup 6 0x1c61e38e0d00de0004007875f053200141e29327019a61b4494892700e2133c3eb8091013e02dc09a983f26061b4c34784690c99027e0028003006e00040a48299261611ac452805900b646cc04f930281230f141e387d7001e0014267855300020334c36892912aa000c008809d01a203b411d809126061a3cbb089970da61324b59930a81230ee409a85952616254c0578441012103b6025825501da32bc1578cec81a3154c025821b02e209540768caf055e4f9c63e4071800a003c000806f019a61b449089e3124a246c49488cf264e0f1c706804b000e000c01b8149158a0f1403881792d06027410d87cd01da039c91c811502724c4c1c840cd800e0004214842b0123089c8f540719ec23d7c3af80370292231c4f1817902ee3d3cba187892d06086c11281c730da209c416844d0f9e095449291eb272a0c24187870f06c648e2037c001001e1d7c0038005000600dc0a48299078e01c47068091213608a4993806f093e05e48f588c7112e0334981846900b61a3cbb0972711da138426486fd2615033600280070452000c01b8001029205e446488ad001e15041eb821917424c548d9812300b201fa037c091000a2b140008003000e003c03883c7213608a401b814905320ee41e284cf0fae034410e9303026a1654985806f08d64c545d581232366033402c979a843b426c26787d701a215649938f611ebe08a401b8149053211a402d8533114a2264450858b1252253c466806f30b261b4bb08173262a171c0d7842d09d2072cbde40d1a87602945a2930a80df154c3eb84cf0c72128c9819327045200dc4a980d100de16ec0e2832f02e652b4463852b112e3c72068d3270c72128c981868f00b611a43e6840b0ff21fa41a58a5101a245f498586e10ef602948d988a5138e2cf210cc005000e08a40078003006e00040a48299093e15040bc91eb07ae2334b5a8ba1261646cc23580a500b22282048c007001e20c41e380711c1a000400283c5012242641148353054a2a5c517931b1da647a45a293088123001c0078831078e01c47068001000600141e280910432416455d821d153a10ac36d86e32122154c2ad91bd1766272c84b821b3236172c30887330c7212c210ed05915762c1a10cc831006e0524114835327c60a9454b85530ab647948f38219145e478210cc75f0532172c09a84a10432162c7568549004e198426e42198d1e11a4299968f013a253c5b284dc826b16542414091800e003c41883c700e238340018001158a00141e2809104520d4c1528bb3085204d4a3e977b055e08747b5413580e20244003800f000200141148353000600dc0a48299158a086409a82e51182087639a812110be049c67a8a3b1ab1086603883c71c1a001c007883101220d4c10c8005000208a45d98429054a154c9f1875f000600dc0a4829900b21a44c10835f043a088c11c809d014a0ca491786d30e6a23b415cc9cb323508e602c94bf113a1b6445d922f0242032a111caeb29ea2a3210ec001001e1d7c0028003006e052414c83c5055e107c20e8cfd06460e1c190824d0da618f404e85bb297e11ac5958595260d086600280070452476c4804135945e46b2048c007001e0f1c0388e0d00021d7c002800305320f141ff80910ab646f484b8b45212211ac36c8135136a273c83d991b0e6a418a09ac68f0d22423c827809f8b2a128c5d5409190621d7c01b8149053204245bf87890a0a071c4f189e71e263c4449089cf30b261b42178447012242545a2909108d61b64c8d88ed0e621c1434686912ecd02464bc875f053211b442796890b7a5dec84886d9323623b439887050d2220da038c00f000e0014001803700022b141e294a30aa601c433a8831021208b447584ad17921a9a038c00f000e00141e383c511d6212c596824d1136001c0008005001e528c2a98003006e05244758b2d02f2231c490986d08561a14029849d2fc212b49a991fd268a4cd4338807114ba2de2007c007000a000c01b800102920f1c048800f216e08a404f932b00a61a14a5188eb2fc2154c2d7884b26ae4d440bc8aa7118e16f473f409f878e024400783c5013e0932007c091078e003c256932a801f0f1c048800f013f23ac995400f801e0f1c048804b000e00041dc83c52bea4cac29e94a32fc2480c2a9842b1771003e1e38091000e000456283b9016e2ed4901842b265612cc007881d013d029eace8cdb2f560b2426d409f878e02449a6800324ce04a43a7869718962afc04f4091814e02441e384b311d612b493283f517d24952053c3c7247602460038001158a0ee41e3829b014e0bc433f84b309521fec048959d15be12e4a588cdb2f5629340a195dd147e31941648f5100960364a0a8a3b087a38c40189457289256544308a650bba13c2048c091014e0bc4600412790be301a072cabf2b3a2a82053c0a7082e3b9a053c0a7078e02440728ac5078a106c09c40e58012304c1578c00814f024400183c70e9e029c62c87e73145029e3a78ac5078e2afca2b940b020e5bc4c518da28123000c1e38121012242740538091000604a41e384b9262d029e04883c72652000c1e38091022a262c0038005000247b47068129014e4c142519316814f1b6c2158735023a049c0948009006e11a402d9709137e25a4482889703fe071c5ad830b2ec2116c1b295e08123) (ReplayFast.packedGroup 6 0x52cb934011824233a41a08bfa800f12e44a440058cfe0bc4000829b0fe2001a001ca5b0006000417894632231000e001800105e2445400284b904962fec007c121025242aa001c00105e244541798002800f538c4378cdb0f950016914822920d9000ea6e8ffe800301bc259800f000600140008007010601f4225986d124623f4008806f0cfe0bc41e286b300e250b4ace84a90ff648e48f594b126062f4c8d9407d802201bc03e8091013d01f603e84b900dd01f6001805b000e003c041882d104e00440378005006e000403e81cb038e029c259931502521fec05491b31de60f8434a807f1156225c9cc89212f920b34c36842d108d02a6041882300de19fc178800f078e52c4ace8342814f12cc91c407d802201bc0078007000a000c01b8001029205cc46388c9124222b4c36807d0856029c92991c702461bec83640a7802201bc0018121025247d437d90aa810702440418011247200240078007000200141e286b3019a61b4492894108a1020e008923900de0bc40078007000a000c0008ac501061bec84d812115a6302ca7a8be0813f12a49814083a3d610ac5d9832b06762ef455d407184361acc025942d177a039c8f5832b016e0f8a008c0910002001c002800f013e278c490986d085e10b4c2c845913d622fc467889700de0bc433f80710e5600440018675006e02bc3af814905320ffc05480a709521fec25c86d129621a2405c82e70106424c25890a925f646bc5178173090e11a41ef81cb01f65782041c7390106418a05cd42d23c61ce48e040a7813e278c0028001000e003c03782f10cfe01c43958011000619d401b80af0ebe0a64382846d0952029a054c72b0d561f3443d86d101a21a6c054870508da029a04fc0050002001c007806f05e219fc038872b0022000c33a8831006e02bc355875f02920a641ff93dd0f121e142a987cd10f6528c3688cdb29621a2434d80a701a212e405c809f0daa1cbc38490a914aa4bea05cc675085e1b5c4cb409f814e19d43af82990152601c493864d0db202e404f40d1897224ca05cc05b053202a4c03892912aa22942438489013a13843d884db1ea65d02054c45930a1029e234846b013f029c8ef4011906219d43af833d08561b6cc3686e3124a278c9ca878514061f3400886d10d12265a038c00f000e0004038833d0db61b8c15c407180e20246259806e80e300140038071012208a41a9809e814f4bfc97c8b4525f9027e0078007106211544a189d10c85024603783c5078e00140008007001e000c33a88310df612a401b80af02920ffc84b8f131e22423c04f805b043604242a991bd0122424436c80a702e6072c0e380a9139641ec37c40a988d21d7c0a482991242225405488ed15c6616405688db0d260f9a053c6750ebe0a6446388cb12422b8c4e79859209e1be41eb832b2989027e03786fb000e003c41886750cfe00040028003006e0f1c1e2809f0aa6029a04fc8310cea00dc25c809f014f2684084409f90621564053809f1a6e05c420c8cd8814f06348dd930f06a66044b69409f931a1c8404f8c9b0c21027e390863d0c7617f49fa829d19be204c40b869d017251ec1944071800a00040018037000e003c05788310cea0f1c8f3807120b24f8c51782a523ca47842a985cb0122184430b863b0e42263453b4091878a081c1224071800a00040018007001e20c403782f102920a645de84a90ff601c4a7a80e1012212e48f14091a38204a46054071a3be016c23491c1006e12e48f1812900fe2ef4195804b115622bc44a89cf013a646c07380a7275501be000800f0ebe001c0028003006e01bc038867510620244057809f01ca034408487890436278c12a892112f2479cc36844701da2f0436993ab281e02dcc1f85bd10a24792076c7352381039641886750ebe0cf421586db30da1b8c49289cb13c64e5437c878514061ab4008899681a30014072817104360344048800f000e01c4418809f00de012c1e380ed055e470439a812701ce02cc05881ef190e290c6454127ab3a4f9c64340ed8aa603440488005001e156400391e5195e03940b8821b00de0f1c07593e7157e15ba072c0d1000a003c04880030002001c0388831013e00dc05783c701da479c072812719fa04d600491c0824f0abc8e0873519ea290c67c40e581a20244002800f0ab2000c000875f00e2027c8f285530cea01bc14c80e5055e03848e08735024e04a48f184a312b2477c59593ab137903960688091000a003c2ac8071013e47942a9806f00960f1c09a82711c3203948e0413580de090411d804b00ca28740f7815f0b32194c2a580ef0bfe107c2dd40ed90620cf43e840d180e201bc1dc83c704aa262c11383552b3a2afcb078494815f20c433a855b045a042204fc091000e003c0388001000a027c91b986d124a2504418800908a1027e048806f000e0004214842b044e47a2048c007001e01c4418867500de00043af8005000600dc1e38685294614f42a98a9d021208b404888eb23f5024641886752946154c3c489e5138223ac256849d179e5c248f7407180de012c0078007000a000c01b8001078e01c4342853d012210ac90086712fc2027cbc691f8812301c4a5185530002003c0038005000600dc0a4986d1252233c0bc822d012219c404fc8eb095a127492f934514ba4cd2048c8eb26a5))) (q (ReplayFast.packedGroup 6 0x34dc3c1963b03361e9c2e0865c85873b9c0708cee857b4f9caca8ebf2ca2515c16182b9080a105c63f8da71b4a36043318da08573086c0cd82b905790b0e73884171b350af670987a70cb90ae665b82a582e239c214ec40d08b90a6e2fd8dfe851f0b1c3fa424b8d9a59ca11cd0630452487a119c74f16f90816b6a8204845f0f5ca0042278002518a112c76d0fd9088e0f68190843f08f4b6a936b06e62bb4426421d82b2161209cc13907a50866b0a8a790fbd076e29f957329f1068687e81db043206848814219a1b6442c39a866f21fa08647d38129093a43fc5d2970e843312d487e420785d252c20edc4b32211068625690fc81230bc4048418d80025fda0b3c45b2569058625e84a4824f2f6c617835c81bf09a406f804b01060a6c047827104de333c00087f3289e518206fc00100962dbc041829b011e040c0988107026609c413793e70dd25174161946301c2193c3288f5d01be130428d84990b2a168c92e85ab0caa059c2f5842710960e9c8ee92de81bf1ba408181072b3a130428d96f0810709a422e808300020a6c025808f02b204c4099810104d21ba415e82c30c9e241c9f38ebf2892109c43180de823b4944347923c81f709a419580fb023a1174000923e823b09a407d832b023a049cbd4411d865603ec08e80011e7d04e600083d0823b04c4a2e82c50cfe0472093c00108b9047655f82fc81f70cac09881050202567472d837720ae0fc408e80fb024e0bdc37481392b2a2a4209cc32b1cb60414080832104de147a093c10504de0474134905f05da117208ec32b1cb6415c32c8105001204c4099810104d209bc08e915322b2455c3998f7d024e241c71786bc824f04c4ace8b92823b00240908131023a3f8c1a78fd2824319dc3399262823b0cac72d90570cb200240988105026609a40908127023a016c02c924323422c144834127801204c4099834f24460d3c01c832b20ae19640048105020209a413781150e662e1c6138f7d244246644838b8905fd04860049263069e489a08ec11527c1042624e924281f71c0466d40ed89820c5cac440e5880a10646c0846f18fd03463429360819b0c8c4c2832081971ecc3ed40b9ad8e1222057c7792ff502a63ea9756812300040d0407d801246249a6901326964ccc39a82ce808701f4021878f294501f62bd8ea280870004021407b94de140a037d06d0246494a02acb2d221640dc117913a80871fcc614401180220244394801123d601ec964800100aa517484d833b0085015603d80af250602a49958001283a4c743ae80031c1a024400891eb264e0cac021909b2472012c06d86bb23661a441b08d5f121e4ed49854043802247ac96483ff0002000c03d8043012202bc941941d015235cc218932b263a1d7488c814b0fae086c14b9327014600ecbc2806f118e232c02a939912f222ec29b80cb022a03d405c9009023e01f43dd8d70817301141e640af802247ac03d92c9000210ac6b940a980022b0c00c97b08123024400092c900f600448f580432232000c67486b3045a08a40258d73089610aca2b8d7f2506565435d8ac314861c841bd84708123000403d8011008602443be8f812f2644649648ce9045a5ca499140918022000499595f528ce1fcc75187a50aee3b7203ec3d707d20c32021c01123d601ec9648001053661740279565287257d4021807d250610ac04881db03da2af2048d5d70121010e03d80012aca57d4c2e9439002247ac964804325062bec215809104860d6a048d2c92646212c4198e6c808701ec000985d0022010c1ad407d83da5e52021c3fd27ce0384bca401180f60004565909b00fa402400892390242010c5fd401180fa01ec0008acb25921acc8048011213501f60f8807b80064c9c17282ef2366402402c869100f600dc048807d06be5fd203ec07d23d60244177900900f600dc0b48003264e0b948d9869100b248e400492c900022b4484d86b300fe22ac45888af2732233445d960101960f5c052930b08263c84bbd82b3280208cc98e97852656027e2bb832c80fb0244177900900f600dc001932705ca46cc02c807d2471024603d8003264e0b948d9869105de402402c92392592000408a81210252426c98a8091265638340548ad123d63c1c9cc88ab013d02a68d9835f059a23fc9ca80a9131647aa054c35f2472002418089f706f65dd4985409f80b200dc04081c702524c54090909b023a3d7c56891eb06c2027c47d822d043e1cec99193d10c72389a04fc129262a00dc00483611e0e240c47f93990946233c4aa9395137e4c0c9ea89f706cd024617790092472048484d82e523660024001932700022cfc8f583611e0e23fc9ca89f7261602dc9da8e2280f7446403d8083800207b43f98a2280f74464177900924724b24000932b157e055484d812100f6575c991884b051d01ee177900922322afc0aa909b006a48e4090808306b6013c17291b300b20a5400480010436024442598c30c0a4c2c23580a5019622dc45c8895115a051403d81c50339024617790092472446455f815521360484995804f259200041ff8c3b10660584210847f28ae30b45ec8e7903a630da041d23900120bbc80480012df62afc0aa988b213501f6c428f0680e3212c4198d20800700041789463222a426c17990090006296c008c011247101be98e87d708da) (q (ReplayFast.packedGroup 6 0x438c9d3925486f34d6486e4131aa4a1dd206fc13105f6037c17e4083810605521bbd15324a248f41678fda86cb105c17e414198221f34316914d0f662f54200862d06ca30740a088910595050628587cd08ca05041438c1919fa1cf42f98afe86cb611460741e590fe62041cf41dd83ba079458543638ace5c121b0c18b286d0d2e9f39554868701240ad953d109a03a219fc57b1df90cee19d84ad067d0d0607381dd03ca2c3a083c10728150cfe0728f328677039449a432f9cca39da193c67b0fde1b42190d3e700c20a1407d406380b6018a18bc7d52dc6252a187d1312692461433b803f27960aa2102d649040905067aa954681f7050c07d8140861b00c42a38b7485ef1e743c88a2085e7002437a8b1684b709fc0d587b110f64f142c9955b1352269402d89f512c606ac3d8827f0b26567c43d96271cae2aacaad875d0d5e00dc12d98a085e30bc4c4942e7ada200e478f42cdab3a2fb2152c6611df50a7682390c322dd0a3eac398c70a02326c7df406b846e325c11e806a84031fbc33d8c251dc21b420ebcc2b1dde075c77585f31dd107461c9877d02d204e20c3c5f304f6545ca0d823482cf60743b84119a172437c8738fa302420c9a089ca93065104169569347187a1f549a14095adca044c689408981120252015c8872892105c2068e51082e108465b8423082e39e420b8e77082e37540728c31005639d47a0949131361dfc16389ab1c4606fca7a95e91a2a39bc06495a48057105c61884211baa0394a7a85af1a2a03ac0cd82a50055039608280090232517c0724119823203940b386cb05ed046608281d1071203940b3818702323d0c16882f2830f04140048e03053a002408281d1192a0e24072816712ce24240c38de51bfe142c2404105820a0a3c072821b05ce03841664105851e059cb20959501ca259ca9c81d12cc632dc7288e791cf6397c403959d1cee21dc1868301051a041468a893b04010c363d9845902ce0414a86952106f239bc38182c70c4610ca147c16701ca0ba478b828f196d0ba620b82e8851f0394147830d0232105c73b430da8ae039423f816712ce1c7477088912a8e51ec20b850b058e394473a94911cf10a3ea2b80e50e56046420b8e7501ca1cac08c841708fe059ca9c89670c3a09fc14795e91562269418694f51a2a30c47288e5f1cde07ec22c9508861b09fc55889a510fe187473c8e511cbe39bc73d87b32c590a3e39580e508fe046420b828f1cf10c2e14380e314110a3e072872b02320b1c0b3896708fe515c147841729223942147c87f02ce313cb0685130e7a57a41478c3e86131e443ce866a85ef594408c42f392d6059c00483891c0232546f28dff1c0640e47a141198232074422f888d196e046448480e502ce259c73c8e751ca23d042404119921203940b3896703a200241748c95059637946ff84810232380a174c4cd12ce6394a9c82af27020d74a9e972331ad0b0e1418b8483a33c5c072c1d101ca0b0cb288edf02ce039460b83011dce54e4a3c992f171a074648480e59aea0b0c0e881672c82515c0008edf01ca3682161c89102ce1c743a6829d9122059c25c93f0853754e46c841d19b4a3b946ba416782ce224414e81d1325e0a6c6d286c30cbd0a6e14e81d102ce0a6c21a8d7485370a740e88167053628ac6ba41d1853a07446d3429b8d560a7414d816728ae64bc3dc8da107fe142c4cc877d05c10a760b388dd0b1e059a14dc16700ba31fa0e8c16703a2595c1358201a8ae39d20e8c16700ba567431681d11aea55f4af3876b1dc23b940008da510f233bc63f8d8104021e020e8c1671122074446e991283a3059c44887cd03f2551c285805d2b3a1cac0048ee12afa63942068c311a2a388c65b8b411686394407b845b2ada58640d48e5f07262bcc2d38e7282cf00240e8829b02ce2e645ca8da3053a3b647818ee531ca3dbca2b8417099a0abc76b887310c621843b58cd51da234cc3c089a90e2616fc74d8a3d1d210a760b381d10586368a0b3c1d102ce359414e8e3f05876114781429d82ce07446118d6505363c0c77298e51ede515c20b84cd055e38f44318cab1c72117468487810a26099c4d2846f127238b42a283f919a238ca0b3c1d1070a300414e8beb1496515c78b847f18ae2f7462d8f0331ca611420b886318ba11740b3878104ce30fc4d283f90a8a24e41c98437188d0a760e884cd1e050a6e0e880090c41074600481d1053633f477384cd0012375214dc29b053a0b0c173c0e1149e0ebc1ae42c3853a074415ed63b1a290a760e8829b27ce01841618a4f19dd074614e81d12b2a4f9c63f8d651b4e2b646ba8da31b423b94b288da5080a059c6c0429d8b5e0a6a0e8c1d127ce58ec65b41d1ac76598c73c963b1cee0a6c2d7963b1cea58ecaca8e7b2c760a347118b4302ce0a7472841679ca626a44fa870b135a26942f9861d10f61004b0c87b303520e048dc967d2736059c0e886910d5e200c4cb429b80120b9c15e8ee72b2a37ec9f38c952cc6380c70282b90f06289c5248de51126151414d42bd85ce0af49f395951d7e59441ae800105710b9e15e82cd1dce33bcaca98ef28f200cc66e42cdacc60b34a7a84cd0f4e0b9ca3c8abf06b90b9ea7a800928f2598c9f3840d28ae508a15ec009057a0b0c16680e1099a3752166d66327ce31cc6958d352b2a) (ReplayFast.packedGroup 6 0xb4026833f093a168c9b084ad0e92193c11982e30c1a376c1af9833071221acc0980db1eb21edc2f5939080db168c02684b302ba0194a2b833f093a4d8425685ab0c9e19445d4806d01d2039c17d843b005a0d5c034830b05a629041438b0c80db1d3c074832b01ce53d42c582fb005a503c26d961500da1ddc0fc83f509d2376a036c2d72e9a174c1864065a8ae0574016804d096612744758575095a4d849ec82fb0c9e1944036811b0306039c0748031037653d4120823b06ae0194307816306e6151c0d982e3074e084a0c1c58b05f601b40168027016a02dc03d82330c1a376c5ed8e1907121c9442e411b8236009c05980b70162522c2e2806503de060a08dc2fb00da039c8af82410236105417181f30b75046e07380e906ae08ec17d837303de046c2dd41b9961e060e392838282c72e2c13989fd1645057611383ff009a0cfc259849d095a0574267821b29ea060c9b0864f0cda19443298163038a16e40f685ad0b6e0a0c5c5832b0372019430781e1028a1d3c76f896f061e0ba42788445173e44f47d582cf22390ba6296854d027239e46bb8d7b1af24ebc3cc41e1805a285c08680bb104106e6141825f076a04e46ba4163844e133c0b181658ff24e1a086c02d161e2e2c018835700e60434b6e416383064d843298651044e133c0ae84ad009a0cfc25980c3093a515c9c382870b76218c4308b8b0b3e058c0b2824324b65a1ca50911f087a54aa0b2c27306ae0cac2c5874f29ea00b412485e10c1e024c0b285471bb60f647bc8c0526fa3bfc03e811308e211bc3c18a7b1b09058e0b199348307089c267821b095a00b4026833f093a15942be85752afa4e1c14388652b1e4e0c17480e507ea0dea0aec227099e05742be85752d15057611384cf29ea07841388267095a00b4026833f0966030c24e93610c9e1944329874f30ea0e1c0c1837f016e503c21e84db037206ec2fc815d0a0e0eccc7485ba86ff178413882670f8e0edca2b976d10d60dfc23843b784e2099c3e383b70bee515c307438783c209c4133968b24b6344c21e850329ea0784133802d28ae118cb2784052c8a16ec5f791bf10e629b41c383308a0b460c8979923267d13ee89792ad267e403c9a1869f268d13c68c490bf230e45a4862918082cb2df4280807b10d65dac0b281391e8113be5f796851dbd13a662e83eb9db2144c76a43b787aa04e47f683eb076d0f1e4c983c689cf0a54a5f44e5acd25b5499785d889c70d4409244cf809a2e3a264c6790cea463225ec35701d512c6a07860318de28a417544afac2a3d6a252c84b01ca1aa202fc6d900bd01160008b6e80830104022835c894300041ae449f8cee0d4427744618c2a62fc712436fae0e5d820f2c1710be207921b2c88d32550ba65068b7c824b048c33b97cd279223dc0058124857b149c2dd42b7a4ce1f549314291a1c63f6c92a9251247a073401b86712911064e41f884110e104f6142958f005a32a412681931559021e2bb8184805f14846ce402b99de345420b802b2c763b841748d328057105c01580e519fa00bc5f5959d2d8634cc82d8d36805f105c1488d2d093e3c5c639802b005e34cc44889af1a6264bc69b8a89027a143c694402f882e24243958417056d00ae24f80e507fe0af4691802f1a6633bc68a89670a8a3424692836519fa021c69b96c300562fac3bf8d3086cb3454677802f1a660ffcb1d82e8857b127c2008c731e2e33ba148c49f0b4a34c443e82bd17d60a444488cef1e2e31cc5448d290a1e613c4d2941f06ca348c9e0848086cb039420689670dbe0dbc6844291852216b463942919a6633bc24f85a51a620af45f5851331362694a0f89a913ea235443e82911a465244ac091b91a2a0b1c03a86ab06c90a46072840d12ce1b7caed8d0880570a440158460857b0af4677449f893e170c69a42b7856e64bc69b449f893e34d215bc32b1a661bd408a80e51a620a0428980850efe256c5a389ab1a1234a438189db0e86128435580e519de0adc68a44a1a78233ba24fc42319dd0ade08892532bd20df496e95ff09760b5437582ff2ef6085c15b42e997d60ba448482af024e342469882ff0d563a4a24dd7dd2ec90036338800c8933013c1e58f7f29ea067a243c5db0fca3a5429a4483a9e619ec441917e80c316cc030446591ba119223ac5c918f111963888d7488ab039491a41dd8162077459a4451805a2844577444d8a861e92223c8710a6a3efa21ec0b71e425b6a1a0c0490682331a21ac8f50c92228a037c03926f5003e007806e8253459c0948e6a886700fc21944318a6a10c2219cb6b11ee233c477897910aa21442f693d488631794c158beb280e315a216c18b0e6e1f8220fc00920ed0e9e01383a70651107611590e2882715fc2dd4407805a284219dcefd00325c120c7d15524ae497c8e29225031e482a060c33b0181100e19d8a3287fb0cec4f043f1867656421f4c33b27650f9e19d8ef087c70cec49643e1867659f21efc33b11cd098e19d826287a70cec45443cd867623921e3c33b13750f1619d89b687730024ad143afa42e438c08e8fdb247a650c24442338a1608ca1cfd151007e43720f5c1ed03d5020e9b9808304bd0e466ee8dc5181e3a4c6ef438f97061f0a0f5c1eb05fd0e368a9920921c6100c5e39822870f245cc0a8b6c87030b84521437ba2a6))))) (q (q (q (ReplayFast.packedGroup 6 0x88c7ed811722a60a8492896d111de48c449081f303da493404f81170542054c92a875d08da046c90483972b6a07b408d920907fe088c92891530cf20a4c9299223077220c4217889f0fa612746ed83770e0a20da0f9c09f022e0a84928925522a619e41118fdb242e0aac91888f1138202a40f941538446494492a91530cf23f6c01c82930eba11b479a869100b248c4028815324b6485c15587d5062e23bc19b870510ee4e64476945110061bbc1ee83f082a70164348925522a619e401c82930eba11b490496d102a623bc44a9399124223b404e98212b6a1b4c183835f08520ca48e1409f813e045ea519230813f027c926811721c608cc150c4b3246108ce1118fdb22a600e490b925124621a0424e923d054a582c904894b256e0b0c173411784463f6c8a98039013e485c0e692310966494449e88f711665bb40f9409f846649341118fdb0506438c01b814b0aae48c4927868109664d8404f925120ce045c0fc8b732412454cbc08299173e19cc47788f72e0222fc21487612e9e491437e8b9b2da9045e0fc8116846708cc15090e2858710046db42a584463f6c01c87cd256d0a862c39230850707b410c4233a49a052c1118fdb006e08cc90b81cd02ee232445696ed03e648c2119d24d246208cc120c4b324a108ce91894a322a61fcc340983724121d9c1118fdb2da219cc477992312f207e42c094f7249e5cac922406d80da493a111c4b5246108662bf83c9033653d47504209845a488a0cfc001044506762bf819f033a53d48184071822e49540008169249e488c1268070822f419c7b88143022e05a40b2c24d0055045e7b88fdb0d061fcc000857728b63a8c91194f510821d5c3b4925317ca1c0c1a981172462014c0c682f108f64674928849d248a48f436c816483f3419c114922283e7127491e41ef92260db20f0d3d3027106e61dd9938810b06b404241b3806a19bc1c54183878a614a0b2c0a5006a19bc14a868f00b611a457189b5297e26ccb6793e5115622dc4ae88fd10ea5bb4c9096af09a2514413e81f7100a0f8a01fc03f1f71058e20e906682bb32845ea8c8d1d26327a09bc7b107d1046e0ac83bb2f4d036606c810589661d3a06cc5750aca15ec24e85af010600b45be847908ee585406c84af09ca5dec280807b20a60eb475740d981b201941ad40d9893a020c2d78b7d00ca086450a82ca8107019425a814280fb0934032c4b500c901b6926925522a610cc871406580be2424032806d00be23aca3c84ce80db12cc256874f095a0194016805f096601f4784808305fe01b2041c49d169602dc323868529462e9c59384b104be0a92036c06500fa20e41958f0929ea12742568b4b00be013419f84b31dbe04148df88010aca15f42ed886b0dce01b203ec065005a017c02680d90236057403e85652fc2194c04187e32a56570a041c04d026e153a03ec49d095a019402f84b309de013419f85d7010601f40b180e727ce14520b1d4f5237e4ab49a1932d2306403c9a387d52119020e24e84ad00ca13bc02f804d067e12cc2be84fb100253d4041415d82360364256806500be013419f84b3093a191c3428ba71606175c42583d105422df47cb84fa823703642568065005a017c259804d093a0bfc17e8685174e175c08d8b7d261a414c21d80b10755046e02f84b305fe013419f8ba727ae0bf425684fb1096267c5534107a1c6485c9288fdb24aa1a7c92640d990c2017c22f4083805a0134ae18ab91096200203ec84b237e13ea036c2eb1e11019602f804d095a3194032864711d60d2403680d9090901b6026828d17590196aca805f0966013419f87412b3a045424e806501ca1254594921b056e456493192431fc600e412e40658966013419f8741095a0194ace806d00e7041cb78406d81c20cac02f84b3009a0cfc3a084ad00ca12740368477237e1864082406d80be12cc026833f0e8228fc032849d26c25f842be857500fa200427d40659212017ea2b804d067e017c3748227022a12cc24e80650aea12b46328a3f00da1864070989901ca0c845cb8b8080db565402f406580be5654256807300ca013419f805f0dd2089c259849d18ca28fc03e85652b3a04542fa8f7700d901f62ed85d910d602dc1648b2680e70194026833f00be1ba407080d7041a03942568c65064262645cb8dd1249e15948df4065895a515c032804d067e017c37482270966127446995951002567408a806dade2462a032c5750a625f5a02fc04d067e12cc24e802d02ba515c032806d0d0a12b41728ba70002262c9c9832b109601cc784972301ce570c55c807b013a2a9c119932d267247c4927934500be46da039c04d00da0004032868502ba4e4ca5182e50c8e00b424e80db01065a2c0398031050e563a036c15d009a046c07384cd00da15f42b28553009a046c07480e7096605740329457067e12742568357050e5a2c12f94f504360bec016824915ee083410484af324a08cc1c6807d148e1324282406d809a046c07480e700da12cc0ae806528ae4d84327865102c6060c17d802d06ae097cb4581650b760b0c58f82d32db9060e17d8237047a07b468983570b760dcc58e4163989a63ec2dd411b80da12cc0ae80b3016a02c40f781b906ae0a1c075406d89660574032945700da02cc05881ef175202dc05a80b3004e007c2c584b305f6) (ReplayFast.packedGroup 6 0x75c6558085192a515c66981d319b2072466a81b917ba0a047ab8aa92ef60bcc38187091996044477141e3810a3254a2b8cd303a633640e48cd503722f74aa587290055075e0428c9528ae334c0e98cd9039233540dc8bdd1eae1bd4072870b0406284c304830119925e4c5544085810a06e6b298cb6810b0caca2b8cd3039233545388a7517ba0214a2b81c91eae334c0e98cd9199206e40158db51e02061a0dcccb7037251e2042d539010a32aa0e9cc7f308a32da0e4ccb71dc206e620b8c7e836f03940bdc4ad001903662598083896a020c256874f01ca003406c82ff12123b7a06cc4ad01b1020e2568082820b12b425985b50fee3dcc24e8051020a2b5c0db878b02f63b7c79596f0836f1a043c684cb1dbe5bc45148f2a83632d344b941058fee01442598065093a12d42d885ab0b6a0414a9381b11e563904156886d10ca1e2c340833f0676005c00d8fbf146a414424341b1ab3a598cb784105820a16d40288f731dbd067e61f8e8f0a263a420b9c0e502cb07240b24147849a051a06cc0e5001a0364a51416d897600320b3d761246d058e027804906b905660048c1a82af01240ab815502b1055e9f3828d0372118cb2288610332055c220415982b2058c7c08edd2aba0f2410e4159816a0124aea964502b206e420798d90361058e05a81632afa54f20b1d5390656012414f816324b659120b1d45707fe10a40b481630776105c20c841b26ba0f242a281e925d6075c30981671dfe3de45ab81d31809059e930920b1fbe455492f92570cea00e4b804163a80a066cbff81e3126e536a0afc6bf1961054e18c843e80f700b403d4151a7ce066c1428d12807734e481f803b2179051e0db802a828b059c2a7412db212057a08bc1512bc1007626a801c820f2194b5c40af8cb6194c16f8bbe815b00b43a588c2813f142c06c40718a0201ec0ac8eae80bf0394913405181ca0036150811700e2003402f8051044607ac17f82fb043202bc92a809f24110036871805f001a01c48a992310126491405692550b02494c83381f9093d02b6038915304463f6c01b805f0a5a3cd433c8b6b11de23c444b89c10966494424e923d020e04b41734071a4622e9c02f400d80be00345d39230801b0144111800d05420bfa006d231001a495402f8567015a438c9278681065a48249118149045a12cc8a990e324a219cc24e80711a79003691880ad21c6454c5b588f1138223bc44b8679249e156c1118fdb006e017c2968f35022e48f42599251020e0034096d2b72d1e5d84b84875b0eb21f4cb2c8709078d02b6028805f04460a8405681eb05fe0bec10c80af24aa48243af8117020d02b6150925100be15a40ad9231093a48f403692550ce202b4a458757023a485c3ea80a9138a275c9d28784823b013c0cf40ad80be15a403692550ce2088c918849d247a013c7ed858b0b5a28b40c88001242d01b60ad806c813f1d7c083406d8eda1262028c2a1022e01440368071015a027c91840ad80da014403882231fb648f487180370aa6017c1128683242e0ebc0e696e10b1622c41b188cd028a05cc911822920ce4d849184071a1c649448a986730526088c7ed923d00b611a401b805f0a5a3cd4b688b8105ce23bc47b88f104fa05b40e388971166270444a836701e602b405283de80a34944036805f0a5a088c7ed816902b601c48a980390ce6014490b9231093a48f408d92550abe15c43408b33130e162c2cb85990b4a16b42d583c3135211f461c83f916364d6a08dc7d5256d014608d80512461046e141925503da494403891530ce6088c02f806d0aa63f6c79a925b24464824b68875f11ea275c083859502361e14418882d104e5b4447889c115ba1904345868d07e1046e2a987cd1f81041e1118fdb24a2454cb6888f1138223dc45988ef112e19cc01c829300be14b479a923d023a2e0423497572ec25c2447683670f9e1f4c38686d90dba0fc2038c05f009e067c928943924aa19c4036855300be088c7ed9217022e48f40388a2d020e4822038d43924aa1d7c92887d50ce248f405489c513ae1e14038922280db01b487182a124a248c408d8227093a50e4a319217023a49541df87d515b61d7c904411b80da438c150923100a2494402f856902b6454c08d9217025a49542b885ad0cd20662096c67300be088c7ed82ab0faa23d447889d713825a0c0549209263e48f208dc06d21c648c4028805f0ad2056c14181ed24aa066491194f51b5e01c6418925280db0a841118fdb00da073490b81cb038e017c2968f3524a2046c8a98071022e233491e811d2da22e0456e88ef112e5a3cbb0965901f226444ca81bf079a051c096411b844e48c208bc49d246101b602f82231fb600dc03688cd02ee052490481750236045c2a6411b80be158c104924e822f16b464041078b16153204fd2550446127411384b3242e49443ea829080db01b4038c8f504463f6c8a992312da20902036c8b104463f6c918849d044e48f4b70921680bf027c02f92550af648c202fc77d013e088c03692310afa15d4259810700be493c871816300e101b63be809f0aa648c42be857500d9027e92682231fb6027c92a875d022e454c01c86790236438c0a5855902a623bc47b88f512f2233c4eb8a5302f252d42de821b0bda208c30b924e82a7046c871811722a6027c5b592548237)) (q (ReplayFast.packedGroup 6 0x503c59d83c4828b021422d877d025a58343ee89f911ae26b45be8e47005a00ac828876b028a168c0dd802503560fac07b878104c607d40fe891d1d91051604281b70f4e605c2dd8c0302e2105c9ed91f6825b16bc13087a68217062400286cd04e664bc20b8f40815b23141ff8909015a021433d87ef1c8e00b400286cd04e612a425c877d0d5658345be8401177658547a0819f032a5d3422d85bb02be06ec3c981ab0f622a7c77d90530fb2134c078826f13f22abc4d6802b046e2a9c131863303fa3b22056c3ff005a00143668273095212e42db903116fa01ae9d188650a0e008c085817f16b1001603580052d860514096806b04e612e40568887005a12a425c832716fa07ac085828e828b04b425c95be825b0014096406b800a0514035412d9dc204b20a2c5af040101ae0028ee1000a09ccb288ede804b314c62b80250f6210c4be2402598ba315c2f28024800b1fbc0028007000a01ac0a84005800a0a0c13980e5097e12a425984b90fde19ec1938ded025a195c0b98145077a09e46cc8c65147e3bd491a802b2b2a56fc1468e470bce2c3c6e84279ac2a07ac9d68f2b0426097c25e4145864e1a6409687ef0cf637b425c944329c616bcaca8c9b110e2df442493ac800b0a0c07284b3000244540a2800502e509ce07284b900190256295809484e31b1c25c8271109626343908f810cfe194434e94f506ba0d5c5ed84bf2dba09cc09c93e70696457c1608a3f2fd2205430085df186a0fca139c7210f725654a2b8f4100a109c67c097e5325d09369f682a884731ecc20087da845708ac86e423786662f445e2420d86ba05420dbcd9b041a366c072992f28f224240d8861900563b8411b8eb7036e48d211bd3e72cc658ec15c420d882e39c20eec8912355075e13281f883931a0c1e08b02837b1a0c1e087aa83773b0c62985131d81065671c8e3b0a26308a044c2791ca6506c04441918be607220b2d5851fc1038631d863d10e21734070415f8aee1fbc2dd412d8aee19eca2188530259055e1ab815080d7000425c8949077a0d7408389dc800f017425c815702a20d5c5ed835d000e00b436684271122118c4ee82651bea01ac4be4157800e1b3400080450cfe445400b84b902a21b24366805d0ea60d6c213889108c6277413287171bea101c1d48c4882a312cc057c09102a202bcabe80e52b3a03ac0a281852716088a057c0e509721d5425980ae82a30cac5eb8e5b02a2001cbf8415189721c5c4ee40af910653d40a2959d005a1b343f88157222a12e45b8875127e2120c502876f00ba118c083842704ce5ebc0574145828a05440abc4b9232905460a887fd29ea00ac11c90dc828b1fc40a287a702ae1ff42bb816482af05140a8c35d17ae37520a2c4b907920004006938f17ae454486e9063047248e47ea94f92d2a5b4a09ec0012b4d04b63f78c25064d04360eb802a81c304b40a240d7850e083443380330491032640a88c2811f27fcae4836c811317cc83f80c9046901ae1d48dd702bd01a603284c08067090c580803300d201ac044955f08ca16ea044c465057901ae0358033160201a47e0406b809201a401682430fe601ac06b806501ca0224081808f192e056c126408980d601a4024841b02a101ae21185b50112036c01680e100d635d2070c03300d208dc11e8af10fe61fec0aa808900ca1a1c06d87e90ff2012492d802d048613042958d750302447c53780e122e613d45b040e19d5e13fc1b8844681132c04019804906c203a48ea840b070501a6034818b2afa08f4121958f005a08dc06d8a1b156a492c0aa80490b5e022417d8463097221949c1809596fa0142044c1951ae901a60ca857f005a090c11b8b0101c204f406b8089151606f437485b1084d00ce2d18283005a01a406b80890dd200ca034c069046e012492d810d146205541418243047a396c04a815703b90256231886316020a0c01681bb012a055e20b84a4812b06447108094821b01a411e804908c621947b3406981c2055402485a324b60d5c2d180e102aa00b453680db048608dc11e804902ae118c10c886310c254ac034815b0b2a0d0c2a78a1b0cc20432034c5ab01c2055411e8237005a29b413980db160201242498e210b3e01a4254806b1e760bec2134257b0da481a126c5551ce109065be800c84675b84a429708844f0d4c1b442239096087e1fa8e04834700b40d1401d853e007210ec41731fd086610f947c815319c40544029852a2b8a00fc029003d07ae32781ea82a7207c0a942078cfe081a0f4c56703d1008e010802280db15cc03642099a020bfa060c5e90181034e19e80d284071cc420141f990323a5a00fc01f07dd07ce8a1942483d7196c24741e984e20d620f1c1f11085075e9808c3083a7543435095e883930cd4a8b825714fe269a0dcc4a1325d068e390878f1a9502160428c9528ae334c0e98cd9039233540dc8bdd2a9600ac37a81a31992112440395071552511c66685e1041a2abc65b41a383ae32ac0428c9528ae334c0e98cd9039233540dc8bdd2a9600ac53981e30636068c2f085ef150251fc6668aa30761068e0428c9528ae334c0e98cd9039233540dc8bdd2a9600ac0f485a70726075c655828705023d5c37a80e528962d2417989a9196e215c384892f31f2151431a8ccb19ae331408887d5306a068c57b41e983c6) (q (ReplayFast.packedGroup 6 0x3bca0b840d073a5afc06f40558672093455b403fa8ae044c04b80ef2b3a01ca00dc151036d005602a833f002e0054032857b003602142db817c80370714340857b020a1e8c02a945b00fa33fcb96856d036e178419f801b002e0194023849d0b0e1df40e192db027e3ef401f9569051218ec26e8f0f18d2140c0fa870301b209f40608ec51d8e3a9c43a8ef901f20f8c3038e8c818309f40d581471d323a7474f84fd0181051e22b81471d523b3407c87b11d9e3be443a83fc828f14bc505859d0ab9036662e8c5b18a6311c62a887507ed01f62bd8681020a605c0db85e1000a161c3be802b0c32185c2db85a5010a05c413b85611312236404183ff29fa169c0d08ce11d8d015606c807d005615ec0db94a300ca00142c38055028e05c42128084828f051c0dd95bf036106ee89c903303b64302082c7f3020901f62c3807c807f15ec34082152e5a00fa0dad6310bb9069e02783bf160264e20d2c1db096a3ffc09181a5094e127496a41a58186068e1518bd6833f03947e9401db25e0e0404d802d000a19940cf957d2af6515c13298bf175e0d741ad88c30e361c6438b81a30d06007433598370eda094c2e2419f8702067c0d282bf01362f5a0d2c19f07020014332809b082e2ebc5eb86832726005c5f38a14833f37541c08005005a09445d7409b833e001404d419f85c2026e52182cd034a54cc5d797750e32092c50294f52b3a570cb9198bf3032220ca70819f005a1e6c30881a705660ac4522876d0135069eace812717b60d5c0da98eb065215ac2d341a5ab3a030c0cf85e1110653848d5874f0a16149c0728da10c6230020cfc84b318e00145d74199a47220c491d4197a1d261b49074195813e528a0c4c09701de01a20bfc1a90f6a0f143b283e482e7212c72d821e82c30584032903c82c3127425984b51f6e017c8b2917110b2453a0a2c0091799050e38393f6827706940d388a482670abc4fe82f6826364bca27835b04d20d5c1be804b2f121c8208ac00505fd044e07780508207025c07781428203185455380e52449022e0458e8081df0a34a278097022a341cc47862b02620a342318861289e025c08a813b02060404683988f0c564ffc294835b0dfa044c22080ef048a35ac0b94113822a0d6c146944f08ba025c9ff8d071d7e051408994030dd235d208ac28d08ba04cc0a28097022a3fb46ba86e9081a3922098d3e7010a03940a285290a1656740984115a7ce02140728523051a513c0a285290a16567408a81319cde39d473b832f1a8d0456072828d289e04cc0a284ad012e342c08a83550c16477490f4115851a025c07284b9095a0454098415f8c22326c30c415d800a1ba20a2d59502890546042817100550516b1d82dd0a1605140a8815f02ba36949f381152c82594425b83ff00020d741ab852301860c04042989b08de26946758acd159e360c6b0941f12c6079412d86a282bf58ec2948da082a356740a88529287a03940acc4ad2471054607284ad02a205640ae86f524710576b1d959d1b450566b1d80e5028a142cace96411b4633e46b7827b092a41720a8d63b1aba0544b1d959d1c0221fc294850b27ce0a34b27854508ba00041984151ac76051467e850b2a2e269c4f488df134a24e42f9827b2b3a38046a7844b100e0dac21b81d128d10516a3c800102a214a428593e72b3a105c20298f92c82051439f81592d220d1a0acd4790416054404b81970066147c1de809709722ba20a8c0971475051604b819682830664975917b0b7504b633793b90c6d04a6ab7887082170b6c21640fb8146571cc1340ef82c62e0a066c00507a902b607b838514c50246b73854d079d00c61b286ab0cfe081c048890900624e4c162845f08ba59440ec80170032218c132826707f602b47be8345064902b650a8390806302444848365040e19fc22f966f08ba59440ec886310c2099413382690062584422080ad02aa222c103809107f6285406684b905960032066ce01319605640a08513070a32342408dc6815b0c8c53c80ad01ca12e4120403181221174134826704ca117c4308365040e0764b288909005a04e406683a108860e8c0778cdb063e0ad4018816101f60142077c67f153e28e433540cd82720d94103809108be218c22e826707f607640668365040e024422f886308ba099c1fd813901de0ad4b52886503b25944a3c966f121260b409480eb142a380401686ab097212a40ae9383021504a61b282070122117c431845d04ce0fec09c80ef2d4a09a40ec965128f259bc484982d0cfe00b435583a50e6e285470084b90952057477d810b8a22042c352914d039a04a2077c67f15be4e34077410b9ff23eac80882271f2503ee37286eb26d9033e267835c815b1c7c4dc408b997e05c468e406b8016033a01fcfbd0b75009601f90bc800b009400287ef00d65654096406b804a001413984bf09721fbc33d9595051a2024a9a8c65147e03ec0458b972c7653943d287a7089a199c50c4025805a00143668273095212e43f7810b025a2df401285b3084a01ac81840258fde0014056810b025a1b3413984b909522df4b0a81950cf61b043558085028a009426687a6804b0a1c5be9615032a116c3be960d0fba27e44d689f11776391c01685770b4615fc0dd8025150206ac3d883eb04fa03dc13181f5123a2abc1238ef92806) (ReplayFast.packedGroup 6 0xaac0348454806700cc0248155056900be07b80651dc2021cabe812b1dc254cc07b809b0d9a62fc0178527030a159c01592350bce175c20b8200825711942c740f78d9a1994a9984ad005e03dc09586fd04d61b34b3988912cf2186c26b8c3306b6005c07b8ee101ca4e4c3418185166a3dac0db412b9d0a1b3430d91b1041103de00e86cd01ca3b84c0c98bf2afa03dc095826504de06142d180870ffe2a3c91a412b8c3206c491a40f79a1e177460a40dd8c3218540c281fd0369028e05b80e6811f170c22f88630281022e417855b01b901de17f8bb080e71c2c07b845b05024f14039877f20ba3a4c04589a5136201dc03c941f28a627fc36d80a3025607fc0478a8682570f9c1e997590276240a047c0f703f607dc04740f585624dbc07340c5825239e200ac5f32896269c4f488df134a24e44d8851310f2115c41e843703f608d44038a95018a20ec3af8911002a03d41e940fb84f200bc5cb40f581ea03ea094d4f5025222042d885b51aa904a63f985c2810f15d4043412596020a7a08cc67b04e1041e13381e881fb03946b340eda7ce2da206ec67729f210d4a9140b58cc2500c2a8408b8a265b1454240738a2604ba037c72714b1018e000835d17b60d5cb3988910c36579c38c81071bea0ef41d083a322521142023d89b135227d4497887d080206a4bea80cb03a203f2020cd731afe33a40c38d7a802b116c07b83cc800f1fec00380010d8a005400280410272277438b840702ae0e8c38e96dc808300041064015800a12cc00a8ee114b60614106803303861f8200ac1ed1dc1002e3408065013e12cc24e8047032a002c5bd8015208e42847cc806320d500562c38065013e12cc24e8681008e065400580412046142c00a806f083e3e3cbbc8f8480df2dec037904114ba40ea037c73310462f5c033d7812ae604b2020cb7b2046412485190b31f365c6cb68400b8d02027c023858700de002c0cf8fb1008208a4015400b80e601bc0ca849d013e161c0918067034a19cc1a693c9094e002c572912280e701bc0ca8681013e011c24e84b300ca4074b199191266e048c2d0406f832a1a0404f8047096601942c3806f2c660104015829d024a3eba037c50b002a1ccc0378123003a0302037c7330a16005441181950d02027c02380650b0e107c0cf80410c8600ac4ea822911f25f3c7cf4067affa161c0b0904d0056010628594f5002900b6016879f0f2e515c33e402da9ea00b2012c06f004900b6020800101d60d5c075802d00821e7c3c8879d016a1244033883f1082064c11b86eb28ae1844a2782650255019e05a80eb005a010400288c310c255bc40a94572b0e02d43ce8791092203ac04d806700e618fc09981d2805b01043cf83bd0f221e74002809b291a205c533949502a609b4144802d25d2125c31280728083022c020804b167e53d40fa861e819f5edc98840418116205c002809b29ea0ad40fa81c301d60104188835701ba0bec0678441042609bc076820f110a0ab403940ed902e110413682fb06ae21b4c6397d114d6388206ec09b011653d4075831101ba631c6eb832b056a010415281c30e2a559c7268245000a1df41ff896514fa11d408c40dda9ea070c0458edd0e2a064c1f68e4c8117022c15e94f503865ec40fa80050136221ca27956704ce0374211840d01da012c56882e50566039c05b812910da263c4b282250b3d04a603388690dda094a033c06710e103b60938bdb06ae246417d40dd857e1ef45ed8357020e04a2045c5ad01ba0af4a7a81c3000a513c1348b39279e049c1ab939d05f60dd416a824f0116165c64d917681170af4a2b94f501ba513c1338b390136022c71080728117515ca278269279e4e74002812705f60b54127888706ae0dd43b482c7084609d43be809b01860ffc3d788692b0e166c2f080ed0a1639e421c8b251c9e07ec0e089f9135a2384601808b046107069cd87db1d0d037615e94f503865ec404d87c91e76070416882d9057e16b4a2b88870f7e513c0988bdb04d20c541ba824f193601cc7928b2101ba4eda15fc04b15850af6a7a80ea855b12342844201816e1364a019414819f4dc499e406980d2148429380cf010e1862067c2ad016608042308096807f00fc06742b5807e2e3a156c03f0f41042e01f810a81c300fc070402d805a0c22038c02d00e10aae01f84ce821b00fc08642a5807e0d02150c02d269d0a7e01f8360824f00fc0934291807e314205dc02d01750a3e0168a9e831700fc0c54155807e0552146c03f25b90a260168fbc850b00fc8ea427d805a1f8a13cc03f059509de0168ab884e700b427c4261805a29ba12dc03f1e81019e016806684a700b47454251807e45e2127c02d0f35093601f8aa2849700fc5be4247807e3db2122c03f1ec9090601f8ede846f00b43144227807e262a10fc03f309108560168a6c842300fc239420b807e54f2100c03f1e1107f6016821083eb00fcae141eb805a28a20f2c03f2fd5070e01f9722837700b45044189805a093a074c03f01d1039e01f80e681d700fc075417d807e30ea0aec03f1859054601f8bd8828f00fc600413f807e2fea089c03f181d041601f8c0c820700fc60f40ef807e308a06fc03f1861036601f8be4818300fc62c4097807e14aa04ac03f182501f601f8c5c80e7025401fd651012e00fc0ae81030312)))) (q (q (ReplayFast.packedGroup 6 0x53dc02c806386f208945bb4059816e183c07385cb0436487c8e090dd240e48ccc3c842b0ece113a02ad4a306f100f642587210079014e9f381b700a6039402a94a329ea012c0aa98312aa6183c7b58059000e025c75293870b7621942a38261051901660038155001a092c087825b03c20a8202ad8ef00a706dc072835500960554029884b0e42263406881c301ce4b340af80072aa610247b180e080a7528c0aa80e5271660c2022c58305ca305a01ec98d02bd00c6003825a801f001c018800f02aa0394006867f009e0114254800506b60d94103803d28f224240ec97952b5e092c1098070807b001c02785b30b6e069c1258f21007900c6003800f000a00c201ec07b02b601c2007c0e50966014c007810b048600f48a8400f89660014007915080a712cc021c01122a1003e91d80030cee0cac00782a711e22704255800d245a5c4c25f9236807b0124151803d0316042c092821f01d20a1412694f51cb605cc05b83c3020e09dc189818e807b00dc151804917b6121201bc037054612d40198b5d006e12d401982f50956000c8319237245a00f4bbc816c806f00cc008c1a30022000c01b8043247612cc93281db02f5010e14180070546000c00282ff1b46010c25680528087001c151800505fe368c001804300a70034271816480873f5400382a3000a0bfc6d181a30822000ca7c88f1138223cc4e788f7116623bc4a6857f000a19dc91b872d008648bc36c849f0e8a4b8437f821b264216f441198628087001491b92151e62142c2618043094648b2021c8970526016cb4796ed2ec2129c0d581cf01f2045c1b34037800e000c151906f000a0a0c83582ff1b461ccc00684ad20c50046151800f002200342598003006e1ccc83589f306ba025201bc00706ba3802008c4ad001f000c7ea8039002248d4417800f245e5aec014c34f243d003e0148003002248d44178fd50072003c15186750efa01548e0803720c62d74a7c952311de23cc32286490dae1b5444b89cf240a266c43d850b1e621bf4b5a84e1245a5d8402d8137091500de42581b7006e1552014c003002248d44178fd50072003c15186750efa003402a91c10052487c42593ef11ea275c29d9233006f056c02486eb017e00cc105821f1cf602ec048823d042a2bdc10c402983e6212c03e40119faa000c008906329f223bc44b8029005f001c31c84a3012e48b427084b902cd00a60018fd50022418c7ea84e30019004601c80030cea090c108810b245e0cac36c82a911e6273c796921e801f15a42bc857d0aa6000c33a9235246620bc3ae88550f1200f44f6906311f2062c19582a68007000c0178fe28007000c00785872471003e00780030052029c15b921b0c8e0042007d2390006161c053926324ce19c4001802902aa41b401a80a724c612b4007849d04ba490a014c0a724c6456401c80370052574c8d04037806e486c05382b7008648e2014c075014e00dc17f802922b2048401c92631b4a014c921825d02b2003a029c075014e00dc17f89312711010e2c38002806f00a45eb80030506499c014906d22b200e405392632f0248e447b88bf095a003c0358bf88053019491c4003a472018c0018ba724b1000e0178fe300a6018c0019263093a490c234818d23421a4402c82950086499c33890e9006e3cf40a5875d0ab202e42c6802909ce22540098c990e1e22ac4df895713062cf4b84971910a21f4c40583f08053014c031804324ce1d740178fe321d2021c0e581c70006498c24e9243031a468402c8671027a00dc79e809d005222ac4df807f167a5c243e9809b014202ac8368355238d026e079869100b20a541e9826313b22454c7a8f2714aa0c1ca2940298eba19c444b89790052268c42886d3098a13842de84df2491021e0178fe300a6018c0019263093a490c234818d2342016414a804324ce19c400090e9006e5bb44558897273225e44d1968f2eb213841eb80870f82027404d92590eba15644288029098e14e4924409b805e3f8c24e924308d2014c031800324c606348d0829500b243a401b80012dda22ac9cc975907ae021c3e088972d1e06bcbed89a301fe010c93386710d6a1c2449094890f9e14b4a008591032e264418281ee810f052c0a492592802483a031c02f22b212cc090926321d23f8c01b894b095a23bc47b88f1001a225c45989c12e320422029c063243648e402984b324c5014e02990e9005e3f8c0e68037093a490cb7688b5139202a419f926680c743a40178fe3243607348ac806324c60b9c921849d2471018e0178fe321d2073400292672cda016c2549242805f12d491c401d8b5a50ca003c063010e222477087fb29c200bc00e8d51000e00bc04d80012b56051204dc00717ad021e00e8ee1015e00743a7802f1aa2021c2938da0810f00bc6d281470e9e142c58d8891135653840ee81bf01fa4e1c128405d81ca384c3d386190362498200ecee1000e007402e957d0056119425082b9010e12b404d408781ca3b840039063030a021c141822b2469026e04f805080c712ccbbf400780c612e4770800700c501a63b984051629018e54c802f0cca3b8403280631ae900be770802f2a6603dc04d86cd317e01a454c83550096528c157957d03ea039c05180b30886149c06e827d23ba0402034ce8501ee00bc04d95330d9a149c251957d0362) (q (ReplayFast.packedGroup 6 0x39d43e680630be2086c2a98033007a1e9c30c80510faa2e449ab4051807a39d413d98a91cf500f673a827b00c600c42f8991f135227d446280cb0efa086c2a9803c8067018c73a827b006217c4c8f89a913ea1ecc1eb855310fe464c85a83ff0efa1e0c0198d7f1e2e2cda026c6b7158e2b24ae74031a8ae00c2025c04b06b500a600780288077058c39381112bd22bb45a887ac80471cf4026400f895612d425f800f0046078c02882ef01ca48b491c92372e26272447c8053007600dc8a840538f2a0024154915080a3014448480310045014648481e300460144157804880a3078c04c80231212003c25f804914be0be2024c00901f500ce44397f312123552011c4bb00a1003e25d8051095612d425f800f121207c40728022801f039425584b5097e003c043802385de00240199239245a0e7c8a89779246d003e04884ab0976003c0fa82590045003e139947903850026007832b01d6002400180530656026c2668096801f2f5c02c800f0092055483d400f80b20cacc16800e80b3016402f800117e2089c5f9405f8012000c029832b01350166004800300b20cf402f8065044e04d202cc05f0012016202fc0090006017c049849d20f5017e00480030142027c02f80a706a6028c7c440a780be067c051c4b520f5017e0048003014e017c33782330146295a053c00900062f8c33782330e660034051c4ad20f5028600481a106a6409a04fc4b320f5024e004906506a64882045c42305f9019e25f800f8972003a024c009065604f40244061824601ea029d4f5065601840758009095a418c029832b29ea0432029d4f5065603ac0294061a8ae002400694f5065603ac018805380a62f5a020d4f5050600143d382af0302023417f4025813a04142898dca803f007c001800d004a001a00fc019003e0bfa014c0191211007e0208003003e0064014809d243e0cf48e0947904a900a6001800d004b1ccc91b4019801600640208fd48033009400580030cde00343998001000e0b940148061003e05548cd809d2f520b1486e986711f648ec32889bf06be2484bf891c10606006412b402980060034399800705ca01048cd81b320c500960058041246d002e012800b22a100960058003006e0094045802900060034399879507fe0aa447889c11faa3cc403386412e2221d4346868b243e20a44188182811748dc005c00d0016003404f849d000601940508fe11f123ed420f8fd71fca06dc008849b01163e8c7ec855901263f72050c065001a027c24e80a1006e40ec8ab8123014502865948065001a028481d906b20ca013457096d08143003409180a122ae028e026807a814300340918b2900060d440ed924124ca439c02d899d27e623dc45f96d302e20a42045cfa31fbe3ed40458f88800f001c6d1409d800e380204dc007065d025e00384948123001c1254087800e090203ec0071c9501ee00380c080e3001c71b406b800e2cc2034c007165d018e0038e7680c3007c09e4049896a012415182ff00c2018c032906a80c712b44f9814680c3001c02482a305fe368c0bd804d8e66000a024c041095a003402480030e6612d403b4049a2ae0106a51809f02f50066348939903aa5d641179232802f010400c8049325e005c3cf88870e4204e4422881700d1012e00f8356802f001c020801728ae038c0258e61110e3efc026825b00c215dcc6380cf1dda0a32030c01f008216cc094992f084e01340308887108a2044390839b06ae0b6431f8119239d0186443884510263e0400f98ac8097205430088c2808353d415a801f8082007c0298d74803f515c003804b003e010407282b329ea028c07380b100c600341258061276d018e003804b29ea028c07380b1012e0a34030c80d03d501060728041055e0d54025805900c2070c07391dd016603d4c68881a80c3001c0aa801f00820abc02c945700c201941aa8f1708fe4e1c143808510e621942d1806304be01ac1464063800e515c73a850b012e543403184f30ac62d9c73b8b4101be01cc7114063800e142ca2b809709461784061850901e22acc031807c80d7092405a937680c7000c41a92350aee0662030c00d00820abc00f80070b5e096a020c0e5008101560038096808301940aa90dd00aa48ec02580410006015402c883100d60cac1aa801f090a036c05b806100c65ca2035c0011afd018e8e0922f000620c433a85bd12bd018600180610db64702030c1550b120fd491d80610006154c33a92351faa08b437f89d313aa233c4a3817508a607342148a0124290166032921e8083015400f835502aa04e4581865128c6030c6bf85af07ea158c305804107ea000c00f83550656180c90f940f10622c22020c007048e010202ac055003e012c0e48ac30d06154c1aa815501ce07d4051809d016202cc07294570e46117422f826710c621841fc81b527d62a9c30a924721ca482c90c8fdf233e11ac5db405580962b0ca3c401f81ca016400f8053800264ba00fc05300b204a4a7a94570d06012c3d48ac10eda007c308815500a61a0c0db805902521ea43b68054803f53d400f80e680b3515c029804b00b2018c035861300e259fc23f87a680e31a0c0008ee503ae1172035c05900a6018ca2b86830476183c75281f880c7014c0db815529461a0c031405980a606f40db94570d060d5402581550656) (ReplayFast.packedGroup 6 0x6c0068d648017004400580091b9d00466b298450035002e077801b001613346b2400b8056006c0058d65051658e2005c01b0502002c0088513006638ca009c44b00290046034806b011201c2005cd650a8a0044005807d2a963732005c0090c5a00940058c8c8023105c15798e51bae2184b1c8265193a11041d0808d051e0bfa006c417055e4e145ed820b024e045410e400b808e371a001c0e5001600741fa8003003a208c00c8013009e003c03383cb0d0615fca1c94571e2a5f9cc82819d03120bf402a87eb004e00841c7806f0ed1000e00e801302aa003c008800b001a000c011807b1c5220d4233401d8026191c0098155001e004400e800d004607cc03d401d8032004c02784a3003e00a400e94792b5d0076009804f02b609842b4806d001600240ef81e7003a03542ea8217040a012c1114029a8ae015200fc00f1faa128c9168003002200642518bcb003e1cb428592150022016c3478bcb0026055400180091e62418c9198035005226fc4e389c3112e22cc4e797610912020403f86ff277a03e40d581cf0c96045a014c01117960064009975701521f3491d83cb2df615fca1c80412fce62cc9e1401f8012190c4e689c12e1248b200cc00b00320a0c1fa4019a8ae004c08e82830016003c0338019095a15541ff81ed02d206dc04285b10b46007c76a8edb2cd63b1a00fc2831095004e007801f0022019c00482ff000e008c0068013095a128c91692150d1e3f54bc080390c4e0884477811b0f9a071444b923b00521222009c067003e0bfc00880070046004c00640298b162424209401f80ce00dc0078019002712b48a84011801e019c00984ad246d002e033800b0c7200a2005c0670016003c0aa80110032003400f802f0106418a017c00f005e020c7ea402f8046018200fc011001e004e0338019010648da008c5790016528c03392370af2002ca518bcb034e0554027800f0006128c00880550ba213d427b80d51faa418c017921f006a254406991c1017a084c01d823f07b6023a008c00b02aa003c0018011245e3f54831922d0db202941b7401196562f2c2bc800b034e0554007800300123cc49178fd520c648b490386d9006a0294347805b09d613b414c8011116e272cbb896af27be1bfc08f821b0e62208c30985bd25c22584453801311d2053c0a687650ec60ff2008c29900b61a3c44b88ed05765a3c3ab92330b161ae2005c00f001612b428680428017003c033800b001a01dc01191570022019400f40018002006a00ac1fb10ee144c2f98014807b003c17f4033aa2e269c4f488df134a24e42f98807089610dc1b5946903a2006ea2b80df1aea006c01e4015802a05ac4714031870a1c2c48a89df13fe1d1c16386ab001e0bf200dcf17010a00c473a989b134a507c00d8e2300c600c473a838528a60a5c5a180728037006c2f0803328f253d406b8a46806717845a980c92f6d006e6ba89671ca200fc00d8d7f02524ec4c97401b807e03b4674803f006654e473a806306be006c0188d732896269c4f488df134a24e4140887f100e08d441e836b152a10dc22593fb28d2031c0a49827072a243448588cf13ae05dc3c3804d809a524201fce7500c6512c4d389e911be26a449789a50502006c02c80511e2e00fc02e4015a896269c46f8281002a05bc1b5403f85a600cc0188e750f665244534803f050e51e49c3804b07fe4d8c9c083732cca038c0dd8cba807f018c018801b0f9a2c94019953908720b541af8e751c9e014c5738887325e04c417282ed062a093c01f91ce80a724e443f8235100e10dc41e83e108962a5437994690ebe050a028c0591cea018ca2589a500a6006c028805d80ba39e2028c459006239d43d9949100a1016600d805900bb16c40db4059858e116473a8063289626941af801b006239e43d9804d00a2014e21081d880a300ccaf49539003639d4031887f196a333465c870907c20f14661880f0736318465e404d8f661164a2589a713d226a44fa892f11aa269443f84012faa5604c96823923721d7c0a480790d5e5f6c4818901119e275c49381790f120e64101883c806700246ea401b803639d402680d9050200ccbc895671cf23484b3783ff081e3112019c01b009a33a4019803d88fe39e2019ce7500360134638803d00c60364a2589a913ea00cc682803119d2259c6888e4f0cc6100406582c71a421df4390839a809b53d40288ea528f239e41ff804d1cea0a0473d98a91aea259c728404d9cea3a940268e7880a300cc73a81031c560a046af847f28f239e41ff840d3152387a01ec01b0aa600aca7a8d3a8067006c73a80330bc2178c01e88c3102a53d468d403d8066154c69d4033803639d4031887f0062002499889ab13b600cc67e81132bf653d404d403380c600c473a9331134a507c00d8033007a0362019c063006200cc73c8e7526622694a0f804d007b00f4a29404d850e4f9c09f815128f2513c13f83ff081a05f4c54815c8067006c06f80630e16116c73a887f00620a04a258385015a26a44d2979f162e01d4497941f0d5619bca2989ff0db60b1c3488033011633a2019c7cd27ce593423f897707fe31e4026817f1ae1006e0198e792f22006c01980c48037086c2a98e750be218640cd80e50036439201ec301009500ce01e80331ca24f346ba403d8f9a086c2a9805c8067))) (q (ReplayFast.packedGroup 4 0x4a002c0090009004e00480030be601340238037006a004a00ec0110002170a00dc009004e2a5401940118022007400d4029890200340108042802b00240018039007600f40148015007d000e0048002805700b4019802b008d000e001809c8093000c67e40478006378a022c0031c2d010e0018dee8083000c70e403f8006328a01ec0031bed00ee0018b128073000c588403780062be201ac00315e900ce0018c928063000c652402f800637aa016c0031be500a60018e14804f000c64f40178006382a007c003012900166ff8003801e00140018027002d003e007804b0022005c02b8028802f004400b401b807a001a008c0110035007600e801a80170114005402b808e006a014d3850035009e10e801a804b0764005402380160c7400d402192ce002a00fc2d50015004620b8010803b000c0664017acde001a008c419000f00440039479080a006a003c0070055004600880071d4a00aa008c01b2cae02146d29457010e011c6c040078022369c042945703ca001c0438da1028e2b5456c951703223544019829b003a3642008c01b29ea0044a2b88870372005c6aa802d325d00760d6800a8033003c00c8049055e006a00cc2ff096607ca008c0091aa100362898a830061002ea2b8d6508fe38e46b2800b082e006a005c00b28f2) (q (ReplayFast.packedGroup 2 0xc004801d00220004c978005008a00c4020887f0a2600a2002c009003a004400094790092117413280050042002c012830104aa007c00c802300360034009802b152a005a006c009002a112c01e4005800600440008877001a001200bc009005e289c00b40138012000c008800128f201242a980050a26) (ReplayFast.packedGroup 0 0x28ae002400793e7000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37691 : (runProg 6 (evenMask 217) (s37691,get4 s37691 0) p37691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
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
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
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
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h34 h38 h88 h94 h96 h100 h102 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s37691 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3125 63),(R Z6838 u94 94),(R u1 Z3 1)⟩,⟨(R u15 Z632 15),Z3873,(R Z7486 u118 118),(R u15 Z632 15)⟩,⟨Z1404,(R (R (R Z4775 u20 20) u38 38) u102 102),Z1404,Z1404⟩,⟨Z2380,(R (R Z5387 u38 38) u102 102),Z2380,Z2380⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R u127 Z3291 127),(R Z6984 u94 94),(R (R Z165 u20 20) u36 36)⟩,⟨(R u15 Z767 15),Z4108,(R Z7594 u34 34),(R u15 Z767 15)⟩,⟨Z1783,(R Z4930 u20 20),Z1783,Z1783⟩,⟨(R u113 Z2575 113),(R Z5568 u26 26),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3503,(R Z7120 u94 94),(R u79 Z328 79)⟩,⟨Z1023,(R (R Z4278 u38 38) u102 102),(R Z7738 u34 34),Z1023⟩,⟨Z2024,Z5086,Z2024,Z2024⟩,⟨(R Z2779 u38 38),(R Z5975 u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z491,Z3704,Z7272,Z491⟩,⟨Z1185,Z4504,Z1185,Z1185⟩,⟨Z2179,(R (R (R Z5238 u20 20) u38 38) u102 102),Z2179,Z2179⟩,⟨Z2976,Z6707,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u127 Z3166 127),(R Z6883 u118 118),(R u65 Z25 65)⟩,⟨Z679,Z3950,(R (R Z7513 u88 88) u94 94),Z679⟩,⟨(R u96 Z1437 96),Z4800,(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5419 u26 26),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3323,Z7006,(R u1 Z199 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4142,(R Z7632 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1848 100),Z4949,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2633 113),Z5701,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z365,Z3553,Z7141,Z365⟩,⟨Z1070,Z4320,(R Z7763 u34 34),Z1070⟩,⟨(R u100 Z2062 100),(R Z5114 u26 26),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u127 Z2847 127),(R Z6163 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z511,Z3746,(R (R Z7318 u88 88) u118 118),Z511⟩,⟨Z1267,(R (R Z4620 u38 38) u102 102),Z1267,Z1267⟩,⟨(R u108 Z2269 108),(R (R (R Z5281 u20 20) u38 38) u102 102),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3011,Z6733,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3215,Z6908,(R u65 Z62 65)⟩,⟨Z712,Z4000,(R Z7536 u88 88),Z712⟩,⟨(R (R Z1496 u94 94) u95 95),Z4832,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2509 49),Z5484,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z244,Z3380,Z7049,Z244⟩,⟨Z913,(R Z4192 u20 20),(R (R Z7690 u34 34) u94 94),Z913⟩,⟨(R u100 Z1867 100),(R Z4976 u26 26),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 Z2683 100),(R (R Z5803 u38 38) u102 102),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R Z404 u88 88),Z3601,(R Z7172 u118 118),(R Z404 u88 88)⟩,⟨Z1087,(R (R (R Z4385 u26 26) u38 38) u102 102),Z7822,Z1087⟩,⟨Z2116,Z5178,Z2116,Z2116⟩,⟨Z2881,(R Z6399 u88 88),Z2881,Z2881⟩⟩,⟨⟨(R u79 Z557 79),Z3794,(R (R Z7401 u34 34) u88 88),(R u79 Z557 79)⟩,⟨Z1323,Z4716,Z1323,Z1323⟩,⟨Z2302,(R Z5311 u20 20),Z2302,Z2302⟩,⟨(R u127 Z3056 127),Z6763,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 Z3248 127),(R (R Z6948 u88 88) u94 94),(R u65 Z115 65)⟩,⟨(R u15 Z737 15),Z4062,(R Z7563 u88 88),(R u15 Z737 15)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z4882,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2534 113),(R Z5524 u26 26),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z287,Z3456,(R Z7087 u88 88),Z287⟩,⟨Z967,(R Z4236 u20 20),(R Z7715 u94 94),Z967⟩,⟨Z1977,Z5047,Z1977,Z1977⟩,⟨(R u49 Z2719 49),Z5823,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3670,(R Z7236 u118 118),(R u65 Z449 65)⟩,⟨Z1130,(R Z4420 u26 26),Z1130,Z1130⟩,⟨(R (R Z2162 u34 34) u44 44),(R Z5209 u20 20),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R u49 Z2926 49),(R (R Z6563 u34 34) u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u108 Z601 108),Z3832,(R Z7445 u34 34),(R u108 Z601 108)⟩,⟨Z1356,(R Z4751 u20 20),Z1356,Z1356⟩,⟨Z2348,(R Z5339 u26 26),Z2348,Z2348⟩,⟨(R Z3097 u44 44),(R Z6803 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3137 63),(R (R Z6846 u34 34) u118 118),(R u1 Z7 1)⟩,⟨(R u79 Z646 79),Z3880,(R Z7494 u88 88),(R u79 Z646 79)⟩,⟨Z1423,(R Z4782 u20 20),Z1423,Z1423⟩,⟨Z2387,Z5395,Z2387,Z2387⟩⟩,⟨⟨Z173,(R u127 Z3295 127),(R Z6989 u94 94),Z173⟩,⟨(R u79 Z788 79),Z4120,Z7604,(R u79 Z788 79)⟩,⟨(R Z1789 u36 36),(R Z4935 u20 20),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2594,(R Z5583 u26 26),Z2594,Z2594⟩⟩,⟨⟨(R u79 Z340 79),Z3521,(R Z7125 u94 94),(R u79 Z340 79)⟩,⟨Z1044,Z4292,(R Z7745 u34 34),Z1044⟩,⟨Z2029,(R (R Z5093 u38 38) u102 102),Z2029,Z2029⟩,⟨(R u63 Z2814 63),(R Z6023 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z497,Z3715,Z7277,Z497⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z4592 u38 38) u102 102),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2187,(R Z5243 u20 20),Z2187,Z2187⟩,⟨(R Z2990 u26 26),(R Z6717 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3186,Z6888,(R u65 Z29 65)⟩,⟨Z688,Z3980,(R (R (R Z7520 u88 88) u94 94) u118 118),Z688⟩,⟨Z1447,Z4811,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5428 u26 26),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u1 Z207 1),Z3327,Z7019,(R u1 Z207 1)⟩,⟨(R Z887 u20 20),Z4160,(R Z7642 u94 94),(R Z887 u20 20)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z4953,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2645,(R (R Z5791 u38 38) u102 102),Z2645,Z2645⟩⟩,⟨⟨Z372,Z3560,Z7146,Z372⟩,⟨Z1075,Z4340,(R Z7767 u34 34),Z1075⟩,⟨(R u100 Z2074 100),(R (R Z5157 u38 38) u102 102),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2855,Z6223,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z518 15),Z3760,(R Z7349 u94 94),(R u15 Z518 15)⟩,⟨Z1274,Z4637,Z1274,Z1274⟩,⟨(R u108 Z2275 108),(R Z5289 u20 20),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3015,(R Z6738 u34 34),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3227 u94 94) u118 118),(R Z6915 u118 118),(R u65 Z66 65)⟩,⟨(R Z720 u94 94),Z4004,(R (R Z7544 u88 88) u118 118),(R Z720 u94 94)⟩,⟨Z1509,Z4841,Z1509,Z1509⟩,⟨(R u49 Z2518 49),Z5505,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z261,Z3413,(R Z7058 u34 34),Z261⟩,⟨Z934,(R (R Z4199 u20 20) u26 26),(R (R (R Z7695 u34 34) u94 94) u118 118),Z934⟩,⟨Z1887,(R (R Z4993 u38 38) u102 102),Z1887,Z1887⟩,⟨(R u100 Z2690 100),(R (R Z5807 u38 38) u102 102),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u1 Z414 1),Z3613,Z7195,(R u1 Z414 1)⟩,⟨Z1091,(R Z4391 u26 26),(R Z7830 u118 118),Z1091⟩,⟨Z2130,(R Z5193 u20 20),Z2130,Z2130⟩,⟨Z2885,(R (R Z6493 u34 34) u94 94),Z2885,Z2885⟩⟩,⟨⟨Z568,Z3800,(R Z7410 u88 88),Z568⟩,⟨Z1330,Z4726,Z1330,Z1330⟩,⟨Z2319,(R (R Z5318 u38 38) u102 102),Z2319,Z2319⟩,⟨(R u127 Z3063 127),Z6787,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 Z3253 127),(R Z6955 u88 88),(R u65 Z126 65)⟩,⟨(R u79 Z744 79),(R Z4067 u26 26),Z7577,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4901,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2539 113),(R Z5528 u26 26),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3464,(R (R Z7093 u88 88) u118 118),(R Z296 u102 102)⟩,⟨Z1000,(R Z4248 u20 20),(R (R Z7721 u94 94) u118 118),Z1000⟩,⟨Z1984,(R (R Z5059 u20 20) u26 26),Z1984,Z1984⟩,⟨(R u113 Z2744 113),Z5843,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z459,Z3686,(R Z7241 u94 94),Z459⟩,⟨Z1136,Z4440,Z1136,Z1136⟩,⟨(R u108 Z2166 108),(R Z5218 u20 20),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2940 113),Z6587,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z605,Z3847,(R Z7450 u34 34),Z605⟩,⟨Z1369,Z4756,Z1369,Z1369⟩,⟨Z2354,Z5346,Z2354,Z2354⟩,⟨(R u108 Z3107 108),(R Z6808 u34 34),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u127 Z3151 127),(R Z6867 u118 118),(R u1 Z14 1)⟩,⟨(R u79 Z657 79),Z3884,(R Z7500 u88 88),(R u79 Z657 79)⟩,⟨(R u96 Z1427 96),Z4786,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2396 u102 102),Z5410,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨Z179,(R u127 (R u96 Z3299 96) 127),(R Z6993 u34 34),Z179⟩,⟨(R u96 (R u79 Z794 79) 96),Z4130,Z7617,(R u96 (R u79 Z794 79) 96)⟩,⟨(R u100 Z1798 100),Z4939,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2598 49),(R (R Z5622 u38 38) u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3536,(R Z7130 u34 34),(R u79 Z346 79)⟩,⟨Z1051,Z4305,(R Z7750 u34 34),Z1051⟩,⟨Z2040,(R Z5102 u26 26),Z2040,Z2040⟩,⟨(R u63 Z2823 63),(R Z6061 u34 34),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z502,Z3721,(R Z7290 u118 118),Z502⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z4606 u38 38) u102 102),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R Z2212 u44 44),(R (R (R Z5249 u20 20) u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2998,Z6723,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3195,Z6894,(R u65 Z34 65)⟩,⟨Z693,(R Z3984 u20 20),(R (R Z7524 u34 34) u88 88),Z693⟩,⟨Z1455,(R (R (R Z4817 u26 26) u38 38) u102 102),Z1455,Z1455⟩,⟨(R Z2476 u44 44),Z5440,(R Z2476 u44 44),(R Z2476 u44 44)⟩⟩,⟨⟨(R u65 Z221 65),Z3355,(R Z7032 u118 118),(R u65 Z221 65)⟩,⟨Z902,Z4176,(R Z7671 u118 118),Z902⟩,⟨(R u100 Z1857 100),Z4963,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2668 u36 36),(R (R Z5795 u38 38) u102 102),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z380,Z3578,Z7155,Z380⟩,⟨Z1079,Z4359,(R Z7780 u118 118),Z1079⟩,⟨Z2095,(R (R Z5161 u38 38) u102 102),Z2095,Z2095⟩,⟨Z2870,(R (R Z6361 u34 34) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z539 79),Z3764,(R Z7359 u34 34),(R u79 Z539 79)⟩,⟨Z1283,Z4676,Z1283,Z1283⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z5299 u20 20),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u63 Z3024 63),(R Z6746 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z3233 63),Z6929,(R u65 Z70 65)⟩,⟨(R u15 Z727 15),Z4028,(R Z7549 u88 88),(R u15 Z727 15)⟩,⟨(R (R Z1522 u26 26) u32 32),(R (R Z4869 u38 38) u102 102),(R (R Z1522 u26 26) u32 32),(R (R Z1522 u26 26) u32 32)⟩,⟨(R u113 Z2526 113),(R (R (R Z5512 u26 26) u38 38) u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3420,(R Z7072 u34 34),(R Z271 u38 38)⟩,⟨Z948,(R Z4204 u20 20),(R Z7699 u94 94),Z948⟩,⟨(R Z1896 u38 38),(R (R Z5024 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2695,(R (R Z5811 u38 38) u102 102),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z424 1),Z3645,(R (R Z7205 u34 34) u88 88),(R u1 Z424 1)⟩,⟨Z1095,(R Z4402 u26 26),(R Z7842 u118 118),Z1095⟩,⟨Z2135,(R (R (R Z5199 u20 20) u38 38) u102 102),Z2135,Z2135⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6535 u34 34),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R Z587 u44 44),Z3814,(R (R Z7434 u34 34) u94 94),(R Z587 u44 44)⟩,⟨(R Z1337 u94 94),Z4733,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2330,(R Z5327 u26 26),Z2330,Z2330⟩,⟨Z3080,Z6792,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u127 (R Z3263 u95 95) 127),(R Z6960 u94 94),(R u65 Z130 65)⟩,⟨(R u79 Z751 79),(R (R Z4085 u38 38) u102 102),(R Z7585 u94 94),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4907 u26 26),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2543 49),(R (R (R Z5552 u26 26) u38 38) u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z300,Z3489,Z7099,Z300⟩,⟨Z1011,(R Z4258 u26 26),(R Z7729 u94 94),Z1011⟩,⟨Z2002,(R Z5066 u20 20),Z2002,Z2002⟩,⟨Z2757,Z5853,Z2757,Z2757⟩⟩,⟨⟨Z472,Z3691,(R (R Z7246 u94 94) u118 118),Z472⟩,⟨Z1155,Z4464,Z1155,Z1155⟩,⟨Z2170,(R (R Z5222 u20 20) u26 26),Z2170,Z2170⟩,⟨(R u113 Z2952 113),(R Z6645 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u108 Z611 108),Z3858,Z7470,(R u108 Z611 108)⟩,⟨Z1376,Z4764,Z1376,Z1376⟩,⟨Z2361,(R (R Z5354 u38 38) u102 102),Z2361,Z2361⟩,⟨Z3112,Z6815,Z3112,Z3112⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3162 127),(R Z6879 u118 118),(R u65 Z21 65)⟩,⟨Z669,(R Z3906 u20 20),(R Z7508 u88 88),Z669⟩,⟨(R u96 Z1432 96),Z4796,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2400 u102 102),Z5415,(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨(R u100 Z187 100),Z3319,(R Z6998 u34 34),(R u100 Z187 100)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4135 u26 26),(R Z7628 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1817,Z4945,Z1817,Z1817⟩,⟨(R u113 Z2622 113),(R (R Z5675 u38 38) u102 102),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z356,Z3546,(R (R Z7135 u34 34) u118 118),Z356⟩,⟨Z1058,(R Z4314 u26 26),(R Z7755 u34 34),Z1058⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5108 u26 26),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2837 127),(R Z6095 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z507,Z3735,(R (R Z7309 u88 88) u94 94),Z507⟩,⟨(R Z1260 u26 26),(R (R Z4611 u38 38) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2219 108),(R (R (R Z5277 u20 20) u38 38) u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3007,Z6728,Z3007,Z3007⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3199,Z6902,(R u1 Z38 1)⟩,⟨Z704,(R Z3993 u26 26),(R (R (R Z7529 u34 34) u88 88) u118 118),Z704⟩,⟨Z1471,(R Z4823 u26 26),Z1471,Z1471⟩,⟨(R u108 Z2491 108),(R (R Z5477 u38 38) u102 102),(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3373,(R Z7039 u88 88),(R u65 Z232 65)⟩,⟨Z906,Z4188,(R Z7685 u118 118),Z906⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z4971 u26 26),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z5799 u38 38) u102 102),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨Z394,Z3589,Z7167,Z394⟩,⟨Z1083,Z4366,Z7799,Z1083⟩,⟨Z2108,Z5166,Z2108,Z2108⟩,⟨Z2875,(R Z6387 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u79 Z550 79),Z3771,Z7380,(R u79 Z550 79)⟩,⟨Z1316,Z4696,Z1316,Z1316⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5307 u20 20),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u63 Z3037 63),(R Z6754 u34 34),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u63 Z3239 63),(R Z6936 u34 34),(R u1 Z91 1)⟩,⟨(R u15 Z733 15),Z4048,(R (R Z7555 u88 88) u118 118),(R u15 Z733 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z4873 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),(R Z5517 u26 26),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z276,Z3439,(R Z7082 u88 88),Z276⟩,⟨Z961,(R (R (R Z4219 u20 20) u38 38) u102 102),(R Z7708 u94 94),Z961⟩,⟨(R Z1919 u102 102),(R (R Z5028 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2706 49),(R (R Z5815 u38 38) u102 102),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3661,(R (R Z7213 u88 88) u118 118),(R u65 Z440 65)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z4410 u26 26),(R Z7852 u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2146,(R Z5205 u20 20),Z2146,Z2146⟩,⟨(R u49 Z2914 49),(R Z6547 u34 34),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z591 u44 44),Z3826,(R Z7440 u94 94),(R Z591 u44 44)⟩,⟨Z1343,(R Z4737 u26 26),Z1343,Z1343⟩,⟨Z2343,(R Z5333 u26 26),Z2343,Z2343⟩,⟨(R Z3092 u44 44),(R Z6798 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩⟩,⟨⟨⟨Z152,(R u63 Z3267 63),Z6975,Z152⟩,⟨(R u15 Z760 15),Z4092,(R Z7589 u34 34),(R u15 Z760 15)⟩,⟨(R u100 Z1753 100),(R (R Z4923 u20 20) u26 26),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2550 49),(R (R (R Z5557 u26 26) u38 38) u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3496,Z7106,(R u15 Z309 15)⟩,⟨(R Z1018 u88 88),Z4263,(R Z7733 u34 34),(R Z1018 u88 88)⟩,⟨Z2015,(R Z5072 u20 20),Z2015,Z2015⟩,⟨Z2775,Z5865,Z2775,Z2775⟩⟩,⟨⟨(R Z484 u26 26),Z3697,(R (R Z7255 u34 34) u118 118),(R Z484 u26 26)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4484,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 Z2175 108),(R (R Z5229 u20 20) u26 26),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u113 Z2958 113),Z6669,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z620 15),Z3863,(R Z7477 u118 118),(R u15 Z620 15)⟩,⟨(R Z1390 u95 95),(R Z4769 u20 20),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2372 u38 38),(R (R Z5382 u38 38) u102 102),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u108 Z3116 108),(R Z6832 u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3126 63),(R Z6840 u34 34),(R u1 Z4 1)⟩,⟨(R u15 Z634 15),Z3874,(R Z7488 u118 118),(R u15 Z634 15)⟩,⟨(R (R (R Z1415 u20 20) u26 26) u32 32),(R Z4776 u20 20),(R (R (R Z1415 u20 20) u26 26) u32 32),(R (R (R Z1415 u20 20) u26 26) u32 32)⟩,⟨Z2381,(R (R Z5388 u38 38) u102 102),Z2381,Z2381⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R u127 Z3292 127),(R Z6985 u94 94),(R (R Z166 u20 20) u36 36)⟩,⟨(R u79 Z785 79),Z4112,(R (R Z7595 u34 34) u118 118),(R u79 Z785 79)⟩,⟨(R Z1786 u36 36),(R Z4932 u20 20),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2576 113),(R Z5571 u26 26),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3505,(R Z7121 u94 94),(R u79 Z331 79)⟩,⟨Z1025,(R (R Z4279 u38 38) u102 102),(R (R Z7739 u34 34) u118 118),Z1025⟩,⟨Z2025,Z5087,Z2025,Z2025⟩,⟨Z2806,(R Z5991 u34 34),Z2806,Z2806⟩⟩,⟨⟨Z492,Z3706,Z7274,Z492⟩,⟨Z1186,Z4508,Z1186,Z1186⟩,⟨Z2180,(R Z5239 u20 20),Z2180,Z2180⟩,⟨Z2977,Z6713,Z2977,Z2977⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3177,Z6884,(R u65 Z26 65)⟩,⟨Z682,Z3966,(R (R Z7515 u88 88) u94 94),Z682⟩,⟨(R u96 Z1438 96),(R (R Z4804 u38 38) u102 102),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z5422 u26 26) u38 38) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3324,(R Z7007 u118 118),(R u1 Z200 1)⟩,⟨Z864,Z4144,(R Z7636 u94 94),Z864⟩,⟨(R u108 (R u100 Z1849 100) 108),Z4950,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u113 Z2634 113),Z5704,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z366,Z3555,(R Z7143 u118 118),Z366⟩,⟨Z1071,Z4322,(R (R Z7764 u34 34) u118 118),Z1071⟩,⟨(R u100 Z2063 100),(R (R Z5118 u38 38) u102 102),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z2849 127),(R Z6179 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z512,Z3756,(R Z7322 u34 34),Z512⟩,⟨Z1268,Z4628,Z1268,Z1268⟩,⟨(R u108 (R u100 Z2270 100) 108),(R (R (R Z5282 u20 20) u38 38) u102 102),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3012,(R Z6734 u88 88),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3224 u118 118),Z6910,(R u65 Z63 65)⟩,⟨Z715,Z4001,(R (R Z7537 u88 88) u118 118),Z715⟩,⟨(R (R Z1497 u94 94) u95 95),Z4835,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 Z2510 49),Z5485,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z247,Z3395,Z7050,Z247⟩,⟨Z914,(R Z4194 u20 20),(R (R Z7691 u34 34) u94 94),Z914⟩,⟨Z1871,(R Z4978 u26 26),Z1871,Z1871⟩,⟨Z2684,(R (R Z5804 u38 38) u102 102),Z2684,Z2684⟩⟩,⟨⟨(R Z405 u88 88),Z3602,(R Z7177 u94 94),(R Z405 u88 88)⟩,⟨Z1088,(R (R (R Z4387 u26 26) u38 38) u102 102),Z7827,Z1088⟩,⟨Z2119,Z5183,Z2119,Z2119⟩,⟨Z2882,(R Z6411 u34 34),Z2882,Z2882⟩⟩,⟨⟨Z562,Z3795,(R Z7404 u88 88),Z562⟩,⟨Z1324,Z4718,Z1324,Z1324⟩,⟨Z2313,(R Z5312 u20 20),Z2313,Z2313⟩,⟨(R u127 Z3057 127),(R Z6782 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3249 127),(R (R Z6949 u34 34) u88 88),(R u65 Z116 65)⟩,⟨(R u15 Z741 15),Z4064,(R (R Z7564 u88 88) u118 118),(R u15 Z741 15)⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),Z4888,(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2535 113),(R Z5525 u26 26),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z290,Z3458,(R Z7088 u88 88),Z290⟩,⟨Z969,(R Z4240 u20 20),(R (R Z7716 u94 94) u118 118),Z969⟩,⟨Z1978,Z5051,Z1978,Z1978⟩,⟨(R u113 Z2738 113),Z5826,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3680,(R (R Z7238 u34 34) u94 94),(R u65 Z450 65)⟩,⟨Z1132,Z4422,Z1132,Z1132⟩,⟨(R u108 Z2163 108),(R Z5210 u20 20),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u49 Z2927 49),(R Z6567 u34 34),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z602,Z3842,(R Z7446 u34 34),Z602⟩,⟨Z1363,Z4753,Z1363,Z1363⟩,⟨Z2349,Z5340,Z2349,Z2349⟩,⟨Z3101,(R (R Z6804 u88 88) u118 118),Z3101,Z3101⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3138 63),(R Z6847 u34 34),(R u1 Z8 1)⟩,⟨(R u79 Z647 79),Z3881,(R Z7497 u88 88),(R u79 Z647 79)⟩,⟨Z1424,(R Z4783 u20 20),Z1424,Z1424⟩,⟨Z2390,Z5399,Z2390,Z2390⟩⟩,⟨⟨(R u100 Z174 100),(R u127 Z3296 127),(R (R Z6990 u94 94) u118 118),(R u100 Z174 100)⟩,⟨(R u96 (R u79 Z790 79) 96),(R Z4122 u20 20),Z7611,(R u96 (R u79 Z790 79) 96)⟩,⟨Z1791,(R Z4936 u20 20),Z1791,Z1791⟩,⟨(R u49 Z2595 49),(R Z5585 u26 26),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3522,(R (R Z7126 u94 94) u118 118),(R u79 Z341 79)⟩,⟨Z1045,Z4296,(R (R Z7746 u34 34) u118 118),Z1045⟩,⟨Z2030,Z5094,Z2030,Z2030⟩,⟨(R u63 Z2815 63),Z6025,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z498,Z3716,Z7287,Z498⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z4596 u38 38) u102 102),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2189,(R Z5244 u20 20),Z2189,Z2189⟩,⟨Z2992,(R Z6720 u94 94),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3188,(R Z6890 u94 94),(R u65 Z30 65)⟩,⟨Z689,(R Z3981 u20 20),(R (R Z7521 u88 88) u94 94),Z689⟩,⟨Z1452,Z4812,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5430 u26 26),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3351,(R Z7020 u118 118),(R u1 Z211 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z4164,Z7667,(R (R Z888 u20 20) u26 26)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z4957 u38 38) u102 102),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2647,(R (R Z5792 u38 38) u102 102),Z2647,Z2647⟩⟩,⟨⟨Z375,Z3561,Z7149,Z375⟩,⟨Z1076,Z4348,(R (R Z7768 u34 34) u118 118),Z1076⟩,⟨(R Z2080 u102 102),(R (R Z5158 u38 38) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2859,(R Z6227 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z519 15),Z3761,(R (R Z7351 u94 94) u118 118),(R u15 Z519 15)⟩,⟨Z1277,Z4640,Z1277,Z1277⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5290 u20 20),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3016,Z6741,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3228 u94 94) u118 118),Z6916,(R u65 Z67 65)⟩,⟨(R Z721 u94 94),(R (R Z4015 u38 38) u102 102),(R Z7545 u88 88),(R Z721 u94 94)⟩,⟨Z1510,Z4846,Z1510,Z1510⟩,⟨(R u49 Z2520 49),Z5506,(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨Z268,Z3415,(R Z7068 u88 88),Z268⟩,⟨Z935,(R (R Z4200 u20 20) u26 26),(R (R Z7696 u34 34) u94 94),Z935⟩,⟨Z1891,(R (R Z5021 u38 38) u102 102),Z1891,Z1891⟩,⟨Z2691,(R (R Z5808 u38 38) u102 102),Z2691,Z2691⟩⟩,⟨⟨(R u1 Z415 1),Z3620,Z7198,(R u1 Z415 1)⟩,⟨Z1092,(R Z4392 u26 26),Z7831,Z1092⟩,⟨Z2131,(R (R Z5194 u20 20) u26 26),Z2131,Z2131⟩,⟨(R Z2906 u118 118),(R (R Z6495 u34 34) u94 94),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z576,Z3810,(R Z7413 u34 34),Z576⟩,⟨Z1334,Z4728,Z1334,Z1334⟩,⟨Z2326,Z5323,Z2326,Z2326⟩,⟨Z3068,Z6789,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 Z3254 127),(R Z6956 u88 88),(R u65 Z127 65)⟩,⟨(R u79 Z746 79),(R Z4068 u26 26),(R (R Z7578 u34 34) u94 94),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4902,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2540 113),(R Z5529 u26 26),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3465,(R Z7094 u88 88),(R Z297 u102 102)⟩,⟨Z1004,(R Z4251 u20 20),(R Z7722 u94 94),Z1004⟩,⟨Z1989,(R Z5060 u20 20),Z1989,Z1989⟩,⟨(R u113 Z2745 113),Z5846,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z460,Z3688,(R Z7242 u94 94),Z460⟩,⟨Z1148,Z4448,Z1148,Z1148⟩,⟨Z2167,(R Z5219 u20 20),Z2167,Z2167⟩,⟨(R u113 Z2943 113),Z6591,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u108 Z606 108),Z3848,(R (R Z7451 u34 34) u118 118),(R u108 Z606 108)⟩,⟨Z1370,(R (R Z4759 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2355,Z5348,Z2355,Z2355⟩,⟨(R u108 Z3109 108),Z6811,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3152 127),Z6868,(R u1 Z18 1)⟩,⟨(R u79 Z658 79),Z3885,(R (R Z7501 u88 88) u94 94),(R u79 Z658 79)⟩,⟨Z1428,(R (R Z4790 u38 38) u102 102),Z1428,Z1428⟩,⟨Z2397,Z5412,Z2397,Z2397⟩⟩,⟨⟨(R u100 Z183 100),(R u127 (R u96 Z3300 96) 127),(R Z6994 u34 34),(R u100 Z183 100)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4132,Z7620,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1799 100),Z4940,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2608 49),Z5634,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z349,Z3540,(R Z7131 u34 34),Z349⟩,⟨Z1052,Z4307,(R Z7751 u34 34),Z1052⟩,⟨Z2050,(R Z5103 u26 26),Z2050,Z2050⟩,⟨(R u63 Z2824 63),(R Z6063 u34 34),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z503,Z3722,Z7291,Z503⟩,⟨Z1235,(R (R Z4608 u38 38) u102 102),Z1235,Z1235⟩,⟨(R Z2214 u44 44),(R Z5251 u20 20),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3001,Z6724,Z3001,Z3001⟩⟩⟩,⟨⟨⟨Z35,Z3196,Z6897,Z35⟩,⟨Z694,Z3986,(R (R Z7525 u34 34) u88 88),Z694⟩,⟨Z1464,(R Z4818 u26 26),Z1464,Z1464⟩,⟨(R Z2477 u44 44),(R (R Z5445 u38 38) u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨(R u65 Z225 65),Z3357,(R Z7034 u118 118),(R u65 Z225 65)⟩,⟨Z903,Z4178,Z7672,Z903⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z4966 u26 26),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R Z2669 u20 20),(R (R Z5796 u38 38) u102 102),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z383,Z3579,(R Z7156 u118 118),Z383⟩,⟨Z1080,Z4360,Z7781,Z1080⟩,⟨Z2096,(R (R Z5162 u38 38) u102 102),Z2096,Z2096⟩,⟨Z2871,(R (R Z6363 u34 34) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z543 79),Z3765,(R (R Z7360 u34 34) u118 118),(R u79 Z543 79)⟩,⟨Z1285,Z4684,Z1285,Z1285⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z5301 u20 20),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u63 Z3025 63),Z6747,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u63 Z3234 63),(R Z6932 u88 88),(R u65 Z71 65)⟩,⟨(R u15 Z730 15),Z4040,(R (R Z7550 u88 88) u118 118),(R u15 Z730 15)⟩,⟨(R Z1525 u26 26),(R (R Z4870 u38 38) u102 102),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2527 113),(R Z5513 u26 26),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3432,Z7074,(R Z272 u38 38)⟩,⟨Z949,(R Z4208 u20 20),(R Z7701 u94 94),Z949⟩,⟨Z1911,(R (R Z5025 u38 38) u102 102),Z1911,Z1911⟩,⟨Z2700,(R (R Z5812 u38 38) u102 102),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z426 1),Z3647,(R Z7208 u88 88),(R u1 Z426 1)⟩,⟨Z1096,(R Z4406 u26 26),(R Z7849 u118 118),Z1096⟩,⟨Z2136,(R Z5200 u20 20),Z2136,Z2136⟩,⟨(R Z2910 u88 88),(R Z6537 u34 34),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z588 u44 44),Z3816,(R Z7435 u94 94),(R Z588 u44 44)⟩,⟨(R Z1339 u94 94),(R Z4734 u20 20),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2338,(R Z5328 u26 26),Z2338,Z2338⟩,⟨Z3082,(R (R Z6795 u88 88) u94 94),Z3082,Z3082⟩⟩⟩,⟨⟨⟨Z139,Z3264,(R Z6961 u34 34),Z139⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z4086 u38 38) u102 102),(R (R Z7586 u94 94) u118 118),(R (R u79 Z757 79) u95 95)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4912 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2545 49),(R (R (R Z5554 u26 26) u38 38) u102 102),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3491,Z7100,(R u15 Z302 15)⟩,⟨Z1012,(R Z4260 u26 26),(R (R Z7730 u94 94) u118 118),Z1012⟩,⟨Z2004,(R Z5069 u20 20),Z2004,Z2004⟩,⟨Z2764,Z5855,Z2764,Z2764⟩⟩,⟨⟨(R Z480 u26 26),Z3692,(R Z7251 u34 34),(R Z480 u26 26)⟩,⟨Z1167,Z4466,Z1167,Z1167⟩,⟨Z2172,(R (R Z5223 u20 20) u26 26),Z2172,Z2172⟩,⟨(R u113 Z2953 113),(R Z6647 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z612,Z3859,Z7471,Z612⟩,⟨Z1381,Z4765,Z1381,Z1381⟩,⟨Z2364,Z5359,Z2364,Z2364⟩,⟨(R u108 Z3113 108),(R Z6816 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3163 127),Z6880,(R u65 Z22 65)⟩,⟨Z671,Z3914,(R (R Z7510 u88 88) u118 118),Z671⟩,⟨(R u96 Z1433 96),Z4797,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2401,Z5416,Z2401,Z2401⟩⟩,⟨⟨Z188,Z3320,(R (R Z6999 u34 34) u118 118),Z188⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4136 u26 26),Z7629,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1845 100),Z4946,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2623 113),(R (R Z5677 u38 38) u102 102),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z357,Z3547,(R Z7136 u34 34),Z357⟩,⟨Z1063,(R Z4315 u26 26),(R Z7756 u34 34),Z1063⟩,⟨(R Z2055 u36 36),(R Z5110 u26 26),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z2840 127),(R Z6125 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z508,Z3737,(R (R Z7310 u34 34) u88 88),Z508⟩,⟨Z1262,(R (R Z4612 u38 38) u102 102),Z1262,Z1262⟩,⟨(R u108 Z2223 108),(R (R (R Z5278 u20 20) u38 38) u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3008,(R Z6729 u118 118),Z3008,Z3008⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3200,(R Z6903 u88 88),(R u1 Z40 1)⟩,⟨Z706,(R Z3994 u26 26),(R (R Z7530 u34 34) u88 88),Z706⟩,⟨Z1490,(R Z4825 u26 26),Z1490,Z1490⟩,⟨(R u108 Z2492 108),(R (R Z5478 u38 38) u102 102),(R u108 Z2492 108),(R u108 Z2492 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3375,(R Z7042 u94 94),(R u65 Z233 65)⟩,⟨Z908,(R Z4189 u20 20),(R Z7687 u118 118),Z908⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z4973 u26 26),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z5800 u38 38) u102 102),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R Z400 u88 88),Z3595,(R Z7168 u118 118),(R Z400 u88 88)⟩,⟨Z1084,(R Z4372 u26 26),Z7800,Z1084⟩,⟨Z2109,Z5173,Z2109,Z2109⟩,⟨Z2877,(R Z6391 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u79 Z551 79),Z3773,(R Z7381 u118 118),(R u79 Z551 79)⟩,⟨Z1317,Z4706,Z1317,Z1317⟩,⟨(R u108 Z2291 108),(R Z5308 u20 20),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u127 Z3049 127),Z6757,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u63 Z3242 63),Z6943,(R u1 Z92 1)⟩,⟨(R u15 Z734 15),Z4052,(R Z7556 u88 88),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z4874 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),(R Z5518 u26 26),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z281,Z3449,(R (R Z7084 u88 88) u94 94),Z281⟩,⟨Z964,(R (R (R Z4220 u20 20) u38 38) u102 102),(R (R Z7710 u94 94) u118 118),Z964⟩,⟨(R Z1920 u102 102),Z5030,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2707 49),(R (R Z5816 u38 38) u102 102),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3663,(R Z7225 u118 118),(R u65 Z441 65)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z4411 u26 26),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2155,(R Z5206 u20 20),Z2155,Z2155⟩,⟨(R u49 Z2917 49),(R Z6555 u34 34),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z593,Z3829,(R Z7441 u94 94),Z593⟩,⟨Z1349,Z4738,Z1349,Z1349⟩,⟨Z2344,(R Z5334 u26 26),Z2344,Z2344⟩,⟨(R Z3094 u44 44),(R Z6799 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u63 Z3269 63),(R Z6980 u118 118),(R Z162 u20 20)⟩,⟨(R u15 Z762 15),Z4098,(R Z7590 u34 34),(R u15 Z762 15)⟩,⟨(R Z1763 u102 102),(R Z4924 u20 20),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2569 113),(R (R (R Z5558 u26 26) u38 38) u102 102),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3498,Z7111,(R u15 Z315 15)⟩,⟨(R Z1019 u88 88),Z4264,(R Z7734 u34 34),(R Z1019 u88 88)⟩,⟨Z2016,(R Z5074 u26 26),Z2016,Z2016⟩,⟨(R Z2776 u38 38),Z5870,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z485 u26 26),Z3699,(R Z7256 u34 34),(R Z485 u26 26)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4492,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u108 Z2176 108),(R (R Z5231 u20 20) u26 26),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2961,Z6691,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z621 15),Z3864,Z7483,(R u15 Z621 15)⟩,⟨(R Z1392 u95 95),(R (R Z4770 u20 20) u26 26),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2375,(R (R Z5383 u38 38) u102 102),Z2375,Z2375⟩,⟨(R u108 Z3117 108),(R Z6835 u94 94),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3127 63),(R Z6842 u34 34),(R u1 Z5 1)⟩,⟨Z643,Z3875,(R Z7489 u88 88),Z643⟩,⟨(R u96 Z1421 96),(R Z4780 u20 20),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2384,(R (R Z5389 u38 38) u102 102),Z2384,Z2384⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R u127 Z3293 127),(R Z6986 u94 94),(R (R Z167 u20 20) u36 36)⟩,⟨(R u79 Z786 79),Z4116,(R Z7596 u34 34),(R u79 Z786 79)⟩,⟨(R Z1787 u36 36),(R Z4933 u20 20),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2577 113),(R Z5577 u26 26),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3517,(R Z7122 u94 94),(R u79 Z334 79)⟩,⟨Z1037,(R (R Z4280 u38 38) u102 102),(R Z7740 u34 34),Z1037⟩,⟨Z2027,(R Z5088 u26 26),Z2027,Z2027⟩,⟨(R u63 Z2808 63),Z5995,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z495,Z3707,Z7275,Z495⟩,⟨Z1192,Z4510,Z1192,Z1192⟩,⟨Z2181,(R Z5240 u20 20),Z2181,Z2181⟩,⟨(R Z2987 u26 26),Z6714,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3182,Z6886,(R u65 Z27 65)⟩,⟨Z683,Z3976,(R (R Z7518 u88 88) u94 94),Z683⟩,⟨(R u96 Z1439 96),Z4809,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5423 u26 26),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3325,Z7013,(R u1 Z201 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z4154 u38 38) u102 102),(R Z7639 u94 94),(R (R Z885 u20 20) u26 26)⟩,⟨(R u100 Z1850 100),Z4951,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2635 113),(R (R Z5789 u38 38) u102 102),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z369,Z3557,Z7144,Z369⟩,⟨Z1072,Z4324,(R Z7765 u34 34),Z1072⟩,⟨Z2064,(R (R Z5129 u38 38) u102 102),Z2064,Z2064⟩,⟨(R u127 Z2850 127),(R Z6195 u34 34),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z513 15),Z3758,Z7331,(R u15 Z513 15)⟩,⟨Z1271,Z4632,Z1271,Z1271⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R (R Z5283 u20 20) u38 38) u102 102),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3013,Z6735,Z3013,Z3013⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3225 u94 94) u118 118),Z6913,(R u65 Z64 65)⟩,⟨(R Z718 u94 94),Z4002,(R Z7539 u88 88),(R Z718 u94 94)⟩,⟨(R Z1499 u95 95),Z4837,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2514 49),Z5490,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z249,Z3399,(R Z7051 u118 118),Z249⟩,⟨Z915,(R Z4196 u20 20),(R (R Z7693 u34 34) u94 94),Z915⟩,⟨Z1885,(R (R Z4982 u38 38) u102 102),Z1885,Z1885⟩,⟨(R u100 Z2685 100),(R (R Z5805 u38 38) u102 102),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z406,Z3603,(R Z7188 u88 88),Z406⟩,⟨Z1089,(R (R (R Z4388 u26 26) u38 38) u102 102),(R Z7828 u118 118),Z1089⟩,⟨Z2121,Z5186,Z2121,Z2121⟩,⟨Z2883,Z6445,Z2883,Z2883⟩⟩,⟨⟨Z565,Z3797,(R Z7407 u88 88),Z565⟩,⟨Z1328,Z4720,Z1328,Z1328⟩,⟨Z2315,(R Z5313 u26 26),Z2315,Z2315⟩,⟨(R u127 Z3061 127),(R Z6783 u34 34),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 Z3250 127),(R Z6950 u88 88),(R u65 Z117 65)⟩,⟨(R u79 Z742 79),(R Z4065 u26 26),(R Z7565 u88 88),(R u79 Z742 79)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z4897,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2537 113),(R Z5526 u26 26),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z294,Z3460,(R Z7091 u88 88),Z294⟩,⟨Z998,(R Z4242 u20 20),(R Z7717 u94 94),Z998⟩,⟨Z1981,(R Z5057 u20 20),Z1981,Z1981⟩,⟨(R u113 Z2739 113),Z5828,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3683,(R Z7239 u94 94),(R u65 Z452 65)⟩,⟨Z1133,Z4424,Z1133,Z1133⟩,⟨(R u108 Z2164 108),(R (R (R Z5213 u20 20) u38 38) u102 102),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u49 Z2930 49),Z6571,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z603,Z3843,(R Z7447 u34 34),Z603⟩,⟨Z1364,(R Z4754 u26 26),Z1364,Z1364⟩,⟨Z2351,(R (R Z5343 u38 38) u102 102),Z2351,Z2351⟩,⟨(R u108 Z3105 108),(R Z6805 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3139 63),Z6862,(R u1 Z9 1)⟩,⟨(R u79 Z648 79),Z3882,(R Z7498 u88 88),(R u79 Z648 79)⟩,⟨(R u96 Z1425 96),Z4784,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2393,Z5401,Z2393,Z2393⟩⟩,⟨⟨(R u100 Z177 100),(R u127 (R u96 Z3297 96) 127),(R Z6991 u94 94),(R u100 Z177 100)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4123 u20 20),Z7612,(R u96 (R u79 Z792 79) 96)⟩,⟨(R u100 Z1796 100),Z4937,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2596 49),(R (R Z5619 u38 38) u102 102),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3524,(R Z7128 u34 34),(R u79 Z343 79)⟩,⟨Z1046,Z4298,(R Z7747 u34 34),Z1046⟩,⟨Z2038,Z5098,Z2038,Z2038⟩,⟨(R u63 Z2820 63),Z6027,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z499,Z3718,(R Z7288 u118 118),Z499⟩,⟨(R Z1205 u20 20),(R (R Z4600 u38 38) u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2203,(R Z5245 u20 20),Z2203,Z2203⟩,⟨Z2995,(R Z6721 u34 34),Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3190,(R Z6891 u34 34),(R u65 Z31 65)⟩,⟨Z690,(R Z3982 u20 20),(R (R Z7522 u34 34) u88 88),Z690⟩,⟨Z1453,(R Z4813 u26 26),Z1453,Z1453⟩,⟨Z2454,(R (R Z5434 u38 38) u102 102),Z2454,Z2454⟩⟩,⟨⟨(R u1 Z212 1),Z3352,Z7021,(R u1 Z212 1)⟩,⟨(R Z889 u26 26),Z4168,Z7669,(R Z889 u26 26)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z4958,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2652,(R (R Z5793 u38 38) u102 102),Z2652,Z2652⟩⟩,⟨⟨Z377,Z3572,Z7152,Z377⟩,⟨Z1077,Z4352,Z7778,Z1077⟩,⟨Z2083,(R (R Z5159 u38 38) u102 102),Z2083,Z2083⟩,⟨Z2860,(R Z6311 u34 34),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z524 15),Z3762,(R Z7354 u34 34),(R u15 Z524 15)⟩,⟨Z1280,Z4648,Z1280,Z1280⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5294 u20 20),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3017,Z6744,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3229 u94 94) u118 118),(R Z6921 u94 94),(R u65 Z68 65)⟩,⟨(R Z722 u94 94),(R (R Z4016 u38 38) u102 102),(R Z7546 u88 88),(R Z722 u94 94)⟩,⟨Z1520,Z4848,Z1520,Z1520⟩,⟨(R u49 Z2524 49),Z5507,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3417,Z7069,(R Z269 u38 38)⟩,⟨(R Z940 u20 20),(R Z4201 u20 20),(R Z7697 u94 94),(R Z940 u20 20)⟩,⟨(R Z1892 u38 38),(R (R Z5022 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u100 Z2692 100),(R (R Z5809 u38 38) u102 102),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u1 Z420 1),Z3642,(R Z7200 u118 118),(R u1 Z420 1)⟩,⟨Z1093,(R Z4396 u26 26),(R Z7832 u118 118),Z1093⟩,⟨Z2133,(R Z5195 u20 20),Z2133,Z2133⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6499 u94 94),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z579,Z3811,Z7422,Z579⟩,⟨(R Z1335 u94 94),Z4730,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2327,Z5325,Z2327,Z2327⟩,⟨Z3071,Z6790,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 Z3257 127),(R (R Z6957 u88 88) u118 118),(R u65 Z128 65)⟩,⟨(R u79 Z747 79),Z4072,(R Z7581 u94 94),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4904 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2541,(R Z5531 u26 26),Z2541,Z2541⟩⟩,⟨⟨(R Z298 u102 102),Z3467,(R Z7096 u94 94),(R Z298 u102 102)⟩,⟨Z1005,(R Z4252 u20 20),(R Z7727 u94 94),Z1005⟩,⟨Z1990,(R Z5061 u20 20),Z1990,Z1990⟩,⟨(R Z2750 u118 118),Z5848,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z463,Z3689,(R Z7244 u94 94),Z463⟩,⟨Z1153,Z4456,Z1153,Z1153⟩,⟨Z2168,(R Z5220 u20 20),Z2168,Z2168⟩,⟨(R u113 Z2946 113),(R Z6595 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u108 Z607 108),Z3849,(R Z7452 u34 34),(R u108 Z607 108)⟩,⟨Z1371,Z4761,Z1371,Z1371⟩,⟨Z2358,Z5350,Z2358,Z2358⟩,⟨Z3110,Z6812,Z3110,Z3110⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3153 127),Z6873,(R u65 Z19 65)⟩,⟨(R u79 Z659 79),Z3886,(R (R Z7502 u34 34) u88 88),(R u79 Z659 79)⟩,⟨Z1429,Z4791,Z1429,Z1429⟩,⟨(R Z2398 u102 102),Z5413,(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨(R u100 Z185 100),Z3317,(R Z6995 u34 34),(R u100 Z185 100)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4133 u26 26),(R Z7621 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1800 100),(R (R Z4943 u38 38) u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2610 49),Z5643,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z353,Z3542,(R Z7133 u34 34),Z353⟩,⟨Z1053,Z4312,(R (R Z7752 u34 34) u118 118),Z1053⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z5106 u26 26) u38 38) u102 102),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),Z6067,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z504,Z3724,(R Z7292 u118 118),Z504⟩,⟨Z1248,(R (R Z4609 u38 38) u102 102),Z1248,Z1248⟩,⟨(R u108 Z2217 108),(R Z5255 u20 20),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3002,Z6725,Z3002,Z3002⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3197,Z6898,(R u1 Z36 1)⟩,⟨Z695,Z3990,(R (R Z7527 u34 34) u88 88),Z695⟩,⟨Z1466,(R Z4821 u26 26),Z1466,Z1466⟩,⟨Z2478,Z5450,Z2478,Z2478⟩⟩,⟨⟨(R u65 Z226 65),Z3359,Z7035,(R u65 Z226 65)⟩,⟨Z904,Z4180,(R Z7683 u118 118),Z904⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z4967 u26 26),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z5797 u38 38) u102 102),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨Z390,Z3581,Z7157,Z390⟩,⟨Z1081,Z4362,(R Z7792 u118 118),Z1081⟩,⟨Z2104,(R (R Z5163 u38 38) u102 102),Z2104,Z2104⟩,⟨Z2872,(R Z6373 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z544 79),Z3767,Z7363,(R u79 Z544 79)⟩,⟨Z1286,Z4692,Z1286,Z1286⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5302 u20 20),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u63 Z3031 63),(R Z6750 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z3235 63),Z6934,Z88⟩,⟨(R u15 Z731 15),Z4044,(R Z7551 u88 88),(R u15 Z731 15)⟩,⟨(R (R Z1526 u26 26) u32 32),(R (R Z4871 u38 38) u102 102),(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨(R u113 Z2528 113),(R Z5514 u26 26),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3434,Z7075,(R Z273 u38 38)⟩,⟨Z950,(R (R (R Z4217 u20 20) u38 38) u102 102),(R (R Z7703 u94 94) u118 118),Z950⟩,⟨Z1912,(R (R Z5026 u38 38) u102 102),Z1912,Z1912⟩,⟨(R u49 Z2701 49),(R (R Z5813 u38 38) u102 102),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3649,(R Z7211 u88 88),(R u65 Z434 65)⟩,⟨Z1108,(R Z4408 u26 26),Z7850,Z1108⟩,⟨Z2142,(R Z5201 u20 20),Z2142,Z2142⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6539 u34 34),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R Z589 u44 44),Z3817,(R Z7436 u94 94),(R Z589 u44 44)⟩,⟨(R Z1340 u94 94),Z4735,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2339,(R (R (R Z5331 u26 26) u38 38) u102 102),Z2339,Z2339⟩,⟨Z3086,(R (R Z6796 u34 34) u88 88),Z3086,Z3086⟩⟩⟩,⟨⟨⟨Z141,(R u63 Z3265 63),Z6970,Z141⟩,⟨Z758,(R (R Z4087 u38 38) u102 102),(R Z7587 u94 94),Z758⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4921 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),(R (R (R Z5555 u26 26) u38 38) u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3493,Z7101,(R u15 Z305 15)⟩,⟨Z1016,Z4261,(R Z7731 u94 94),Z1016⟩,⟨Z2006,(R Z5070 u20 20),Z2006,Z2006⟩,⟨Z2768,Z5856,Z2768,Z2768⟩⟩,⟨⟨(R Z482 u26 26),Z3694,(R Z7253 u34 34),(R Z482 u26 26)⟩,⟨Z1168,Z4468,Z1168,Z1168⟩,⟨(R u108 Z2173 108),(R (R (R (R Z5226 u20 20) u26 26) u38 38) u102 102),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u113 Z2955 113),Z6663,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z618,Z3860,(R Z7472 u118 118),Z618⟩,⟨(R Z1388 u95 95),Z4767,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2367,Z5360,Z2367,Z2367⟩,⟨(R u108 Z3114 108),Z6817,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3164 127),(R Z6881 u118 118),(R u65 Z23 65)⟩,⟨Z676,Z3926,(R Z7511 u88 88),Z676⟩,⟨Z1434,Z4798,Z1434,Z1434⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5417,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨Z194,Z3321,(R Z7000 u34 34),Z194⟩,⟨(R u113 (R u65 Z853 65) 113),Z4138,(R Z7630 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z4947,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2624 113),(R (R Z5678 u38 38) u102 102),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z359,Z3550,Z7138,Z359⟩,⟨Z1064,(R Z4316 u26 26),(R (R Z7757 u34 34) u118 118),Z1064⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5111 u26 26),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z2841 127),(R Z6131 u34 34),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z509,Z3739,(R Z7313 u88 88),Z509⟩,⟨Z1264,(R (R Z4615 u38 38) u102 102),Z1264,Z1264⟩,⟨Z2229,(R (R (R Z5279 u20 20) u38 38) u102 102),Z2229,Z2229⟩,⟨Z3009,Z6730,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3201,(R Z6906 u94 94),(R u1 Z41 1)⟩,⟨Z708,(R Z3995 u26 26),(R Z7532 u88 88),Z708⟩,⟨(R (R Z1494 u94 94) u95 95),Z4826,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u108 Z2493 108),(R (R Z5479 u38 38) u102 102),(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u65 Z237 65),Z3376,(R Z7043 u34 34),(R u65 Z237 65)⟩,⟨Z911,(R Z4190 u20 20),(R (R Z7688 u34 34) u94 94),Z911⟩,⟨(R u100 Z1863 100),(R Z4974 u26 26),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2678,(R (R Z5801 u38 38) u102 102),Z2678,Z2678⟩⟩,⟨⟨Z401,Z3596,(R Z7170 u118 118),Z401⟩,⟨Z1085,(R Z4374 u26 26),(R Z7817 u118 118),Z1085⟩,⟨Z2110,Z5174,Z2110,Z2110⟩,⟨Z2878,(R (R Z6393 u88 88) u118 118),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z555 79),Z3774,(R Z7399 u88 88),(R u79 Z555 79)⟩,⟨Z1318,Z4708,Z1318,Z1318⟩,⟨Z2295,(R Z5309 u20 20),Z2295,Z2295⟩,⟨(R u127 Z3050 127),Z6761,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u63 Z3245 63),(R Z6944 u118 118),(R u1 Z101 1)⟩,⟨(R u15 Z735 15),(R Z4056 u20 20),(R Z7561 u88 88),(R u15 Z735 15)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R (R Z4875 u38 38) u102 102),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2532 113),(R Z5520 u26 26),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z284,Z3451,(R (R Z7085 u34 34) u88 88),Z284⟩,⟨Z965,(R Z4224 u20 20),(R Z7711 u94 94),Z965⟩,⟨(R Z1922 u102 102),Z5038,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2717 49),Z5817,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3665,Z7226,(R u65 Z446 65)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z4412 u26 26),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R (R Z2157 u34 34) u44 44),(R Z5207 u20 20),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R u49 Z2920 49),(R Z6559 u34 34),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z594,Z3830,(R (R Z7442 u94 94) u118 118),Z594⟩,⟨Z1350,(R (R Z4742 u38 38) u102 102),Z1350,Z1350⟩,⟨Z2345,(R Z5336 u26 26),Z2345,Z2345⟩,⟨(R Z3095 u44 44),(R Z6800 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u63 Z3270 63),(R (R Z6982 u34 34) u94 94),(R Z163 u36 36)⟩,⟨(R u15 Z763 15),Z4100,(R Z7591 u34 34),(R u15 Z763 15)⟩,⟨Z1765,(R Z4925 u20 20),Z1765,Z1765⟩,⟨(R u113 Z2570 113),(R Z5562 u26 26),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3500,(R (R Z7118 u34 34) u94 94),(R u15 Z318 15)⟩,⟨(R Z1021 u88 88),Z4268,(R Z7735 u34 34),(R Z1021 u88 88)⟩,⟨Z2019,(R (R Z5079 u38 38) u102 102),Z2019,Z2019⟩,⟨(R Z2777 u38 38),Z5955,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z486,Z3701,(R Z7263 u118 118),Z486⟩,⟨(R (R Z1179 u88 88) u95 95),Z4496,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 Z2177 108),(R (R Z5232 u20 20) u26 26),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2965,(R Z6695 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z622 15),Z3866,(R Z7484 u118 118),(R u15 Z622 15)⟩,⟨(R Z1393 u95 95),(R Z4771 u20 20),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2377,(R (R Z5385 u38 38) u102 102),Z2377,Z2377⟩,⟨Z3119,(R Z6836 u94 94),Z3119,Z3119⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3128 63),(R Z6844 u34 34),(R u1 Z6 1)⟩,⟨(R u79 Z645 79),Z3879,(R (R Z7491 u34 34) u88 88),(R u79 Z645 79)⟩,⟨Z1422,(R Z4781 u20 20),Z1422,Z1422⟩,⟨Z2386,Z5393,Z2386,Z2386⟩⟩,⟨⟨Z172,(R u127 (R u96 Z3294 96) 127),(R Z6988 u94 94),Z172⟩,⟨(R u96 (R u79 Z787 79) 96),Z4118,Z7601,(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1788 u36 36),(R Z4934 u20 20),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2593 u118 118),(R Z5581 u26 26),(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3519,(R Z7124 u94 94),(R u79 Z335 79)⟩,⟨Z1039,Z4284,(R Z7742 u34 34),Z1039⟩,⟨Z2028,Z5089,Z2028,Z2028⟩,⟨(R u63 Z2811 63),Z6019,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z496,Z3710,(R Z7276 u118 118),Z496⟩,⟨Z1198,Z4512,Z1198,Z1198⟩,⟨Z2182,(R Z5241 u20 20),Z2182,Z2182⟩,⟨(R Z2989 u26 26),Z6716,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3184,(R Z6887 u88 88),(R u65 Z28 65)⟩,⟨Z685,Z3978,(R (R Z7519 u88 88) u94 94),Z685⟩,⟨Z1444,Z4810,Z1444,Z1444⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5427 u26 26),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3326,Z7018,(R u1 Z206 1)⟩,⟨(R (R Z886 u20 20) u26 26),(R (R Z4156 u38 38) u102 102),(R (R Z7641 u94 94) u118 118),(R (R Z886 u20 20) u26 26)⟩,⟨(R u100 Z1851 100),(R Z4952 u26 26),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2636 113),(R (R Z5790 u38 38) u102 102),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z370,Z3559,Z7145,Z370⟩,⟨Z1074,(R (R Z4336 u38 38) u102 102),(R (R Z7766 u34 34) u118 118),Z1074⟩,⟨(R u100 Z2073 100),Z5137,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u127 Z2852 127),Z6199,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z517 15),Z3759,(R (R Z7343 u34 34) u94 94),(R u15 Z517 15)⟩,⟨Z1273,Z4636,Z1273,Z1273⟩,⟨(R u108 Z2274 108),(R (R (R Z5284 u20 20) u38 38) u102 102),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3014,(R Z6737 u94 94),Z3014,Z3014⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3226 u94 94),Z6914,(R u65 Z65 65)⟩,⟨Z719,Z4003,(R Z7542 u88 88),Z719⟩,⟨Z1508,(R (R Z4840 u38 38) u102 102),Z1508,Z1508⟩,⟨(R u49 Z2515 49),Z5503,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z258,Z3412,(R Z7057 u94 94),Z258⟩,⟨Z917,(R (R Z4197 u20 20) u26 26),(R (R Z7694 u34 34) u94 94),Z917⟩,⟨Z1886,Z4988,Z1886,Z1886⟩,⟨(R u100 Z2689 100),(R (R Z5806 u38 38) u102 102),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u1 Z411 1),Z3604,(R Z7191 u94 94),(R u1 Z411 1)⟩,⟨Z1090,(R Z4389 u26 26),Z7829,Z1090⟩,⟨Z2122,Z5189,Z2122,Z2122⟩,⟨Z2884,Z6447,Z2884,Z2884⟩⟩,⟨⟨Z567,Z3799,(R (R Z7409 u88 88) u118 118),Z567⟩,⟨Z1329,Z4724,Z1329,Z1329⟩,⟨Z2318,Z5314,Z2318,Z2318⟩,⟨(R u127 Z3062 127),Z6786,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 Z3251 127),(R Z6952 u88 88),(R u65 Z118 65)⟩,⟨(R u79 Z743 79),(R Z4066 u26 26),(R (R Z7566 u88 88) u118 118),(R u79 Z743 79)⟩,⟨Z1659,Z4898,Z1659,Z1659⟩,⟨(R u113 Z2538 113),(R Z5527 u26 26),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3463,(R Z7092 u88 88),(R Z295 u102 102)⟩,⟨Z999,(R Z4244 u20 20),(R Z7719 u94 94),Z999⟩,⟨Z1983,(R Z5058 u20 20),Z1983,Z1983⟩,⟨(R u113 Z2743 113),Z5838,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z455,Z3684,(R Z7240 u94 94),Z455⟩,⟨Z1135,(R (R Z4436 u38 38) u102 102),Z1135,Z1135⟩,⟨(R u108 Z2165 108),(R Z5214 u20 20),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u49 Z2932 49),Z6579,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u108 Z604 108),Z3845,(R Z7449 u34 34),(R u108 Z604 108)⟩,⟨Z1366,Z4755,Z1366,Z1366⟩,⟨Z2352,Z5344,Z2352,Z2352⟩,⟨Z3106,(R Z6807 u94 94),Z3106,Z3106⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3140 63),Z6865,(R u1 Z12 1)⟩,⟨(R u79 Z656 79),Z3883,(R (R Z7499 u88 88) u118 118),(R u79 Z656 79)⟩,⟨(R u96 Z1426 96),(R Z4785 u26 26),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2395 u102 102),Z5406,(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨Z178,(R u127 Z3298 127),(R Z6992 u34 34),Z178⟩,⟨(R u79 Z793 79),(R Z4124 u20 20),Z7614,(R u79 Z793 79)⟩,⟨(R u100 Z1797 100),(R Z4938 u26 26),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2597 49),(R (R Z5621 u38 38) u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3525,(R Z7129 u34 34),(R u79 Z344 79)⟩,⟨Z1048,Z4300,(R Z7748 u34 34),Z1048⟩,⟨Z2039,Z5099,Z2039,Z2039⟩,⟨(R u63 Z2821 63),Z6035,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z501,Z3719,Z7289,Z501⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z4604 u38 38) u102 102),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2204,(R Z5246 u20 20),Z2204,Z2204⟩,⟨Z2997,Z6722,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3194,Z6892,(R u65 Z32 65)⟩,⟨Z691,(R Z3983 u20 20),(R (R Z7523 u34 34) u88 88),Z691⟩,⟨Z1454,(R Z4814 u26 26),Z1454,Z1454⟩,⟨(R Z2475 u44 44),Z5439,(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨(R u1 Z213 1),Z3353,Z7031,(R u1 Z213 1)⟩,⟨Z901,Z4172,Z7670,Z901⟩,⟨(R u100 Z1856 100),Z4962,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2658,(R (R Z5794 u38 38) u102 102),Z2658,Z2658⟩⟩,⟨⟨Z378,Z3575,Z7154,Z378⟩,⟨Z1078,Z4357,Z7779,Z1078⟩,⟨Z2084,(R (R Z5160 u38 38) u102 102),Z2084,Z2084⟩,⟨Z2862,(R (R Z6359 u88 88) u94 94),Z2862,Z2862⟩⟩,⟨⟨(R u15 Z531 15),Z3763,(R Z7355 u34 34),(R u15 Z531 15)⟩,⟨Z1282,Z4660,Z1282,Z1282⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z5297 u20 20),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3018,Z6745,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z3232 63),(R Z6922 u34 34),(R u65 Z69 65)⟩,⟨(R Z723 u94 94),Z4020,(R Z7548 u88 88),(R Z723 u94 94)⟩,⟨(R (R Z1521 u26 26) u32 32),(R (R Z4868 u38 38) u102 102),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R u113 Z2525 113),(R Z5509 u26 26),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3418,(R Z7071 u94 94),(R Z270 u38 38)⟩,⟨(R Z941 u20 20),(R Z4203 u20 20),(R Z7698 u94 94),(R Z941 u20 20)⟩,⟨(R Z1894 u38 38),(R (R Z5023 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u100 Z2693 100),(R (R Z5810 u38 38) u102 102),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u1 Z423 1),Z3644,(R (R Z7204 u88 88) u94 94),(R u1 Z423 1)⟩,⟨Z1094,(R Z4400 u26 26),Z7839,Z1094⟩,⟨Z2134,(R Z5196 u20 20),Z2134,Z2134⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6511 u94 94),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z582,Z3813,(R Z7423 u94 94),Z582⟩,⟨(R Z1336 u94 94),Z4732,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2329,Z5326,Z2329,Z2329⟩,⟨Z3073,(R Z6791 u118 118),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u127 Z3260 127),(R Z6958 u88 88),(R u65 Z129 65)⟩,⟨(R u79 Z748 79),Z4076,(R Z7584 u94 94),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4905,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2542 49),(R (R (R Z5551 u26 26) u38 38) u102 102),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3488,(R Z7097 u34 34),(R Z299 u102 102)⟩,⟨Z1010,Z4254,(R (R Z7728 u94 94) u118 118),Z1010⟩,⟨Z2001,(R (R (R Z5064 u20 20) u38 38) u102 102),Z2001,Z2001⟩,⟨Z2755,Z5849,Z2755,Z2755⟩⟩,⟨⟨Z470,Z3690,(R Z7245 u94 94),Z470⟩,⟨Z1154,Z4458,Z1154,Z1154⟩,⟨Z2169,(R Z5221 u20 20),Z2169,Z2169⟩,⟨(R u113 Z2947 113),Z6599,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u108 Z610 108),Z3854,Z7457,(R u108 Z610 108)⟩,⟨Z1375,Z4762,Z1375,Z1375⟩,⟨Z2360,Z5351,Z2360,Z2360⟩,⟨(R u108 Z3111 108),Z6814,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3154 127),Z6878,(R u65 Z20 65)⟩,⟨(R u79 Z660 79),Z3902,(R Z7505 u88 88),(R u79 Z660 79)⟩,⟨(R u96 Z1431 96),Z4795,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2399 u102 102),Z5414,(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨(R u100 Z186 100),Z3318,(R Z6997 u34 34),(R u100 Z186 100)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4134 u26 26),Z7627,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1808,Z4944,Z1808,Z1808⟩,⟨(R u113 Z2621 113),(R (R Z5674 u38 38) u102 102),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z354,Z3545,(R Z7134 u34 34),Z354⟩,⟨Z1057,(R Z4313 u26 26),(R Z7753 u34 34),Z1057⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5107 u26 26),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),Z6091,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z506,Z3733,(R Z7296 u94 94),Z506⟩,⟨(R Z1259 u26 26),(R (R Z4610 u38 38) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2218 108),(R Z5257 u20 20),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3004,Z6727,Z3004,Z3004⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3198,(R Z6899 u118 118),(R u1 Z37 1)⟩,⟨Z702,Z3992,(R (R Z7528 u34 34) u88 88),Z702⟩,⟨Z1470,(R Z4822 u26 26),Z1470,Z1470⟩,⟨(R Z2479 u44 44),Z5451,(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨(R u65 Z227 65),Z3372,(R Z7036 u118 118),(R u65 Z227 65)⟩,⟨Z905,Z4184,Z7684,Z905⟩,⟨(R u100 Z1860 100),(R (R (R Z4970 u26 26) u38 38) u102 102),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z5798 u38 38) u102 102),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨Z392,Z3582,Z7159,Z392⟩,⟨Z1082,Z4364,(R Z7794 u118 118),Z1082⟩,⟨Z2107,(R (R Z5164 u38 38) u102 102),Z2107,Z2107⟩,⟨Z2874,(R Z6375 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u79 Z545 79),Z3769,Z7379,(R u79 Z545 79)⟩,⟨Z1287,Z4694,Z1287,Z1287⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5303 u20 20),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u63 Z3036 63),(R Z6753 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u63 Z3238 63),(R Z6935 u94 94),(R u1 Z89 1)⟩,⟨(R u15 Z732 15),Z4046,(R Z7553 u88 88),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z4872 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),(R Z5515 u26 26),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z275,Z3437,Z7079,Z275⟩,⟨Z951,(R (R (R Z4218 u20 20) u38 38) u102 102),(R Z7704 u94 94),Z951⟩,⟨(R Z1918 u102 102),(R (R Z5027 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2705 49),(R (R Z5814 u38 38) u102 102),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3651,(R Z7212 u88 88),(R u65 Z437 65)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z4409 u26 26),(R Z7851 u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2143,(R Z5204 u20 20),Z2143,Z2143⟩,⟨Z2912,(R Z6543 u34 34),Z2912,Z2912⟩⟩,⟨⟨(R Z590 u44 44),Z3823,(R Z7437 u94 94),(R Z590 u44 44)⟩,⟨Z1341,Z4736,Z1341,Z1341⟩,⟨Z2342,(R Z5332 u26 26),Z2342,Z2342⟩,⟨Z3089,(R Z6797 u88 88),Z3089,Z3089⟩⟩⟩,⟨⟨⟨Z146,(R u63 Z3266 63),(R Z6971 u94 94),Z146⟩,⟨(R u15 Z759 15),(R (R Z4088 u38 38) u102 102),(R Z7588 u34 34),(R u15 Z759 15)⟩,⟨(R u100 Z1752 100),(R Z4922 u20 20),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2548 49),(R (R (R Z5556 u26 26) u38 38) u102 102),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3495,Z7104,(R u15 Z308 15)⟩,⟨(R Z1017 u88 88),Z4262,(R (R Z7732 u94 94) u118 118),(R Z1017 u88 88)⟩,⟨Z2007,(R Z5071 u20 20),Z2007,Z2007⟩,⟨(R Z2774 u38 38),Z5864,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z483 u26 26),Z3696,(R Z7254 u34 34),(R Z483 u26 26)⟩,⟨Z1171,(R (R Z4480 u38 38) u102 102),Z1171,Z1171⟩,⟨(R u108 Z2174 108),(R (R Z5228 u20 20) u26 26),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u113 Z2956 113),(R Z6667 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z619 15),Z3861,Z7473,(R u15 Z619 15)⟩,⟨(R Z1389 u95 95),(R Z4768 u20 20),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2369 u38 38),Z5361,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3115,(R (R Z6829 u34 34) u94 94),Z3115,Z3115⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3165 127),Z6882,(R u65 Z24 65)⟩,⟨Z677,(R (R Z3938 u38 38) u102 102),(R (R (R Z7512 u34 34) u88 88) u94 94),Z677⟩,⟨Z1435,(R Z4799 u26 26),Z1435,Z1435⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5418 u26 26),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u1 Z195 1),Z3322,Z7005,(R u1 Z195 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4140,Z7631,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1847 100),Z4948,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2632 113),(R (R Z5679 u38 38) u102 102),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z364,Z3551,Z7139,Z364⟩,⟨Z1069,Z4318,(R Z7758 u34 34),Z1069⟩,⟨(R u100 Z2061 100),(R Z5112 u26 26),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u127 Z2846 127),Z6159,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z510,Z3745,(R Z7316 u88 88),Z510⟩,⟨Z1265,(R (R Z4616 u38 38) u102 102),Z1265,Z1265⟩,⟨Z2241,(R (R (R Z5280 u20 20) u38 38) u102 102),Z2241,Z2241⟩,⟨Z3010,Z6731,Z3010,Z3010⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3209,(R Z6907 u34 34),(R u1 Z43 1)⟩,⟨Z710,(R Z3996 u26 26),(R Z7533 u88 88),Z710⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z4829 u38 38) u102 102),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2504,(R (R Z5480 u38 38) u102 102),Z2504,Z2504⟩⟩,⟨⟨(R u65 Z239 65),Z3378,Z7046,(R u65 Z239 65)⟩,⟨Z912,(R Z4191 u20 20),(R (R Z7689 u34 34) u94 94),Z912⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z4975 u26 26),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u100 Z2679 100),(R (R Z5802 u38 38) u102 102),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R Z403 u88 88),Z3598,Z7171,(R Z403 u88 88)⟩,⟨Z1086,(R Z4376 u26 26),Z7819,Z1086⟩,⟨Z2115,Z5177,Z2115,Z2115⟩,⟨Z2880,(R (R Z6395 u88 88) u118 118),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z556 79),Z3793,(R (R Z7400 u88 88) u94 94),(R u79 Z556 79)⟩,⟨Z1322,Z4712,Z1322,Z1322⟩,⟨Z2300,(R Z5310 u20 20),Z2300,Z2300⟩,⟨(R u127 Z3051 127),(R Z6762 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u63 Z3247 63),(R Z6947 u88 88),(R u1 Z104 1)⟩,⟨(R u15 Z736 15),Z4060,(R (R Z7562 u88 88) u118 118),(R u15 Z736 15)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),Z4880,(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2533 113),(R (R (R Z5523 u26 26) u38 38) u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z285,Z3452,(R Z7086 u88 88),Z285⟩,⟨Z966,(R Z4232 u20 20),(R Z7714 u94 94),Z966⟩,⟨Z1923,Z5042,Z1923,Z1923⟩,⟨(R u49 Z2718 49),Z5819,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3668,(R Z7227 u94 94),(R u65 Z447 65)⟩,⟨Z1129,(R Z4418 u26 26),Z1129,Z1129⟩,⟨(R (R Z2160 u34 34) u44 44),(R (R Z5208 u20 20) u26 26),(R (R Z2160 u34 34) u44 44),(R (R Z2160 u34 34) u44 44)⟩,⟨(R u49 Z2921 49),(R (R Z6561 u34 34) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u108 Z595 108),Z3831,(R Z7444 u34 34),(R u108 Z595 108)⟩,⟨Z1355,Z4747,Z1355,Z1355⟩,⟨Z2347,(R Z5337 u26 26),Z2347,Z2347⟩,⟨(R Z3096 u44 44),(R Z6802 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R u63 Z3272 63),(R Z6983 u94 94),(R (R Z164 u20 20) u36 36)⟩,⟨(R u15 Z765 15),Z4104,(R Z7593 u34 34),(R u15 Z765 15)⟩,⟨Z1782,(R (R (R Z4928 u20 20) u38 38) u102 102),Z1782,Z1782⟩,⟨(R u113 Z2571 113),(R Z5563 u26 26),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3501,(R Z7119 u94 94),(R u15 Z320 15)⟩,⟨(R Z1022 u88 88),(R (R Z4277 u38 38) u102 102),(R Z7737 u34 34),(R Z1022 u88 88)⟩,⟨Z2022,Z5085,Z2022,Z2022⟩,⟨(R Z2778 u38 38),Z5963,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z488,Z3703,(R Z7270 u118 118),Z488⟩,⟨(R (R Z1180 u88 88) u95 95),Z4500,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u108 Z2178 108),(R (R Z5234 u20 20) u26 26),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2966,(R Z6703 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z630 15),Z3868,Z7485,(R u15 Z630 15)⟩,⟨Z1394,(R Z4772 u20 20),Z1394,Z1394⟩,⟨Z2378,(R (R Z5386 u38 38) u102 102),Z2378,Z2378⟩,⟨Z3124,(R (R Z6837 u94 94) u118 118),Z3124,Z3124⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37691 ok37691)
