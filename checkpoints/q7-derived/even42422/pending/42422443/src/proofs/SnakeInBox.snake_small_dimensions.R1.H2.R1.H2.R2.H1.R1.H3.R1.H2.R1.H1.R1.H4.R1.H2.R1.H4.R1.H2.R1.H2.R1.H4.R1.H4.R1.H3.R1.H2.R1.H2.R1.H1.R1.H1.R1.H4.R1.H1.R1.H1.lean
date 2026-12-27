import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s32257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445872513900345000124) (lf 7305793440084505690132) (lf 57349)) (node (lf 778273) (lf 1597464) (lf 778273) (lf 778273)) (node (lf 1153027620231151776) (lf 10469408796) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9445746397716005191888) (lf 1098983321835044876) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 92918464454791) (lf 3293453) (lf 108864268189756) (lf 92918464454791)) (node (lf 57728185999399) (lf 1008913531397734458) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832672909) (lf 864786790262145070) (lf 14832672909) (lf 14832672909)) (node (lf 13282196222757368004648) (lf 13557555274) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 44531361882121) (lf 3408193) (lf 8707709980683172020280) (lf 44531361882121)) (node (lf 133053390700723) (lf 85771570872336) (lf 133053390700723) (lf 133053390700723)) (node (lf 48933972369429) (lf 1008923970718318644) (lf 48933972369429) (lf 48933972369429)) (node (lf 62129856946257) (lf 990900776048754758) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14429905047) (lf 3342691) (lf 14429905047) (lf 14429905047)) (node (lf 12886417590) (lf 95665565057048) (lf 12886417590) (lf 12886417590)) (node (lf 51133398212635) (lf 1008919572671791182) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986896983) (lf 8117450172732132589576) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 1597579) (lf 2105583) (lf 93469628776486) (lf 1597579)) (node (lf 1826967) (lf 963877533110681628) (lf 1826967) (lf 1826967)) (node (lf 11953940565910645915652) (lf 9298023790048298139676) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990887) (lf 936830092729516052) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3490073) (lf 129755526299716) (lf 13624254603)) (node (lf 1400875) (lf 983107) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 11677630510) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255266891) (lf 15571083368) (lf 8255266891) (lf 8255266891))) (node (node (lf 1543675923) (lf 3342663) (lf 9002920942854914785348) (lf 1543675923)) (node (lf 11363716797751741530132) (lf 864770297587728400) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 64327135043605) (lf 138550948364346) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587536) (lf 1099000918181838922) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1269787) (lf 3539313) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 1135007169977434136) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555817045) (lf 1135026961187029076) (lf 53332555817045) (lf 53332555817045)) (node (lf 66527500640313) (lf 120955675049996) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 13221601413) (lf 8658067553) (lf 101166478721066) (lf 13221601413)) (node (lf 15100813469) (lf 95665565057059) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 1134992876326518812) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908965) (lf 1004421475300212774) (lf 1908965) (lf 1908965))) (node (node (lf 86321394720907) (lf 3227943) (lf 115462680232016) (lf 86321394720907)) (node (lf 15906349227) (lf 13087211604) (lf 15906349227) (lf 15906349227)) (node (lf 62127843434513) (lf 864791188308672564) (lf 62127843434513) (lf 62127843434513)) (node (lf 1639378441399517284) (lf 1062950674377728056) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 14161436819) (lf 3227987) (lf 9002983996548232970314) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 9664659472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 105561170018368) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315731) (lf 1004423677678944344) (lf 16846315731) (lf 16846315731))) (node (node (lf 15944730714125) (lf 3441021) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311901) (lf 983064) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890977949) (lf 860264503768612872) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980598971) (lf 8707854071681992327180) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 115460666966066) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 878304194132918326) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027415749) (lf 105564391079976) (lf 14027415749) (lf 14027415749)) (node (lf 16577798375) (lf 945860936517435434) (lf 16577798375) (lf 16577798375))) (node (node (lf 5301723143) (lf 3375413) (lf 129757136912476) (lf 5301723143)) (node (lf 1071961176664260774) (lf 702640708586242064) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438020456222141603906) (lf 105561169854516) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584210991) (lf 1004417079266902084) (lf 7584210991) (lf 7584210991))) (node (node (lf 85771907383428) (lf 3178845) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953542185) (lf 85769960259608) (lf 35737953542185) (lf 35737953542185)) (node (lf 66526963769429) (lf 16912449620) (lf 66526963769429) (lf 66526963769429)) (node (lf 112434676557187077582389300) (lf 93467615510536) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 103914386186389) (lf 963877532305375248) (lf 103914386186389) (lf 103914386186389)) (node (lf 516143) (lf 756690502795198492) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 9395757068) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658419772) (lf 134150351650836) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 155655) (lf 1056887) (lf 8117450179329202356244) (lf 155655)) (node (lf 778263) (lf 119859854393368) (lf 778263) (lf 778263)) (node (lf 581699) (lf 1080949679992504348) (lf 581699) (lf 581699)) (node (lf 9445746397715736690848) (lf 12819005460) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 92368171745412) (lf 3440913) (lf 118759872987196) (lf 92368171745412)) (node (lf 1333122668064743462) (lf 13087801408) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 990906280788394124) (lf 1135002771930906670) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 131957033582820) (lf 13959422032) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 114908697059469) (lf 3522881) (lf 9002893914660080746552) (lf 114908697059469)) (node (lf 33538930286643) (lf 92368640737296) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135158341) (lf 864791192066850870) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926084186193) (lf 1099000917913403462) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 48929945346057) (lf 3178861) (lf 48929945346057) (lf 48929945346057)) (node (lf 1531963) (lf 426008) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 963883578008715342) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577880279) (lf 9003001974662858768392) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 872488965) (lf 2056431) (lf 107763280150566) (lf 872488965)) (node (lf 2214830105) (lf 107212853674012) (lf 2214830105) (lf 2214830105)) (node (lf 47834057990151) (lf 119857237147676) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990851) (lf 972858889748545556) (lf 1990851) (lf 1990851))) (node (node (lf 13624369291) (lf 3440925) (lf 115462009143366) (lf 13624369291)) (node (lf 12550791339) (lf 16913031292) (lf 12550791339) (lf 12550791339)) (node (lf 131405666967695) (lf 11677925422) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943819) (lf 15839518828) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570224147) (lf 3260747) (lf 8117513256112264724548) (lf 5570224147)) (node (lf 31339772698647) (lf 819734305072136208) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 981886981401952314) (lf 1761367) (lf 1761367)) (node (lf 7852679251) (lf 1004421478118785104) (lf 7852679251) (lf 7852679251))) (node (node (lf 6107389979) (lf 3342709) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 105558753935384) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398294557) (lf 8265123247394833252438) (lf 51133398294557) (lf 51133398294557)) (node (lf 113643491687329514818043960) (lf 8707664920497642422284) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1105927) (lf 8658034753) (lf 115460130095146) (lf 1105927)) (node (lf 1008911880453062800) (lf 107215269134388) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12175328519692063694914) (lf 819747494782468136) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16443547845) (lf 11409023018) (lf 16443547845) (lf 16443547845))) (node (node (lf 10537279629) (lf 3506473) (lf 129756331606096) (lf 10537279629)) (node (lf 1941645) (lf 1080981571400237142) (lf 1941645) (lf 1941645)) (node (lf 1513271052884099088) (lf 1008906378532012084) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980484331) (lf 909830485197799484) (lf 16980484331) (lf 16980484331))) (node (node (lf 29139004465171) (lf 3359063) (lf 8117540284307098763344) (lf 29139004465171)) (node (lf 9076653868811560468630) (lf 1134986279256752144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 13825114190) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 1098997064119550015) (lf 2007157) (lf 2007157))) (node (node (lf 18143888187405) (lf 3383707) (lf 18143888187405) (lf 18143888187405)) (node (lf 139101174472891) (lf 113257751363608) (lf 139101174472891) (lf 139101174472891)) (node (lf 16980386013) (lf 9127321608) (lf 16980386013) (lf 16980386013)) (node (lf 16846250171) (lf 97866467393556) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 134152364916786) (lf 7305658333200028598407)) (node (lf 127005338443943) (lf 107214598209590) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832722117) (lf 119858042454056) (lf 14832722117) (lf 14832722117)) (node (lf 16040911015) (lf 1062942977796333610) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745239183) (lf 3424567) (lf 134156257230956) (lf 11745239183)) (node (lf 32439284441139) (lf 864770297587499024) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438020456222074355730) (lf 14630469684) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194347) (lf 1004421477313478724) (lf 16175194347) (lf 16175194347))) (node (node (lf 10470203524) (lf 3318163) (lf 10470203524) (lf 10470203524)) (node (lf 66524279119913) (lf 837761893560287256) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900407449987498068) (lf 138552827412566) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 112434676557187076642734132) (lf 107761266884616) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 121506840682645) (lf 107212852920344) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564847) (lf 8264898035527627112476) (lf 1564847) (lf 1564847)) (node (lf 70925010313305) (lf 860288693293219852) (lf 70925010313305) (lf 70925010313305)) (node (lf 139105067245789) (lf 9002812830075578630164) (lf 139105067245789) (lf 139105067245789))))) (node (node (node (node (lf 1106053) (lf 1007727) (lf 7969930269934786052116) (lf 1106053)) (node (lf 1319055) (lf 138551552344088) (lf 1319055) (lf 1319055)) (node (lf 1630403) (lf 102265050841116) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 846758100181942292) (lf 942183) (lf 942183))) (node (node (lf 1006739467) (lf 3178773) (lf 134153036005436) (lf 1006739467)) (node (lf 101716168335497) (lf 688195) (lf 101716168335497) (lf 101716168335497)) (node (lf 1695823) (lf 9297978763947629002798) (lf 1695823) (lf 1695823)) (node (lf 131957033582760) (lf 14496235583) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 114909770817673) (lf 3227973) (lf 9002893916859104002108) (lf 114909770817673)) (node (lf 64325524299827) (lf 6715398548333900709904) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672078421) (lf 138550679928886) (lf 64327672078421) (lf 64327672078421)) (node (lf 13577380161132323209296) (lf 972888576562495562) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 48932092846101) (lf 3342701) (lf 48932092846101) (lf 48932092846101)) (node (lf 67623924883483) (lf 131948911951896) (lf 67623924883483) (lf 67623924883483)) (node (lf 120410684874907) (lf 1008919574282502222) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577650871) (lf 97865930522636) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630618117) (lf 2023647) (lf 115459861659686) (lf 4630618117)) (node (lf 2214797329) (lf 11274616867) (lf 2214797329) (lf 2214797329)) (node (lf 12027736550504384708614) (lf 138548935098396) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852597349) (lf 1044916484390510612) (lf 7852597349) (lf 7852597349))) (node (node (lf 15944059559947) (lf 3359007) (lf 129755660517446) (lf 15944059559947)) (node (lf 15772115115) (lf 1008919579315667022) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125297862) (lf 981880384332185646) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224444023324234301610) (lf 16376389748) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 3457359) (lf 9003002007648207601732) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 8265006115321614434320) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426781003847) (lf 119859653066816) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255332435) (lf 972892974609006674) (lf 8255332435) (lf 8255332435))) (node (node (lf 12550643867) (lf 3449251) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026805) (lf 105561169854488) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057693) (lf 1008926171352268890) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615731) (lf 8707709956493916209164) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 4764803079) (lf 17249050865) (lf 129753781469226) (lf 4764803079)) (node (lf 1384581) (lf 113262784528436) (lf 1384581) (lf 1384581)) (node (lf 99740291233317385788735498) (lf 92364614303784) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449944167) (lf 860290894329774122) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155205) (lf 3326251) (lf 127557442535506) (lf 1155205)) (node (lf 61026049810471) (lf 119859854639194) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027448465) (lf 12482723892) (lf 14027448465) (lf 14027448465)) (node (lf 1974509) (lf 990895278490615868) (lf 1974509) (lf 1974509))) (node (node (lf 46732801187861) (lf 3178841) (lf 9003002015344788996178) (lf 46732801187861)) (node (lf 31339772813337) (lf 85765396856856) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798001593970114710) (lf 131955220676686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329415253) (lf 1062972122370768988) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 51129237020685) (lf 3506559) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953559197) (lf 1080981565829988376) (lf 12953559197) (lf 12953559197)) (node (lf 1135030266232520860) (lf 1004410478170505224) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727732084845) (lf 108861583835156) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 22541666164743) (lf 3350935) (lf 114361557975096) (lf 22541666164743)) (node (lf 127005875364007) (lf 1080971125167358006) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906463885) (lf 138549740404776) (lf 15906463885) (lf 15906463885)) (node (lf 9076870068535266164902) (lf 12348547128) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11745222791) (lf 3326265) (lf 8707709977384637136946) (lf 11745222791)) (node (lf 92487031301390908245950482) (lf 981863889643962384) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1089990970954113218) (lf 16912449588) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16040943823) (lf 1062957277017636932) (lf 16040943823) (lf 16040943823))) (node (node (lf 3691192343) (lf 3473761) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023577) (lf 1134999473395925016) (lf 66524816023577) (lf 66524816023577)) (node (lf 15034163414) (lf 138553095848026) (lf 15034163414) (lf 15034163414)) (node (lf 16443654372) (lf 115457848393736) (lf 16443654372) (lf 16443654372))) (node (node (lf 121508719730837) (lf 13086654488) (lf 121508719730837) (lf 121508719730837)) (node (lf 96718788228421268288241696) (lf 783712102706954268) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106390194929471084095537184) (lf 891789698409218060) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304224719069) (lf 8117396136133673811988) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1138823) (lf 909375) (lf 9002956945263654748180) (lf 1138823)) (node (lf 1269903) (lf 878304192388087836) (lf 1269903) (lf 1269903)) (node (lf 1459221260487139394) (lf 105563585773596) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1925349) (lf 891794096455729172) (lf 1925349) (lf 1925349))) (node (node (lf 2885804043) (lf 3326229) (lf 115461874925636) (lf 2885804043)) (node (lf 15637881001) (lf 15033983072) (lf 15637881001) (lf 15637881001)) (node (lf 61028197556295) (lf 837765196256067630) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255283307) (lf 14764728412) (lf 8255283307) (lf 8255283307))) (node (node (lf 936836693155233932) (lf 3162439) (lf 9003002003250161090620) (lf 936836693155233932)) (node (lf 64325255864341) (lf 8855220860888101011472) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610133) (lf 12482936890) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507057856721) (lf 1044946171204460618) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84628054252200188107210772) (lf 3441009) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 94905178124558541550600218) (lf 864791188308672536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675162) (lf 1008923970718318676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926621122665) (lf 108861046964236) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 1122437) (lf 9445859000902036996286) (lf 129753513033766) (lf 1122437)) (node (lf 6509830161) (lf 927848737299611694) (lf 6509830161) (lf 6509830161)) (node (lf 1035945575865442498) (lf 981870486714220572) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852564549) (lf 12819152934) (lf 7852564549) (lf 7852564549))) (node (node (lf 1206973497100812292) (lf 3490079) (lf 118760812511306) (lf 1206973497100812292)) (node (lf 1548459) (lf 119859854393428) (lf 1548459) (lf 1548459)) (node (lf 8781650092016033906830) (lf 1080959576134516782) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788193594314408036) (lf 936846585403932722) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 12013723795) (lf 3211601) (lf 9002920943954426413126) (lf 12013723795)) (node (lf 135802102669491) (lf 117657408552976) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215151126) (lf 138551351017536) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662547) (lf 1062964968028889170) (lf 16443662547) (lf 16443662547))) (node (node (lf 12550627467) (lf 3219847) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 14362001432) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492374438441861148) (lf 122605479125012) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8255135803) (lf 8560226075896518934540) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 10134560903) (lf 17248952513) (lf 103366038880306) (lf 10134560903)) (node (lf 56628003282983) (lf 123158389325876) (lf 56628003282983) (lf 56628003282983)) (node (lf 15772377291) (lf 100066832859176) (lf 15772377291) (lf 15772377291)) (node (lf 7986798663) (lf 1004411579963850794) (lf 7986798663) (lf 7986798663))) (node (node (lf 3154255887) (lf 3506479) (lf 127557845188696) (lf 3154255887)) (node (lf 11142328850567594819598) (lf 1135030264486920288) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1080987069898670224) (lf 12885426228) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1957999) (lf 1004411581708681284) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840614172431630340) (lf 3359067) (lf 9003074085033454960744) (lf 83418980840614172431630340)) (node (lf 66524816023607) (lf 963856087935844376) (lf 66524816023607) (lf 66524816023607)) (node (lf 48934106603545) (lf 14630469716) (lf 48934106603545) (lf 48934106603545)) (node (lf 66528306045013) (lf 76974940848136) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 85837127537679366701088780) (lf 878301992559493136) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1135012671898730652) (lf 119854821228568) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 778327) (lf 1062924286098661384) (lf 778327) (lf 778327)) (node (lf 68727329366077) (lf 118757188632596) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 9740061023700435124228) (lf 3293449) (lf 127555697705016) (lf 9740061023700435124228)) (node (lf 1035927981128999046) (lf 927848738104918074) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15906611409) (lf 8855446054063609479208) (lf 15906611409) (lf 15906611409)) (node (lf 66528037642341) (lf 13154902084) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187857) (lf 3506491) (lf 9003001997752602951730) (lf 1187857)) (node (lf 133603213631667) (lf 6198808649475800924176) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206034056095482002) (lf 119852807913524) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040714415) (lf 909835982755938374) (lf 16040714415) (lf 16040714415))) (node (node (lf 12282159251) (lf 3162467) (lf 12282159251) (lf 12282159251)) (node (lf 94300641405253634983526424) (lf 11677319192) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1835225) (lf 16107110512) (lf 1835225) (lf 1835225)) (node (lf 8121147507) (lf 129751499767816) (lf 8121147507) (lf 8121147507))) (node (node (lf 8117414157133615939724) (lf 107214866432024) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197728441) (lf 9297942725255005323292) (lf 141300197728441) (lf 141300197728441)) (node (lf 141302345474257) (lf 990868890211549196) (lf 141302345474257) (lf 141302345474257)) (node (lf 139104664527037) (lf 7748479269057321205780) (lf 139104664527037) (lf 139104664527037)))))) (node (node (node (node (node (lf 90117) (lf 9445872513899808129212) (lf 7674728321559367811092) (lf 90117)) (node (lf 221207) (lf 113262784528408) (lf 221207) (lf 221207)) (node (lf 1153027620231119008) (lf 85767544537116) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8302034753247350751392) (lf 1004393986301149204) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 92918464454789) (lf 3326221) (lf 111063291478076) (lf 92918464454789)) (node (lf 57727112241161) (lf 1080971125435793466) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906414733) (lf 11677368366) (lf 15906414733) (lf 15906414733)) (node (lf 13282196226605860028456) (lf 13556768842) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 10035172900632860393480) (lf 3440961) (lf 9002857885863061717048) (lf 10035172900632860393480)) (node (lf 133053122240658) (lf 702640712344371216) (lf 133053122240658) (lf 133053122240658)) (node (lf 51132995625029) (lf 1008926169741606964) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129856913489) (lf 1004423676470984774) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13745439023113) (lf 3178857) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416630952) (lf 1135002771930857496) (lf 12416630952) (lf 12416630952)) (node (lf 67626072694859) (lf 113257751412814) (lf 67626072694859) (lf 67626072694859)) (node (lf 7986896951) (lf 8707745983091911983112) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1597587) (lf 2105567) (lf 97867675353126) (lf 1597587)) (node (lf 1564815) (lf 981891931620196380) (lf 1564815) (lf 1564815)) (node (lf 15369543813) (lf 113260167282716) (lf 15369543813) (lf 15369543813)) (node (lf 1892547) (lf 1004417076045676564) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 3244315) (lf 134153572876356) (lf 11476787339)) (node (lf 58827831894059) (lf 1597560) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912858300559) (lf 119858445107246) (lf 114912858300559) (lf 114912858300559)) (node (lf 7181262891) (lf 15838576703) (lf 7181262891) (lf 7181262891))) (node (node (lf 1812111379) (lf 3162443) (lf 7969930296323065118788) (lf 1812111379)) (node (lf 11363716799950966136852) (lf 9664102416) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 102762974726248130400632900) (lf 1008908577555513402) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153054011731837136) (lf 945870277333106768) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 3959660571) (lf 3178869) (lf 3959660571) (lf 3959660571)) (node (lf 138001260044443) (lf 864793387331960856) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057755) (lf 123153356161108) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643749955258445950943320) (lf 127552744914956) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 1220741) (lf 8658067521) (lf 103365502009386) (lf 1220741)) (node (lf 12953329809) (lf 95665565229102) (lf 12953329809) (lf 12953329809)) (node (lf 1663051) (lf 9298167905236374257692) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 1004423674323501094) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731940491) (lf 3309863) (lf 118761215164496) (lf 9731940491)) (node (lf 15906201741) (lf 138551552344148) (lf 15906201741) (lf 15906201741)) (node (lf 62128917192721) (lf 12214255668) (lf 62128917192721) (lf 62128917192721)) (node (lf 1639378441600868452) (lf 1099000916973879352) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 7748434236364146507923) (lf 3277139) (lf 9003002010946742485066) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 138548129792016) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 1135012667535818816) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846315699) (lf 1044953867785855064) (lf 16846315699) (lf 16846315699))) (node (node (lf 33537051025429) (lf 3506557) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570810909) (lf 16912449560) (lf 68723570810909) (lf 68723570810909)) (node (lf 16980353243) (lf 630578720997998600) (lf 16980353243) (lf 16980353243)) (node (lf 16846315739) (lf 9003074034455920082956) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 11208417415) (lf 3195139) (lf 118759201898546) (lf 11208417415)) (node (lf 88859811120685952352403462) (lf 878307492667850806) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832771275) (lf 113260972589096) (lf 14832771275) (lf 14832771275)) (node (lf 15638257863) (lf 1004418177033715754) (lf 15638257863) (lf 15638257863))) (node (node (lf 5301985295) (lf 3424565) (lf 134155183489116) (lf 5301985295)) (node (lf 1071961176664260750) (lf 79168327057424) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102157552558725185994768402) (lf 1135012667535654964) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7449927727) (lf 945863680263340100) (lf 7449927727) (lf 7449927727))) (node (node (lf 10470203538) (lf 3244381) (lf 10470203538) (lf 10470203538)) (node (lf 35737953542169) (lf 1134992876326060056) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332377) (lf 119861129461846) (lf 53332287332377) (lf 53332287332377)) (node (lf 112434676557187077582258228) (lf 97865662087176) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 121506572230805) (lf 981891930814890000) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581247) (lf 6862945485923151052828) (lf 1581247) (lf 1581247)) (node (lf 1827023) (lf 12818939916) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658288700) (lf 6789203541226405904404) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 155659) (lf 1056879) (lf 9002893894868871446548) (lf 155659)) (node (lf 86441664369572614215221262) (lf 123158389325848) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 614467) (lf 1134992876326256668) (lf 614467) (lf 614467)) (node (lf 876645) (lf 9932890132) (lf 876645) (lf 876645))) (node (node (lf 92368641532038) (lf 3457297) (lf 120958896275516) (lf 92368641532038)) (node (lf 12416524455) (lf 107215269593152) (lf 12416524455) (lf 12416524455)) (node (lf 1062963874826322060) (lf 100067235512366) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1080992019110461608) (lf 14094426194) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 114908697059465) (lf 3547567) (lf 9002956965054864048184) (lf 114908697059465)) (node (lf 31339638579221) (lf 7895963147455695224848) (lf 31339638579221) (lf 31339638579221)) (node (lf 46734814781461) (lf 12214501430) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577380161132323242088) (lf 936859779543466058) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 18143619751945) (lf 3195245) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064487979) (lf 5637570584) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439179) (lf 8265123242996786741326) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577880247) (lf 81373255860236) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1409359877) (lf 2056415) (lf 108862791794726) (lf 1409359877)) (node (lf 2214830097) (lf 1135014318951071772) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504854511682) (lf 123155772080156) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1089999768121016514) (lf 1004421474092253204) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 13624500363) (lf 3473693) (lf 118760544075846) (lf 13624500363)) (node (lf 11745452171) (lf 113262784577614) (lf 11745452171) (lf 11745452171)) (node (lf 131405532717255) (lf 138550143057966) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250187) (lf 16375513151) (lf 16846250187) (lf 16846250187))) (node (node (lf 3422773267) (lf 3293515) (lf 9002956971651933814852) (lf 3422773267)) (node (lf 65424767508519) (lf 837748701165731856) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106587207) (lf 9298167921729048674362) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852679219) (lf 990906273606893648) (lf 7852679219) (lf 7852679219))) (node (node (lf 85232590957988797898440714) (lf 3252619) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9224227824150619963546) (lf 963875879145439256) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605853) (lf 981902374564741206) (lf 68725718605853) (lf 68725718605853)) (node (lf 113643749955258445145505848) (lf 6936804511016068513804) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 1006706695) (lf 8657969249) (lf 118758665027626) (lf 1006706695)) (node (lf 319523) (lf 426019) (lf 319523) (lf 319523)) (node (lf 12175256455500754599946) (lf 837761893560385576) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007269) (lf 12819185706) (lf 2007269) (lf 2007269))) (node (node (lf 10537279629) (lf 3162411) (lf 134154378182736) (lf 10537279629)) (node (lf 15906349197) (lf 1135024766928781398) (lf 15906349197) (lf 15906349197)) (node (lf 1513271053890756624) (lf 1080963973643681844) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1941739) (lf 936852082962071612) (lf 1941739) (lf 1941739))) (node (node (lf 29139004497941) (lf 3408215) (lf 9002983999846767853648) (lf 29139004497941)) (node (lf 1515577) (lf 8855401004873196158992) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 117661569302606) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727597867123) (lf 1099000919121363032) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 33537319477269) (lf 3408255) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685107357) (lf 119852807913496) (lf 12685107357) (lf 12685107357)) (node (lf 15101304989) (lf 9127583752) (lf 15101304989) (lf 15101304989)) (node (lf 16846119099) (lf 101165002326036) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1122313) (lf 3293443) (lf 103366441533496) (lf 1122313)) (node (lf 100616656707719) (lf 963877534855512118) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906463941) (lf 123156577386536) (lf 15906463941) (lf 15906463941)) (node (lf 16577781959) (lf 1099000916034355242) (lf 16577781959) (lf 16577781959))) (node (node (lf 13892722831) (lf 3506487) (lf 6936804531906789441586) (lf 13892722831)) (node (lf 32439150206995) (lf 9663873040) (lf 32439150206995) (lf 32439150206995)) (node (lf 133605361377491) (lf 15033172020) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194343) (lf 990899676537126980) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 3375457) (lf 1237015) (lf 1237015)) (node (lf 66524279119897) (lf 864783491727163416) (lf 66524279119897) (lf 66524279119897)) (node (lf 12691900403601495457816) (lf 123159932829786) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 138554908754148) (lf 108860778528776) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 121508719763613) (lf 92361661374488) (lf 121508719763613) (lf 121508719763613)) (node (lf 1581121) (lf 783712100559470620) (lf 1581121) (lf 1581121)) (node (lf 53332555800609) (lf 846753702135431180) (lf 53332555800609) (lf 53332555800609)) (node (lf 139105067245757) (lf 6936804515414115024916) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 1138821) (lf 1007711) (lf 9002947938064399990804) (lf 1138821)) (node (lf 1564833) (lf 878294296783290396) (lf 1564833) (lf 1564833)) (node (lf 1663171) (lf 837755298235498524) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 1004406080929234964) (lf 942187) (lf 942187))) (node (node (lf 1812045835) (lf 3195157) (lf 108864805060676) (lf 1812045835)) (node (lf 128105521160359) (lf 1597524) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535523139655) (lf 102266258800686) (lf 44535523139655) (lf 44535523139655)) (node (lf 131957033566376) (lf 14496292952) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 720655664502898824) (lf 3260741) (lf 8560226102284798001212) (lf 720655664502898824)) (node (lf 64324987412501) (lf 7084333429808762830864) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133264076821) (lf 1080963974181027894) (lf 51133264076821) (lf 51133264076821)) (node (lf 13577380161132188991568) (lf 1004421477716131914) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 48930482233353) (lf 3211631) (lf 48930482233353) (lf 48930482233353)) (node (lf 94902964506261946789871642) (lf 8053489688) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003407790235) (lf 9298167932724164952142) (lf 138003407790235) (lf 138003407790235)) (node (lf 66528440393833) (lf 101164465455116) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4630683653) (lf 2023615) (lf 118758396592166) (lf 4630683653)) (node (lf 4362346521) (lf 11274838056) (lf 4362346521) (lf 4362346521)) (node (lf 98531217821735768159698950) (lf 7896134290838605381660) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258181) (lf 1062930883168428052) (lf 7047258181) (lf 7047258181))) (node (node (lf 15944059559941) (lf 3408159) (lf 134153707094086) (lf 15944059559941)) (node (lf 15771984011) (lf 1080977173353726030) (lf 15771984011) (lf 15771984011)) (node (lf 8191291231262545068174) (lf 8855446057362144362542) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941613) (lf 882810542271004722) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 3490127) (lf 8707908145663846449220) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 864770301345923088) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 47834326425623) (lf 123158187999296) (lf 47834326425623) (lf 47834326425623)) (node (lf 7718199347) (lf 1004421478253002834) (lf 7718199347) (lf 7718199347))) (node (node (lf 14698127515) (lf 3506553) (lf 14698127515) (lf 14698127515)) (node (lf 35738222026781) (lf 1135012667535654936) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718556701) (lf 9298167939321234718810) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615723) (lf 7748515293456293724172) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4764917767) (lf 17249050849) (lf 134151828045866) (lf 4764917767)) (node (lf 1876137) (lf 13086916660) (lf 1876137) (lf 1876137)) (node (lf 14698537163) (lf 1008898681950601256) (lf 14698537163) (lf 14698537163)) (node (lf 7986815079) (lf 882810541734133802) (lf 7986815079) (lf 7986815079))) (node (node (lf 1286285) (lf 3359023) (lf 129756465823826) (lf 1286285)) (node (lf 61026049777679) (lf 1135026965952036954) (lf 61026049777679) (lf 61026049777679)) (node (lf 16175079633) (lf 1008908577555300404) (lf 16175079633) (lf 16175079633)) (node (lf 16980484325) (lf 1044940129527726140) (lf 16980484325) (lf 16980484325))) (node (node (lf 83417800140907063963435012) (lf 3211609) (lf 9003002018643323879512) (lf 83417800140907063963435012)) (node (lf 66524279136309) (lf 819740897712504856) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777753) (lf 13825409102) (lf 1777753) (lf 1777753)) (node (lf 68727329415221) (lf 1099000919389798492) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 51131384569877) (lf 3539327) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980123837) (lf 1135024762163740696) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 909801897895477256) (lf 1826911) (lf 1826911)) (node (lf 68727732019293) (lf 111060607123476) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 13745036271621) (lf 3178761) (lf 115461069619256) (lf 13745036271621)) (node (lf 819750800968704134) (lf 107214598504502) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14832771269) (lf 1008898681950863400) (lf 14832771269) (lf 14832771269)) (node (lf 1908841) (lf 12819300408) (lf 1908841) (lf 1908841))) (node (node (lf 13892706439) (lf 3359035) (lf 9002857882564526833714) (lf 13892706439)) (node (lf 92487031319405306755432466) (lf 1080943082922508304) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 981902380672499858) (lf 981897974504865844) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16040943791) (lf 1062957271447494724) (lf 16040943791) (lf 16040943791))) (node (node (lf 5838675991) (lf 3490145) (lf 5838675991) (lf 5838675991)) (node (lf 66524279021593) (lf 95661001654296) (lf 66524279021593) (lf 66524279021593)) (node (lf 15034163414) (lf 131956428636256) (lf 15034163414) (lf 15034163414)) (node (lf 138554908754148) (lf 118756383326216) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 6936696433977169445004) (lf 100059182293016) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11806492703664705601568) (lf 8264925057125391384604) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 106390194929471084095471648) (lf 909804096918732812) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 141304224719037) (lf 9002839851673342902292) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1204359) (lf 115457138689183988937637950) (lf 8117540251321749930004) (lf 1204359)) (node (lf 1564827) (lf 13087506460) (lf 1564827) (lf 1564827)) (node (lf 1459212463387459588) (lf 864776895999770652) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1990885) (lf 1004411578487455764) (lf 1990885) (lf 1990885))) (node (node (lf 2885902347) (lf 3375385) (lf 118760409858116) (lf 2885902347)) (node (lf 15637749897) (lf 16107044931) (lf 15637749897) (lf 15637749897)) (node (lf 43435743043599) (lf 105564793733166) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315742795) (lf 14967079004) (lf 7315742795) (lf 7315742795))) (node (node (lf 936836693155233928) (lf 3211591) (lf 9003074060844199149628) (lf 936836693155233928)) (node (lf 64325524299797) (lf 783705508053106704) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327672045637) (lf 123157785346106) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419314385) (lf 1062960569982378058) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 84628054252196339615170568) (lf 3457393) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103916399648939) (lf 12214255640) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029609626) (lf 117655797940308) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66528306077785) (lf 114358605185036) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 13221568645) (lf 2105473) (lf 134151559610406) (lf 13221568645)) (node (lf 6510092321) (lf 107214061338670) (lf 6510092321) (lf 6510092321)) (node (lf 963883583311200390) (lf 1008892084881096732) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906709733) (lf 882796792805621798) (lf 15906709733) (lf 15906709733))) (node (node (lf 1206980094371930122) (lf 3522847) (lf 127556905664586) (lf 1206980094371930122)) (node (lf 1400973) (lf 123158389325908) (lf 1400973) (lf 1400973)) (node (lf 1712209) (lf 9298239972726016966702) (lf 1712209) (lf 1712209)) (node (lf 13429788193594314408036) (lf 1004418177570586674) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14161207443) (lf 3244369) (lf 9002956972751445442630) (lf 14161207443)) (node (lf 101717107859607) (lf 119856431841296) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215052822) (lf 8043708263219759530048) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443662515) (lf 1098993765584617535) (lf 16443662515) (lf 16443662515))) (node (node (lf 14698111115) (lf 3375485) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860061) (lf 14630469656) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839492372788973043740) (lf 1564767) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599027) (lf 7969939272735994298380) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11208302727) (lf 17248821441) (lf 107764085456946) (lf 11208302727)) (node (lf 56628540203047) (lf 131954482479156) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314800843) (lf 102265856147496) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986798631) (lf 1004413778987139114) (lf 7986798631) (lf 7986798631))) (node (node (lf 5301739535) (lf 3522863) (lf 129756868477016) (lf 5301739535)) (node (lf 131403384971431) (lf 131954482544752) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 105558753935412) (lf 1728595) (lf 1728595)) (node (lf 7584211051) (lf 909834883244310596) (lf 7584211051) (lf 7584211051))) (node (node (lf 83418980840616371454885892) (lf 3391835) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339772715033) (lf 981870486713761816) (lf 31339772715033) (lf 31339772715033)) (node (lf 66526963769431) (lf 15033172052) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528305913909) (lf 6936606350433440595976) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85837127663781805736280084) (lf 13087408144) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 532543) (lf 123153356161048) (lf 532543) (lf 532543)) (node (lf 778319) (lf 666609717040283660) (lf 778319) (lf 778319)) (node (lf 68727329235005) (lf 120956211920916) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 9740061028098481635332) (lf 3326217) (lf 129754720993336) (lf 9740061028098481635332)) (node (lf 1035927981531652230) (lf 107214866645050) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832771213) (lf 1008898683561574440) (lf 14832771213) (lf 14832771213)) (node (lf 66528037642281) (lf 13154115652) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9346855575561) (lf 3522875) (lf 7231970454783723536440) (lf 9346855575561)) (node (lf 133602945163411) (lf 6420169578360718196752) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133264076883) (lf 123151745450036) (lf 51133264076883) (lf 51133264076883)) (node (lf 8855513644349823500462) (lf 936857580520210502) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429642899) (lf 3195235) (lf 14429642899) (lf 14429642899)) (node (lf 106115288719529) (lf 95663149137944) (lf 106115288719529) (lf 106115288719529)) (node (lf 1794139) (lf 138554572243056) (lf 1794139) (lf 1794139)) (node (lf 8121147495) (lf 134149546344456) (lf 8121147495) (lf 8121147495))) (node (node (lf 8117414155484147122316) (lf 105557411520536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869299194305118368) (lf 819740897712701468) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123709890896033) (lf 1044940126306500620) (lf 123709890896033) (lf 123709890896033)) (node (lf 139104664395965) (lf 7969840197942238478356) (lf 139104664395965) (lf 139104664395965)))))) (node (node (node (node (node (lf 155653) (lf 9335178535360133824700) (lf 7748515297854340235284) (lf 155653)) (node (lf 778267) (lf 13086916632) (lf 778267) (lf 778267)) (node (lf 1597507) (lf 981870486713958428) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005191840) (lf 1004396185324437524) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 756683911430455428) (lf 3375377) (lf 114361826410556) (lf 756683911430455428)) (node (lf 57728185999369) (lf 107214866939962) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906611341) (lf 95663149187118) (lf 15906611341) (lf 15906611341)) (node (lf 132506789404841) (lf 14966931530) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10035389081661512728588) (lf 3473729) (lf 7748515317645549535288) (lf 10035389081661512728588)) (node (lf 133053390676114) (lf 756683905725431824) (lf 133053390676114) (lf 133053390676114)) (node (lf 64327672045651) (lf 1135030259721961524) (lf 64327672045651) (lf 64327672045651)) (node (lf 70926084186217) (lf 1062958370959122502) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 48929945346069) (lf 3211625) (lf 48929945346069) (lf 48929945346069)) (node (lf 105565532897448) (lf 100059182432280) (lf 105565532897448) (lf 105565532897448)) (node (lf 67626072694811) (lf 1135020364117213262) (lf 67626072694811) (lf 67626072694811)) (node (lf 7986798647) (lf 8117513223126915891208) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 873778601320824964) (lf 2105535) (lf 101166210285606) (lf 873778601320824964)) (node (lf 1826959) (lf 1008913529384468508) (lf 1826959) (lf 1826959)) (node (lf 125357547602052) (lf 10469670940) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990891) (lf 945837291984273428) (lf 1990891) (lf 1990891))) (node (node (lf 13624270987) (lf 3375389) (lf 111063962566726) (lf 13624270987)) (node (lf 10994736874783047434250) (lf 16912449571) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405666967751) (lf 123156980039726) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846266603) (lf 15839256684) (lf 16846266603) (lf 16846266603))) (node (node (lf 3422724115) (lf 3195211) (lf 9002947964452679057476) (lf 3422724115)) (node (lf 1499191) (lf 79170474770448) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 1080966172667183162) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011597586640) (lf 1004418179583852624) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 6107144219) (lf 3277173) (lf 6107144219) (lf 6107144219)) (node (lf 7010609527555859234970) (lf 12482723864) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555816989) (lf 1135030259721961556) (lf 53332555816989) (lf 53332555816989)) (node (lf 113643749955258445950943288) (lf 129751768203276) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 13221666949) (lf 8658034801) (lf 107763548586026) (lf 13221666949)) (node (lf 15100813457) (lf 107214597963828) (lf 15100813457) (lf 15100813457)) (node (lf 58829979639883) (lf 783718697629237288) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676933) (lf 1062940778773078054) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321394720901) (lf 3326247) (lf 120960238452816) (lf 86321394720901)) (node (lf 1548429) (lf 981902379597906006) (lf 1548429) (lf 1548429)) (node (lf 1513271053890756686) (lf 927841584031383604) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 139104396091627) (lf 882808887433527356) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1220629) (lf 3391829) (lf 7969939310119389642832) (lf 1220629)) (node (lf 9076653869361651925142) (lf 981863889644453904) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 1008911877701107776) (lf 119311441649815) (lf 119311441649815)) (node (lf 16309182643) (lf 1062968266563772504) (lf 16309182643) (lf 16309182643))) (node (node (lf 51129237069845) (lf 3539325) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953559227) (lf 981897974504865816) (lf 12953559227) (lf 12953559227)) (node (lf 14832853149) (lf 666607518017028104) (lf 14832853149) (lf 14832853149)) (node (lf 16846315707) (lf 91269397528596) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 127555295051826) (lf 13355901063)) (node (lf 100617059377319) (lf 13087719478) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906513099) (lf 11274977320) (lf 15906513099) (lf 15906513099)) (node (lf 15638257831) (lf 1004421475568648234) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956875) (lf 3506485) (lf 129757942218856) (lf 9731956875)) (node (lf 1071961176664227982) (lf 819734300642705424) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438002440724053245970) (lf 13825065012) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7449731119) (lf 1004418178778546244) (lf 7449731119) (lf 7449731119))) (node (node (lf 10000416900) (lf 3277149) (lf 10000416900) (lf 10000416900)) (node (lf 66524816023605) (lf 783718697226534936) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426865689) (lf 123159664394326) (lf 66526426865689) (lf 66526426865689)) (node (lf 112434528969722038816768052) (lf 101164197019656) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 121508719730843) (lf 85764256006168) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564859) (lf 92369446043676) (lf 1564859) (lf 1564859)) (node (lf 1843297) (lf 9396019212) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672121417788) (lf 6936777493816350752788) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 286739) (lf 1056863) (lf 9002902902068126203924) (lf 286739)) (node (lf 1319067) (lf 131954482479128) (lf 1319067) (lf 1319067)) (node (lf 680003) (lf 100066027552796) (lf 680003) (lf 680003)) (node (lf 942181) (lf 14966489108) (lf 942181) (lf 942181))) (node (node (lf 92368641532036) (lf 3490065) (lf 127555966140476) (lf 92368641532036)) (node (lf 11342766217) (lf 13826023502) (lf 11342766217) (lf 11342766217)) (node (lf 1062970471896088716) (lf 8264961095818015064110) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1080992019110461608) (lf 14093639762) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 114908697043081) (lf 3178821) (lf 9003002001051137835064) (lf 114908697043081)) (node (lf 64325255864371) (lf 8264898028930557345808) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158293) (lf 123157516910646) (lf 64327135158293) (lf 64327135158293)) (node (lf 13577312605488510992464) (lf 945866978798223434) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 31337759285257) (lf 3244397) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064422427) (lf 119852807651352) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510733439131) (lf 981897976518230094) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781975) (lf 6789068428839538032652) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630585349) (lf 2056383) (lf 111061815083046) (lf 4630585349)) (node (lf 4362346525) (lf 92362466721827) (lf 4362346525) (lf 4362346525)) (node (lf 12027664488512300269574) (lf 131951865233436) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1876069) (lf 990873288258060308) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 3490077) (lf 120959567364166) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 963883583041880142) (lf 15772016811) (lf 15772016811)) (node (lf 113813078204559) (lf 927837188803641390) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250155) (lf 16376127604) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570256915) (lf 3342667) (lf 8117540277710028996676) (lf 5570256915)) (node (lf 65424767508503) (lf 105562780467216) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254343) (lf 113262583201856) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986896979) (lf 1044949469739343952) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537361555) (lf 3375481) (lf 10537361555) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 1008911876090232856) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057749) (lf 9298140915524447191126) (lf 68725987057749) (lf 68725987057749)) (node (lf 113643749955257345633878072) (lf 7969822179145682452492) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 1543577607) (lf 8657969217) (lf 120957688315946) (lf 1543577607)) (node (lf 352291) (lf 548916) (lf 352291) (lf 352291)) (node (lf 12175328513094792527882) (lf 864783491727261736) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1876165) (lf 11409285162) (lf 1876165) (lf 1876165))) (node (node (lf 1187981) (lf 3244331) (lf 118761349382226) (lf 1187981)) (node (lf 129754989936780) (lf 1008926176385433690) (lf 129754989936780) (lf 129754989936780)) (node (lf 15101206735) (lf 100063611633716) (lf 15101206735) (lf 15101206735)) (node (lf 16980517101) (lf 1004418178241675324) (lf 16980517101) (lf 16980517101))) (node (node (lf 46731190542357) (lf 3424599) (lf 8117540285406610391122) (lf 46731190542357)) (node (lf 35737953558581) (lf 8855419019271705673744) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571222) (lf 119860592590926) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306159701) (lf 1044956066809110620) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 33537319477261) (lf 3441023) (lf 33537319477261) (lf 33537319477261)) (node (lf 16980091067) (lf 8053751832) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218653) (lf 860290892048072712) (lf 139103322218653) (lf 139103322218653)) (node (lf 9298289549712696230074) (lf 103364025614356) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 13745036271623) (lf 3318163) (lf 107764488110136) (lf 13745036271623)) (node (lf 127005875314855) (lf 981891933365026870) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906611403) (lf 131952670539816) (lf 15906611403) (lf 15906611403)) (node (lf 16577781927) (lf 11945893938) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222795) (lf 3178809) (lf 9002839868166017318962) (lf 11745222795)) (node (lf 63225878454323) (lf 79170474541072) (lf 63225878454323) (lf 63225878454323)) (node (lf 133605092909203) (lf 16107044916) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175194319) (lf 1004423676336767044) (lf 16175194319) (lf 16175194319))) (node (node (lf 1677910035) (lf 3408225) (lf 1677910035) (lf 1677910035)) (node (lf 35737953443865) (lf 11274616856) (lf 35737953443865) (lf 35737953443865)) (node (lf 12691900407449987481624) (lf 131956025983066) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 138554908754148) (lf 111059801817096) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 103914386137229) (lf 3489947672) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806208975238779568160) (lf 6715398554930970476572) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 106390194929471084095537232) (lf 882810539720867852) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 139105067049149) (lf 7231952420594004721684) (lf 139105067049149) (lf 139105067049149))))) (node (node (node (node (lf 1204357) (lf 974959) (lf 7969939277134040809492) (lf 1204357)) (node (lf 1826977) (lf 107212853116956) (lf 1826977) (lf 1826977)) (node (lf 1728707) (lf 8264979100320919928860) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 882786897200971796) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 2885787659) (lf 3277077) (lf 111063828348996) (lf 2885787659)) (node (lf 128104447402121) (lf 14362894422) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028331806795) (lf 837765193840148526) (lf 61028331806795) (lf 61028331806795)) (node (lf 1925227) (lf 14967046232) (lf 1925227) (lf 1925227))) (node (node (lf 7674566190327676371080) (lf 3293509) (lf 9002983988851651575868) (lf 7674566190327676371080)) (node (lf 33538930286613) (lf 95667175669776) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327403610181) (lf 105565599039546) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192107241) (lf 990902975072010314) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 48932092846089) (lf 3285391) (lf 48932092846089) (lf 48932092846089)) (node (lf 94905178124558541550665770) (lf 138546787024920) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675210) (lf 1135020364117508174) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528440295513) (lf 103363488743436) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 9463472261) (lf 1958111) (lf 120957419880486) (lf 9463472261)) (node (lf 6509830169) (lf 1135014319756378152) (lf 6509830169) (lf 6509830169)) (node (lf 127008023109831) (lf 8043708243428550230044) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852630117) (lf 1062972117538930708) (lf 7852630117) (lf 7852630117))) (node (node (lf 9887580933094851559428) (lf 3440927) (lf 114362765934666) (lf 9887580933094851559428)) (node (lf 102816082649227) (lf 1135020368882270286) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092566125297806) (lf 1008901982096457774) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930667) (lf 1004410480989077554) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12013707411) (lf 3539279) (lf 9003056050843736145988) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 113259361976336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 131954281152576) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 990907373118521426) (lf 16577896691) (lf 16577896691))) (node (node (lf 12550627475) (lf 3539321) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311931) (lf 13825064984) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441861204) (lf 9298240000213807661152) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615707) (lf 7969876222341210996748) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4765048839) (lf 17249050817) (lf 9003001993354556440618) (lf 4765048839)) (node (lf 15302197380) (lf 117660831105076) (lf 15302197380) (lf 15302197380)) (node (lf 15772278987) (lf 1080956277062271016) (lf 15772278987) (lf 15772278987)) (node (lf 7047274567) (lf 882798991828877354) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 3440943) (lf 134154512400466) (lf 1171471)) (node (lf 11142328850567594852390) (lf 1080987068958376032) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15101206673) (lf 1080966172666970164) (lf 15101206673) (lf 15101206673)) (node (lf 1941733) (lf 1062952873400983612) (lf 1941733) (lf 1941733))) (node (node (lf 83418980732527781374738436) (lf 3227993) (lf 8707908156658962727000) (lf 83418980732527781374738436)) (node (lf 35737953558569) (lf 864776894657298456) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348821) (lf 138552290541646) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727597867093) (lf 1062977062656868447) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 51131384569869) (lf 1597475) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472861) (lf 1008926169741606936) (lf 139101174472861) (lf 139101174472861)) (node (lf 794719) (lf 972852292678778888) (lf 794719) (lf 794719)) (node (lf 70926889558125) (lf 114359142055956) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 22541666230281) (lf 3211529) (lf 118759604551736) (lf 22541666230281)) (node (lf 1035927981531660455) (lf 1135014320695902262) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 15906513093) (lf 1134999473396285480) (lf 15906513093) (lf 15906513093)) (node (lf 66528037642343) (lf 12819333180) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13892968591) (lf 3391803) (lf 9002983983354093436978) (lf 13892968591)) (node (lf 92487031319406406267060242) (lf 79172890460176) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1089988771729391762) (lf 1008919572671742004) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16040911055) (lf 1098986074036666436) (lf 16040911055) (lf 16040911055))) (node (node (lf 3691175955) (lf 3514795) (lf 3691175955) (lf 3691175955)) (node (lf 94298575369917379513745432) (lf 819750793317302296) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1777878) (lf 15033368672) (lf 1777878) (lf 1777878)) (node (lf 16913440996) (lf 120955406614536) (lf 16913440996) (lf 16913440996))) (node (node (lf 8117288054694580748428) (lf 100060054863896) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11806492703664705568800) (lf 8855220867485170778140) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 106390194929471083827036192) (lf 945832893937762316) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 141304224522429) (lf 7231970434992514236436) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 1597575) (lf 2105595) (lf 9002983966861419020308) (lf 1597575)) (node (lf 1826971) (lf 927848736091652124) (lf 1826971) (lf 1826971)) (node (lf 1459221259480481796) (lf 8265006121918684200988) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1876163) (lf 909808494965243924) (lf 1876163) (lf 1876163))) (node (node (lf 5033517067) (lf 3408153) (lf 120959433146436) (lf 5033517067)) (node (lf 128105521160329) (lf 16107724912) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364644900102929465358) (lf 864786794020339758) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742763) (lf 15570108479) (lf 7315742763) (lf 7315742763))) (node (node (lf 936836693155217544) (lf 3227975) (lf 9002902928456405270596) (lf 936836693155217544)) (node (lf 11363464596172608782356) (lf 819734300642934800) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 51132995510293) (lf 131953878499386) (lf 51132995510293) (lf 51132995510293)) (node (lf 9445818464107210014928) (lf 1062972121162809418) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 84628054252200188107210760) (lf 3482023) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001394393267) (lf 1080963973643681816) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956382669815962) (lf 1008926169741606996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66528306077753) (lf 115458116829196) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 10000375941) (lf 8658067577) (lf 7305739406784581795878) (lf 10000375941)) (node (lf 10805813393) (lf 981891932828155950) (lf 10805813393) (lf 10805813393)) (node (lf 1035941177349128326) (lf 1080949679992766492) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443580645) (lf 1004410480183771174) (lf 16443580645) (lf 16443580645))) (node (node (lf 1206980094170578948) (lf 3162407) (lf 129755928952906) (lf 1206980094170578948)) (node (lf 1941675) (lf 131954482479188) (lf 1941675) (lf 1941675)) (node (lf 62128917192783) (lf 1135002771931463726) (lf 62128917192783) (lf 62128917192783)) (node (lf 1639371844329750628) (lf 1099000916571226162) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 12013756563) (lf 3162451) (lf 8117513259410799607882) (lf 12013756563)) (node (lf 135802102669479) (lf 123154966773776) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 8265069192104676802624) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880275) (lf 1099000918718709842) (lf 16577880275) (lf 16577880275))) (node (node (lf 14698373275) (lf 3391869) (lf 14698373275) (lf 14698373275)) (node (lf 35738221977629) (lf 15033171992) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101305051) (lf 122607492390962) (lf 15101305051) (lf 15101305051)) (node (lf 16980599019) (lf 9002956940865608237068) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13355786375) (lf 1157563658807279808) (lf 111062620389426) (lf 13355786375)) (node (lf 56628540137479) (lf 138546787147828) (lf 56628540137479) (lf 56628540137479)) (node (lf 129206509461643) (lf 837761895305265192) (lf 129206509461643) (lf 129206509461643)) (node (lf 6912794663) (lf 936842187357421610) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154239499) (lf 3162419) (lf 134154915053656) (lf 3154239499)) (node (lf 131403384938639) (lf 1135039060579942512) (lf 131403384938639) (lf 131403384938639)) (node (lf 50033618231379) (lf 1008911876090232884) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211047) (lf 1004413780731969604) (lf 7584211047) (lf 7584211047))) (node (node (lf 83418980840616371656237060) (lf 3490139) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524279136297) (lf 1008892084880637976) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332287348761) (lf 16107044948) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727329169461) (lf 81372987424776) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 85837127663781805736280076) (lf 927848735286345744) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516155) (lf 131949449314328) (lf 516155) (lf 516155)) (node (lf 1843423) (lf 747674510333100044) (lf 1843423) (lf 1843423)) (node (lf 68726792364093) (lf 127553281785876) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 9740061028098951421958) (lf 3178765) (lf 134152767569976) (lf 9740061028098951421958)) (node (lf 1384489) (lf 963877535123947578) (lf 1384489) (lf 1384489)) (node (lf 15906513037) (lf 1080956277599633448) (lf 15906513037) (lf 15906513037)) (node (lf 13282196226605860044900) (lf 14966882372) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 44531361898509) (lf 3350935) (lf 8117414170323392626744) (lf 44531361898509)) (node (lf 133603213598867) (lf 702640710196887568) (lf 133603213598867) (lf 133603213598867)) (node (lf 48933972369477) (lf 131948912214068) (lf 48933972369477) (lf 48933972369477)) (node (lf 1974385) (lf 945864779774967878) (lf 1974385) (lf 1974385))) (node (node (lf 12282159239) (lf 3228003) (lf 12282159239) (lf 12282159239)) (node (lf 105565532897448) (lf 1008901980485435416) (lf 105565532897448) (lf 105565532897448)) (node (lf 51133398278219) (lf 16912449656) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147479) (lf 6936804508817045258248) (lf 8121147479) (lf 8121147479))) (node (node (lf 8117414157133615890572) (lf 105557613084696) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1153027620231151800) (lf 837755296490618908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345441489) (lf 1044912086343999500) (lf 141302345441489) (lf 141302345441489)) (node (lf 9445872513900345131228) (lf 8117414150532183326740) (lf 9445872513900345131228) (lf 9445872513900345131228)))))) (node (node (node (node (node (lf 90119) (lf 9445872510601273245884) (lf 7969876226739257507860) (lf 90119)) (node (lf 188431) (lf 117660831105048) (lf 188431) (lf 188431)) (node (lf 565315) (lf 1008892084880834588) (lf 565315) (lf 565315)) (node (lf 9445746397716005126304) (lf 9932627988) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 79174032212100) (lf 3408145) (lf 115461338054716) (lf 79174032212100)) (node (lf 1333096278779019272) (lf 1135014320964337722) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1062970472298791108) (lf 1008901980485484590) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 132506789388457) (lf 13959299135) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10035389081661512728584) (lf 3506497) (lf 8117450199120411656248) (lf 10035389081661512728584)) (node (lf 1089973376620322962) (lf 6862945479326081286160) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 51132995624981) (lf 105565330604086) (lf 51132995624981) (lf 51132995624981)) (node (lf 62129722695761) (lf 1098987168514752575) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 31337759301641) (lf 3309929) (lf 31337759301641) (lf 31337759301641)) (node (lf 12886417576) (lf 105557411659800) (lf 12886417576) (lf 12886417576)) (node (lf 104576584825608357357961242) (lf 8265105228598277226574) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986667575) (lf 9002983960264349253640) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1089541) (lf 2056439) (lf 103365233573926) (lf 1089541)) (node (lf 8191210140627507527822) (lf 1080971123422527516) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 117658213859356) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 1004418175557320724) (lf 1925315) (lf 1925315))) (node (node (lf 11476885643) (lf 3391773) (lf 114362497499206) (lf 11476885643)) (node (lf 10994736881380117200906) (lf 16912449603) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912858267791) (lf 131953073193006) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906726091) (lf 15838576735) (lf 15906726091) (lf 15906726091))) (node (node (lf 5570207763) (lf 3244363) (lf 7969939303522319876164) (lf 5570207763)) (node (lf 31339772796967) (lf 1134986279256490000) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400518164) (lf 1135009369000935482) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1990771) (lf 972891875097378896) (lf 1990771) (lf 1990771))) (node (node (lf 6107127819) (lf 3309941) (lf 6107127819) (lf 6107127819)) (node (lf 9224227824150620029098) (lf 12885426200) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605909) (lf 138546787582036) (lf 68725718605909) (lf 68725718605909)) (node (lf 113643749955258445950812216) (lf 134149814779916) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 1613957) (lf 8658034785) (lf 114360618450986) (lf 1613957)) (node (lf 15101075617) (lf 107214866432052) (lf 15101075617) (lf 15101075617)) (node (lf 50033081278475) (lf 95668786282536) (lf 50033081278475) (lf 50033081278475)) (node (lf 1941733) (lf 1099000915765919782) (lf 1941733) (lf 1941733))) (node (node (lf 9731940485) (lf 3375401) (lf 127557308317776) (lf 9731940485)) (node (lf 1941693) (lf 1008923977362178134) (lf 1941693) (lf 1941693)) (node (lf 1513262256791076880) (lf 100061195714612) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16980484331) (lf 1004410481660166204) (lf 16980484331) (lf 16980484331))) (node (node (lf 15944596496403) (lf 3424597) (lf 9002956978249003581520) (lf 15944596496403)) (node (lf 9076653869361651826838) (lf 1080943082922999824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 1080969471739166784) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056519836713138) (lf 1062972122102333528) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 33537051025421) (lf 3359103) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557187741) (lf 1008919572671741976) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103053766813) (lf 1004384089891045384) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250203) (lf 93468420816916) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 13356032135) (lf 3227907) (lf 129754318340146) (lf 13356032135)) (node (lf 96218610196615) (lf 927848737836482614) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027415693) (lf 117659019165736) (lf 14027415693) (lf 14027415693)) (node (lf 16040911047) (lf 1004423674591936554) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956871) (lf 3359031) (lf 134155988795496) (lf 9731956871)) (node (lf 1466419) (lf 837748699420622864) (lf 1466419) (lf 1466419)) (node (lf 102158438020455122562727954) (lf 688180) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 110620845065368920025317422) (lf 972885278027612228) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 85771907383428) (lf 3342685) (lf 85771907383428) (lf 85771907383428)) (node (lf 31339638497305) (lf 92362466721816) (lf 31339638497305) (lf 31339638497305)) (node (lf 66526963769369) (lf 14362280022) (lf 66526963769369) (lf 66526963769369)) (node (lf 112434676543674628493180980) (lf 103363220307976) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 88521223348365) (lf 85766403489816) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564855) (lf 756690504942682140) (lf 1564855) (lf 1564855)) (node (lf 53332555800657) (lf 14966423564) (lf 53332555800657) (lf 53332555800657)) (node (lf 139105067245805) (lf 7969795161945964691476) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1007735) (lf 9002920916466635718676) (lf 77978150488493595035746308)) (node (lf 1319063) (lf 13087211544) (lf 1319063) (lf 1319063)) (node (lf 1614019) (lf 7084387479601361141788) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 1004400583371014164) (lf 876647) (lf 876647))) (node (node (lf 1138699) (lf 3522833) (lf 129754989428796) (lf 1138699)) (node (lf 15637749927) (lf 688163) (lf 15637749927) (lf 15637749927)) (node (lf 1062970472298741900) (lf 819750797746552878) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 128108541542568) (lf 14966997074) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 114909770817677) (lf 3195205) (lf 7969876248729490063420) (lf 114909770817677)) (node (lf 33538661834773) (lf 783705503489703952) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133264076869) (lf 131953610063926) (lf 51133264076869) (lf 51133264076869)) (node (lf 13577380161132323242064) (lf 1004418179181199434) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 48929945329673) (lf 3309933) (lf 48929945329673) (lf 48929945329673)) (node (lf 67624059232299) (lf 123151745187864) (lf 67624059232299) (lf 67624059232299)) (node (lf 138003407855819) (lf 9298140911126400680014) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577781943) (lf 91268860657676) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1409392645) (lf 2023663) (lf 114360350015526) (lf 1409392645)) (node (lf 6509830173) (lf 92363473453096) (lf 6509830173) (lf 6509830173)) (node (lf 12027736546106338197510) (lf 10469965852) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315726437) (lf 1004423673115541524) (lf 7315726437) (lf 7315726437))) (node (node (lf 1155085) (lf 3522845) (lf 127556637229126) (lf 1155085)) (node (lf 12550758539) (lf 981897981551394894) (lf 12550758539) (lf 12550758539)) (node (lf 131405532684431) (lf 95665565368366) (lf 131405532684431) (lf 131405532684431)) (node (lf 15772246187) (lf 16375513183) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570453523) (lf 3359055) (lf 9002983993249698086980) (lf 5570453523)) (node (lf 65424633258023) (lf 864770298930003984) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106488855) (lf 12885590080) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986896947) (lf 1062963868517261392) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537361547) (lf 3424633) (lf 10537361547) (lf 10537361547)) (node (lf 1548349) (lf 1080969471201902616) (lf 1548349) (lf 1548349)) (node (lf 53332555767837) (lf 9298167937122211463254) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056315) (lf 8117396131735627300876) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2617319431) (lf 8657838145) (lf 127554758180906) (lf 2617319431)) (node (lf 417827) (lf 1597492) (lf 417827) (lf 417827)) (node (lf 12175328519691862294538) (lf 11274715176) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1892455) (lf 14966669354) (lf 1892455) (lf 1892455))) (node (node (lf 10537246853) (lf 3309867) (lf 120960372670546) (lf 10537246853)) (node (lf 1433647) (lf 1080983770423492698) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 1135007169977434164) (lf 16174948559) (lf 16174948559)) (node (lf 16980517101) (lf 972880879981101116) (lf 16980517101) (lf 16980517101))) (node (node (lf 46732801155093) (lf 3490135) (lf 9002984000946279481426) (lf 46732801155093)) (node (lf 31339772813353) (lf 783712100156669976) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061472918) (lf 123159127523406) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306159669) (lf 1062970465587028060) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 33537050976269) (lf 3473791) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021021) (lf 138546787287064) (lf 139100906021021) (lf 139100906021021)) (node (lf 16980353181) (lf 882780300131205128) (lf 16980353181) (lf 16980353181)) (node (lf 2072701) (lf 107762072190996) (lf 2072701) (lf 2072701)))) (node (node (node (lf 22541129293831) (lf 3326211) (lf 108863999754296) (lf 22541129293831)) (node (lf 100617059360903) (lf 1008913531129298998) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832722061) (lf 11275272232) (lf 14832722061) (lf 14832722061)) (node (lf 15503777959) (lf 12819251250) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892706443) (lf 3277113) (lf 7969840214434912895026) (lf 13892706443)) (node (lf 92484965266054652776169490) (lf 963849490866044944) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 133605361344659) (lf 983092) (lf 133605361344659) (lf 133605361344659)) (node (lf 16175194287) (lf 1044942872669577284) (lf 16175194287) (lf 16175194287))) (node (node (lf 1677910023) (lf 3440993) (lf 1677910023) (lf 1677910023)) (node (lf 66524816023593) (lf 963862685005709336) (lf 66524816023593) (lf 66524816023593)) (node (lf 15034163414) (lf 14630715482) (lf 15034163414) (lf 15034163414)) (node (lf 16913441010) (lf 114358336749576) (lf 16913441010) (lf 16913441010))) (node (node (lf 121506572181645) (lf 4496719896) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705601592) (lf 95667980976156) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 106389051217826615441096736) (lf 882782499154460684) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 141304224719085) (lf 7748461254658811691028) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1597573) (lf 974943) (lf 8117513229723985657876) (lf 1597573)) (node (lf 1269911) (lf 878301993364799516) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 9297996768450533867548) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 1004410478975811604) (lf 1892581) (lf 1892581))) (node (node (lf 5033271307) (lf 3293461) (lf 114362363281476) (lf 5033271307)) (node (lf 12416524425) (lf 14631329882) (lf 12416524425) (lf 12416524425)) (node (lf 61028331806791) (lf 8264979110216524578862) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449976939) (lf 14765514844) (lf 7449976939) (lf 7449976939))) (node (node (lf 936828446616682632) (lf 3342661) (lf 8707854098070271393852) (lf 936828446616682632)) (node (lf 64325524332597) (lf 8043564121643404345360) (lf 64325524332597) (lf 64325524332597)) (node (lf 48933972254741) (lf 864793388674187322) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192074449) (lf 1004423676739420234) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84628054144109948558278664) (lf 3375473) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 94905178124558541550665754) (lf 837769590141796376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8191345281055680184474) (lf 981902372551442516) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528440295481) (lf 107761535320076) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 10000343173) (lf 1827007) (lf 127554489745446) (lf 10000343173)) (node (lf 4362346513) (lf 878301994572759086) (lf 4362346513) (lf 4362346513)) (node (lf 118211393151111) (lf 8265069172313467502620) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315693637) (lf 1099000914557960212) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887580933094851559428) (lf 3473695) (lf 115462277578826) (lf 9887580933094851559428)) (node (lf 1053944579064422538) (lf 117660831105108) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8781650092566125265038) (lf 9298167915131978907694) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727060930661) (lf 1004413779524010034) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14161191059) (lf 3178833) (lf 9003074065242245660740) (lf 14161191059)) (node (lf 101717107957927) (lf 9664364560) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151174) (lf 12885884992) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846332147) (lf 1004423677276291154) (lf 16846332147) (lf 16846332147))) (node (node (lf 14698111123) (lf 3187075) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504349) (lf 688152) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839366271999406669852) (lf 1135039055815180400) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389615675) (lf 9002893890470824935436) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9597689991) (lf 17248952545) (lf 101167015591986) (lf 9597689991)) (node (lf 1368103) (lf 119859854393396) (lf 1368103) (lf 1368103)) (node (lf 13893197963) (lf 1134999473396023336) (lf 13893197963) (lf 13893197963)) (node (lf 7047274535) (lf 1004410480452206634) (lf 7047274535) (lf 7047274535))) (node (node (lf 1140973579) (lf 3457327) (lf 120960775323736) (lf 1140973579)) (node (lf 11142328850567594852366) (lf 123158389522528) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16174948497) (lf 1135009369000722484) (lf 16174948497) (lf 16174948497)) (node (lf 2072813) (lf 891820484734795844) (lf 2072813) (lf 2072813))) (node (node (lf 83418980840616371656237074) (lf 3277145) (lf 9003074076237361938520) (lf 83418980840616371656237074)) (node (lf 35737953558553) (lf 10469212184) (lf 35737953558553) (lf 35737953558553)) (node (lf 66526426882133) (lf 14362001492) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727597867061) (lf 1099008064269221996) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85835946946058649289785356) (lf 107212047581200) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091037) (lf 1080983764853276696) (lf 16980091037) (lf 16980091037)) (node (lf 778331) (lf 990866691188293640) (lf 778331) (lf 778331)) (node (lf 68727329366109) (lf 115458653700116) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 9739988966106397196292) (lf 3260681) (lf 120958627840056) (lf 9739988966106397196292)) (node (lf 1035923583082487942) (lf 13087752250) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027366541) (lf 8265105207707556298792) (lf 14027366541) (lf 14027366541)) (node (lf 62129454243881) (lf 14966816828) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7600842263877932630150) (lf 3440955) (lf 8707854092572713254962) (lf 7600842263877932630150)) (node (lf 102816619585683) (lf 1134986279256260624) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089990970752647314) (lf 1135020364117164084) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16040911023) (lf 1099000917779185732) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838921751) (lf 3539297) (lf 5838921751) (lf 5838921751)) (node (lf 94300641436780481776877592) (lf 864786790262095896) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 15034163414) (lf 138553498501216) (lf 15034163414) (lf 15034163414)) (node (lf 2023543) (lf 127552476479496) (lf 2023543) (lf 2023543))) (node (node (lf 8117414157133615939732) (lf 107214597963800) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557171361) (lf 783712105122873372) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709890961617) (lf 972854491702034444) (lf 123709890961617) (lf 123709890961617)) (node (lf 139104664527069) (lf 7453331363877431509012) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1204363) (lf 2105591) (lf 9003001981259928535060) (lf 1204363)) (node (lf 1237135) (lf 107212853379100) (lf 1237135) (lf 1237135)) (node (lf 11953940565910645915652) (lf 864776898415689756) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925351) (lf 1004413777510744084) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3424537) (lf 127556503011396) (lf 11476770955)) (node (lf 1044936279962468488) (lf 983075) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644900102929432590) (lf 113261375242286) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960523) (lf 15570108511) (lf 7449960523) (lf 7449960523))) (node (node (lf 1204243) (lf 3293511) (lf 8117477227315245695044) (lf 1204243)) (node (lf 11363716799950966136882) (lf 837748699420852240) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 64327672045589) (lf 12483231802) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153054011731837160) (lf 1098989367538040895) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 84628054252200188107194376) (lf 3506545) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001394393259) (lf 100063611633688) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810525) (lf 119854821228628) (lf 1810525) (lf 1810525)) (node (lf 66528305946681) (lf 118756651761676) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1155205) (lf 8658067569) (lf 97867943788586) (lf 1155205)) (node (lf 12953329821) (lf 1080971124630487086) (lf 12953329821) (lf 12953329821)) (node (lf 1035945575395639430) (lf 85769960718364) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 1004411579695415334) (lf 15638241477) (lf 15638241477))) (node (node (lf 1206980094371930116) (lf 3211559) (lf 134153975529546) (lf 1206980094371930116)) (node (lf 12684976269) (lf 8053751843) (lf 12684976269) (lf 12684976269)) (node (lf 53331750412305) (lf 837769590141796404) (lf 53331750412305) (lf 53331750412305)) (node (lf 1639378441600868458) (lf 860290895269298232) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 14161240211) (lf 3195219) (lf 9002956974950468698186) (lf 14161240211)) (node (lf 135801968418983) (lf 131951059927056) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415315) (lf 1008911876090396736) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880243) (lf 990910671653404760) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286173) (lf 3416479) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 16107044888) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103322218715) (lf 122608700391487) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599003) (lf 9002983962463372509196) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11208351879) (lf 3162371) (lf 114361155321906) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 138551552344116) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478159274122) (lf 8264979106917989695528) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040927463) (lf 1004417077522071594) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301723147) (lf 3326259) (lf 127558113624156) (lf 5301723147)) (node (lf 855780147877691534) (lf 138551552344184) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 50033618214931) (lf 1080969471201902644) (lf 50033618214931) (lf 50033618214931)) (node (lf 7584211023) (lf 936856481008582724) (lf 7584211023) (lf 7584211023))) (node (node (lf 85771907383428) (lf 3539291) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279136281) (lf 1080949679992307736) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426882073) (lf 983124) (lf 66526426882073) (lf 66526426882073)) (node (lf 112434676557187077582389332) (lf 91268592222216) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 86322065875085) (lf 107212048072720) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 1135039055815114776) (lf 516151) (lf 516151)) (node (lf 1827035) (lf 860280996711710732) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419804) (lf 129752305074196) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 9740061028098951421956) (lf 3244301) (lf 107764756545596) (lf 9740061028098951421956)) (node (lf 31338833174537) (lf 981891933633462330) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906611397) (lf 819750793317351470) (lf 15906611397) (lf 15906611397)) (node (lf 13282160193960349040680) (lf 13288333382) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 18143082815497) (lf 3375425) (lf 8560136028093227171896) (lf 18143082815497)) (node (lf 102266796662930) (lf 7084252365015470014480) (lf 102266796662930) (lf 102266796662930)) (node (lf 64327403610195) (lf 138546787287092) (lf 64327403610195) (lf 64327403610195)) (node (lf 62129856946281) (lf 1004421477447696454) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429642887) (lf 3309923) (lf 14429642887) (lf 14429642887)) (node (lf 105565532897448) (lf 1080959575597105176) (lf 105565532897448) (lf 105565532897448)) (node (lf 67626206978123) (lf 981897974504915022) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121147447) (lf 8707691939896383438856) (lf 8121147447) (lf 8121147447))) (node (node (lf 270359) (lf 107215269134360) (lf 270359) (lf 270359)) (node (lf 9445602264933595545760) (lf 864776894657495068) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123709622460577) (lf 1062926485121916940) (lf 123709622460577) (lf 123709622460577)) (node (lf 9445872513900345131196) (lf 9002857866071852417044) (lf 9445872513900345131196) (lf 9445872513900345131196)))))))
set_option maxRecDepth 524288 in
private def p32257 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14e2950c8470ac216bc94a822f12ee076c457c90b115d4a1611d9284a53f06a43dc84dd0b0d17d62ea85f4884b00ec212529d8cca1a3a94dc6eb0dd218aa94cc5d5108e23343d1929792de26be4d889aea52b175411785af0be14a4e332868aa523402c897850122554a3e80f91310a164542946c81f104e1ff2945c407006605647c2841e89eb1d1427a5289a1463f8428590d489eb050427a5287978201d45a052858baa213c2f891fd07e50ea61f283a8810b00e402d808491a323f44685283826e13da940c017003a021293fc5e10bba15ca93ec05b04f149ee2ef85e109e149e6336866910710bc612782f0a4ef105409b84f4a4eb1f041d452738d3a09348eb527190aa0ffa5cdc41509e90d565cd8355174d49be32a80510d0201ec936c98710f325a443c511d8822198c21e4997a23a4484249912491a71c444cb88d2a4d7036416c465b8cb61cbc197861504c221c44c043ab87ca0eaa934c3e50f820eaa933c1b103f1499641e87570fc50b961f482e4a4c70f8c11f83faa4c318cc340525f85c21bce37b86f30c554976295856a8837101c20d525b849a025415352598abe15746ba440390b6100a92bc633083d3386145834504f533367b281011f2533067e58f65031e41d25c9c34d172633846608371199933861ab835f19c12e4e1a68b93170a0d645c35255907e1f8a929d0290506427a928c3e50e6e1cec1d6519788161a8c8cb924aa49f00c4210524d87ca1cdc39d83a6a497093404e82a6884318dc21048cb8c6e1a74203824d012a00c415388cb084124564b48914a49319340238254a48f192c3b6489792d2225a922c7fb0edd3e2620381d1237a47b47c2c917113323f444c4f819f0a3e242848f80a487186430d87cca2f319bc8bc524182a2076a466c5610be123061f1885b048e0ffa445c85b09aa181a3c1c855100505d626182391096175437083e101b20e244b589711392267445888d3138e222c4cd923d05b20414083870f0e220a8432b804f012a00a434e862f054e233c4668969135621ac4be88c1001e185413081750f06082c40d81a10f5e0eaa91fc85b048e100291ec6e107c2036416b523b87aa48e642a8400a46f210c1f852358baa212c26185f2a467090c2005231880e18dc20e522f812a477a8d0c635234148b620885e30bc21102304c85b0c1148ae0c7851902b1237604e82a4823b26dc46e4117823a084408b522980860952304c5dd048e1822913c0eb022948960a084f886670f7c1995223805a107403b922190ea243a8fcc3db23f1487e016841ca43b0cdc8bc521b804a45f417d8344a43317848bf8025035a089a90bc9c911a548562ea85f303b2484e4b69211937e229a907c711132e24ba906c7bd0f7618aa905c3e30805482631e868aa40f090c08e5205834a1622901c6e10e2112d62f180f5096948060748116a3ff175411d91f90be647f6483897392ea25ca8fdc3d30ffd47e611d83f4a3ef00f48d38024a3eb1ee40d48396a3e71d140a08302a3e303a48f7c243022507f639a877083f707ec10681fca3af18548eb86c0a3db0c4c290812502b547ae32e8055086147a605386230c3e0adc0da802490eb26e443a51e78dde1c8a8f2c7c11071478e0218166a3c31f5c36051df8052040405c51dd90c224328edc3890609476630a91d7931226dc4bc51d581f2021a8e9c69b0d79474634e86bca39f1f6430551cd8072021a8e5c41d23931b048e3c911131b26ac4c651c58fb21d9a8e0c1bf02c1232e8e088ca90d321a44d28766a3871e440c083449247248c8e0c9b7121946fe00c8013010d46f631c80330a4210828ddc50d024e056a8dcc791030215328dbc22f041617c445889c912d5221e08389bd137e221a44ac995112946d649189b710f946ce4508975136546c626791af8dda1c8a0b4c211041e0b94417834682c71bbc172408d82d200540b1408b811a004404546c38bba182219dc33b0d7f018c13c460b8d86182c35f4725a34e057a390c72110421c928d6c69b0d81469e0998131044d22f646e89b71345201e34091a7117912d637c84b485c70fa41714805900a207440348c58bc612d2438c8711189247e4b4891ea35719342078027084946468c888caa353206c38889c7132f27244cb4919936e248a430c8611231469e4db8982a34b26dc46551a3923624928d0c7d90d8123c643888f0928721a44a1519f8caa10ba4c2c68110cb21944c2519d8d0218443af491b90ca246a8cdc4cd0af146663cd8fa6a32f113443688cea32b1b048c9c923232326dc4c4518f907e1c4245fc9b9117d24ae7ca82c71f490b7e1f482de90db21b4495518d936e22f2476c8bd136e23b28c5c40f084946264d588cca30f195c3405185826e059a8c1c97123032674445517f82f605fc012517d82fa05e4012440187c610028bdc7bf036616628bcc06704f145de1e3823f0801342647989c913750fce1ed83f2976304d418147758102020c012476f8eea186c3b7434d869a2ec41b5835317312ec61a68d0906a22ec21a6c365069a0d8c5cf5175826a45ce39d8302a2e3083c10b81f8a2df084410c81f8a2db209440e82af075545ae412881d03620ea28b4d08f0e0e42328b3d0670e0e41928b2c36306ca283a8b1c05f00c6089a8b0c823103a06f42cc515f807a059a8aec4070a2e106a8adc23b07e1) (ReplayFast.packedGroup 6 0x162298cc4530b354c261179308a62f114c98ac1bd0f96166a405c14d03b51c4e06681188e1b1c4c405870ca62721341f95311911a241a987c0e905c54c3642783f2a61700e412a5309a46a484c0ee530792e62362982c84f07e64c0e8fe85f2a603036c24e52ff81b64a8a97ec63d0d1d4bee4cd8710a5f34ad43b452f79212268297ac85f12194bce12284d50c0d4bc601c9290913b484444e52efa5ca17d2976c34b03394bae4508906a5d306943da84dd0b0d4b9e2f992e592e6267a971c6ef05c54b8637c82e2a5bf1b9416c52dd8da246ba447c107111e1c4296dc03901114b664a18912a5af26944c052d58fca4b4e4d2896ca56f48d4951d183020d100e1f18402a53f172c3035299922a22da468c8d111714a463208254a4d741ec820906d11963e4a92fc97b12d5495e02b8059044d48de43588b6a457082c4bf488f911e2682911c639256d487e06d8106a43714247e748fb91f625da90ac1410e8a0c12902cf790c6e3da28ffc01123db006c0b351e18fc618d43f2417587ca05d216ec3e905b933866708276a3970f9c90d51b78baa46da8cfc40723954676318919ca32f1df4951515d8ac24a6232dc24b0cb5456e1f4925e9f1308bc90a49d3880e488a4e8c3572521273e015922a919b211c46649cd8c6a47824e5c3db23fd27262eb929e938f00b492b49bf813a465a4dec3e124d5222e2ee888a93730f6c91b4421880e10824dbc407243d26c60198f8891bb1a8c46e49ab90b21c8a4cec5d7240905a6109816892eb10248cf4969806647b2177c24f05dd0fd61ed83f485af0f8416b42a7849a0a9a152c24d0549114620584508be717542f9442b881210aa218c40908610cd61ef833484c3092c130425f8496097a131c24b04c50b661f082d8889b102c226433187be0cc21cac3dd07290b561f082d485eb093c17a42f3849e0bca4aec3db22b50fc61ed83f087df0f6c1f743ed87b60fb220ec4070839242e019915c8833101c20c44e5881a1392216c409085910be204842e8867102421944e1881a1382274c40d09d1138e20684e28b13175c2c4449d8bb61272458c90b11612426485890891f7242c47d48db9216236a447c90b111d082e4ba820a915b25d4456493392ea24ca47ec97512b922364ba888c914325d4450400f91fa003a441c8fd110521ee47e887a91bf23f446f486b92d221aa440c9691101266e4ce899a9263267449848d7933a235a4a3c9b1128d238e4d888e2929b26c44a649a5937e26f24adc9bf12b525164df894491eb26fc47a497b939225ea437c9c910dd25664e48958929327244a4492f939224ba479c9c911e5239e4e488e6932b26544d24965932a25924abc99512ad23be4ca88ee835726ac0d549639356258a49dc9ab1275249e4d5892690ff26ac43f46e793721b9a4a9c9b912a524e64dc8938917726dc45d485f936e217a49ec9b71279206e4e7881a9327274c40d49819396206a4bfc9d1103525f64e6881a92f7271c40d46e793261b9a30ac97d0c2925e64bd8614917725e430a48b99302185245bc97f0c29082e45c820a916b22dc10548b19176082a451c8b5041521be458820a8357228c0d5400f90de003a435c86b001d219e433800e90c7218c007485f90be003a453c22f0baa17cc4b689bf114e068c0ed89bd0f6e1f8c4b589c911e60c4c1cb439387ba0e4a1cbc3dd072d0e661ee83988b0f175c2c345378bb214da29cc5d90a7114ee2ec853a893f176c24f444b8816112a227c40b089d1126205844889cf103427345f18baa17c22f6c5d50bd917be2ea85eea55708ec9554425881e1092042c28d010949c61f192708807091c201527587ca49d2941c41525054876337921ca46b08e491a51f9909e47e2925c6a3249548963a29224a37b101c8de51f587ba47d28f5c40923d5058e1f481628c7f18fc8c5517b8b8e45ea170c3e905c112e62f184b88b2b177c2ca445f8826117a259c5e3096512c62f184b0896f178c25b434387ce0d0a1a3c3e7068d0d261f3834889e3105427843ad87ca0eb21d3c3e5074d0e961f283a489f3105427c44f3882a13ca21fc411087d15462f085508a9f17842a7454d8bc215321a0c3e706810d161f38344a2ef0f948bb443d882210f221cc411087110ee208843a89ef105427b45498bc215222a5c5e10a950ff61f183fc87ff0f8c1ff43fb87c60fea302c5dd0c0916762ef859c8b33177c2cc45978bbe165a2cdc5df0b35180e2ee86028c03177430046078bba181a220c411088149ee20a927aa5a3192c914523b847e48ea8dcc5e12371470e1f391c2a59f18f43b652cd83324b2e4b7889f9362227a459c8b304154b26019841ea58f056c962cf85083d4b0e310876c929f25d44a748e9936223a2960c6ef0e3d4afe03a8f64a57b06c40f952bb84e609d400892b98c2e095295bc765083e4ad648a89a6a567049494552b1847e1002957c897134d0b7641c82dd044d1106033866f08814ab607880ed0049107e203841ea557175442785f0a5533f6c84581cf1f4145b60dc916c86af0d5c27f85190a2a4012683c3b325510d5e1ab850d0a12401a1abd0150a42449a1aacd0706aa2db41ab8c5886ab0db41aa4d07974e341c1ad8c6089eb105427a52a98b5e4a12953c1a303b54a962869128a547211c2ec929f09ba25644ad89c9137e25ac4a588cd03fe)) (q (ReplayFast.packedGroup 6 0x526629e843f80ba10faa4bc09d0d46113aa4ac0970179524e2fb8570a9231e6c28c8764a91f23ac4508198a91b1ce43b5548b87ca0f9ca44c1410e8a0c1aa43c5f70af15216022863ea907011ca40c64d231551fe023918aa8fb1cec180547b8766335aa3cc095017951de00f8164a8eb1f3c3b954738d3a496a9a4c045269151c631e8770a8df1fdc3b74bfd97fe2ff41da8c0aa8db1954a35c051086151a632a9260a8cf14f493b54658e6604bc2725463826e0592a30c1bf07b1517e022918aa8bb1924212545b8e561d92a2cc7392505515e1f383e306f9515601c94538c960952a28c3e507ce0c0417f861b002a0952a27c6e10e1d50b62af942ca89b0f743db897aa897512c66c83b519a1512e1dc83bf1a294cde4268237266d2cd6a258b351a9e130459e4b35898612f459a544b967e354425f8d72a893300467883bb19a113b6310843d09da15429b4c74326d11f963db87e4a77f009495693be84d30b8c17282ad04d218aaa23c2111189511610b859ca6db038c9b65443903e20bc38f49318472036c49885f4a883013c016807b2442106aa1fc1bd0f9616629f0c84127c150f607280e700494c8e4299322a6234c441fa543b83461edc1cb54398b9250e29e9c24727a550e642986d7079a200aa1bc78f069150d642085a30be550ce1208604a8630f44200542f8b620772a16c1730efa14e2a15c8e911ed4cae1dd932aa3ef266c455409f813e47daa03d4071af150661af9418a8530d7c0b8877f0669509e5de9259a4b23592a0ad415178150963be941b136625cc4a785f5284707fc29c54218302154296ac7b525a9507ea0e8d670ace2ee2a0ec55b0aba2f02a0dc77d0f4d50660b89340835b06b40f9413b827e04ec11354178ac6357aa0ac561176d504e009801901114d0642382350ace4d02a08c7b50b4e4952a07c233077e210c1b183f0a81b06c41d5540b968235e42608d52a81306cc22c859aa50b16b42b19284a80f12f46a954039682500c6bc54058c72107495a875ea7ab05dc9ea5403898635d29d7d3af08394c3611d930ca80335d45a084bf1aa54ffe39d8770a7fb08dc91e884d242e23fc1fa4693834a16a492046918d22185c34953518dc2036445288ab242e46044cd9350a7f7117c24653f981b608ac25f935527ef460c08253f582ee1e1c10588eb0665458640e9160a6f74dec0824185847217540838885230221bc4b881850be94fb69f681b705fd4fce0278260a7b31be49ec53f1843e0d229f6d1f327da0c029f7c14b0452076a9e4d3c903b54fb63a18598a7d700dc0434931893a24c44b8526781a60f2c93351f585d247d29f4c8e306454f8e2d6823527c54f9e09a82fea7cb06042a753e38ac64f862f893dfa5a61f8a9eec3d1247d4b5642092d484df0b94133826f07054f6e20a84130b2d4f6607a82e4a7af081c08353d58f0e0cca8f6d1ed010d4f4622993d0913b22740eb4935916224d29e9c85b0c0d4f4640e88210b364f3e10c88c49a531edc3da8d28a6970dec905881f10424d2a9e6c3c5247d4f2e4e281dca79322b447c532b83461edc99581dca78f227c45153c58c6610729e1c04f0cae48da9e0c9c50fc5229e2d888a6a77f0aac17153bd834a161a9ddc86512f14ee6231859ca6970994172821f068d45860de934b22c14ede3378067087d4cc61e29330a76b0aa4970c0f525c14ece05c93b19106245a9d7c681275b219448753ab80d6095c339829ea7532e4c66653a78da226aa913c0cb244d4dae1f2936aa74b00dc92b8024a21f44547fd8521221d4e8e44f890307e94c663df9318a74306cc2e081f8a60b08ec982539f826a05929cec6190c4a1dc29c3c2af270d4e3e368938f25e21c829cdc14d03b14e664ad896ca72f01d4083539587e607749c9c8ad120d4e4606d8104a71f0a6c390532590a64c929c6c5cb24cd4e2e320829924514cc699882a908020834108934ea7130844200538785ee00929c2c6410d1d4e0e42c9232835f06b40d78774a433031490c534d83464d329c0c1ad035e00929a6c3bb26994dfe1219238a6fb06cc0fc537ba30222d29bcc5f52596067a9bbc81f104e200a9bac88313214dce42987c110054dc614792d0a6df1e2441c536d8dca12729b5c7c507524da639f8838a6cf216420053658dca0b5a9b1c90726c325cc2fa535f806202f29aec05d010d4d6e35682b6a6b31f241d553578782210c1f946e387761b8a9aac5b1108217ca998c2a9103a20841d5821926614d4e4b8899b230225ac90b80d90dc24d4690189bd0506041a9a7d33110520eaa9a6c7b707314d2e8f983a8a69319248c5534790ae4a7a9a2c9a512014bbe977870ea6871acc24653418bea4b2c0ce52f390a61724979533fa47a485c442533da2fa0d1a99dc7cb0b390b2e1658116818f031c06180248f0b1b4439046e38f6e068c1ee85b1108208bc2ea896b12da23cc90889a507320e5c0ed81dd0fca1f8c8f080950d3a1cac09286bd1312469408e88bb054a0bc43c286e312f54ce62619304a6031b7c980533787e64c4408253358f8a06d417e83aca66703a4998c2a905c54cbe97b870e91674844459532d88be122a995c7e5138b22bc4e2532980b609da96ad2d50be54c9e3328276a64b09042e68606a6471724303529f84824a7a990c1b30b354c7e36f849ca63b1acc247531b8f6a) (ReplayFast.packedGroup 6 0x355a6dec4df10be0124781852b1b6749fc7a04049809217842f1843a98730934350c2bd1ccd04a609486a10a0613ec5e5d27f1dd11a86a7f85dd0bc23b9428785711e6504a6057848d168a025ca7f81290afa3b943198031083e245c44180bd037e07542d58ecd0ff25492094c0af091a2d1404b94ff02523b943198031083e243448c844f0d460af47314129815e123410a821d0bbe04a416381f91d8e075461c41298bc6177c6bf85dd1b3a02bc24686430d662d1404b8749042a08742e986330062107c48689171226246449e888312ca5344aa686130d42139c094812d179630e42dd80b703f21f3c42080db04720ebc3f0877313861cec6de820a979702bc6d9848c968b53fc7878f171dba18cc0188503083e243449e8b451e3a190c5e58ded1d6e1cec36b877297973c5ca7f8f0f0a063c745e585dd1ab52f2e78b80af042a08742d185a50dae310416381f8968b02bc9a145e78afa08942ee82150bbe178c6bf8d9d1796179c24984bf1dfe54b45a24bcb8bba177c6ce85e11b2e3ca42ae8bca9b6717742ef8db31b3a16c436b8da09b6717742ef85af0b661b5c6d94e13a9fe02bc10a821d0bbe38bc70f81f51c4e15f4709954f1871384e70f8e2f29fe389c2be80af0bba177c0ea8e132aa236742d88da10ff21234324947eaaa353fc713954f89f649fc715554d8afa37b2aa5c73b2a9304d41825547852e4c2aaa2c41b122e550e4419494aa83245c44180bcaa7f51e49d88420aa7b26bc4be553b9226106a92cd2590bba17846cd855d1b4554e602a865d085d54de09a804302c954d60f8808caa6706fc0465531a59a17c2a97c923084154b6a948114aa571f5c6d0527b89e649ec00a861b231554a62f085e329ed21a64348912aa4f189427c51c5a38a245aa92c5dd0bbe31046d085a51b49548e2ef85e32a4302ac357845eaa3f1fec2e8551d8e760c12a03d4071ae914c62998531093612649154bcb8bba177c5ea855517952f2644a8913121503862ee85e31791037e06f80e110bd546e4ca875e97932f1c2ad8bc8aa3317842ef85e3087210ec30f801908bd545e36b8802a55f4abc3b355158e761dca9b2c0e326c9544e1a38300aa23542c2f9550f9f0a05524a9c953121d48de0938729246d543642686df046e130497dd2fb07e9542e9728710aa1321341f752fba5f6241292cc5dd0bc2159c92c405b80b60222a83c13709f154163239228aa0717842ef94fcaa0304d48f154ff8e7249eaa7ec13709e53a2e3958125083e243448b8913023a226474554fb882a4892a7cc647261553de02e843aa867214c2e69432a9eb1f2c0de83aaa9b718dca6d534789a64d1aa79c5d50b5a1d5446692970f4d479642891e48cff4eb433f54f18c6653be3d082810d0153b602a825ea9d71994a3e54e98c26139aa73d1d9293553963cd8568a9c70c6c0e791baa9c31efc2ca40b580da02d2a6fc101017d5376206812d29b3024c42f54d783661672a45c0972915528632a8051085d522e34d844ca8fb0cdc13c54218f821ffa9f3c65727e54e5619b8302a38b22640ac519589ca3d5e29485749de31e44a104ed3812e1a6c8ca844c9d7f162c9414e8b932a398617989691ca70eec3b34e51934e1e9a704c63d1c031ce43b84dfb845a4e526f6c12f0e66139a6f4d4a112fd378e32187729bbf023c15b4dcd831e01ea6e0c00b05e5338e34e86c099af21243d38a5d87ea269e48489b4912f49844c389150831224642483f490e321c448b482d8c220bc2412c85f11211d86a6c898f0d81096ea6b8ead04b60b146f1425ba7ce535c70083e707ca0c0431283e905fe007c15b89a71c121c9c08f86b31bda522c41688250ffe096c7298e61112e394212dc3190d3a096c3ec8e7484b70e1412583e707d20f8c6448ce3199e297412d83591176268c3b049a7a7ce38241f283e705fe0c0431283e9003e0adc393811f28a23804a6b8ded291639e429089a7058a335c74549a7880e0e141258de91bbe0a5c14c869d1b82269c6fd4cd78a42101c3598385049620b441287ff112e3afc728829705321a746e68ed3134f271c32b9298912f148401983e507c60c6c3ec91c519ae338c4d383b3112d3ace0c6928a9c033a941648de29bdb380431c86351de237b2700c3e507ce3acc31b947d1c020b247ab54db883e471c35e54d9922a46f2a6bc3e507ce51f28e2c50d0e524712759c2e71d654f9e1f283e727cd53562848764a9a71e743b249cd8d3a2732a68c0970afa113aa67c07924da19fa778c2c91de1468e32a867e9c73468c22648cf919e2204a3c4385a98e38e41f383e31ce60a2c1c254cda442107aa65c02d083e488403c54c9850a00b448b890f10f6219403d835f24c1531e1f383e31725228e47488a2a98b07c40b054c382e6506ca60d1b3033152fe32187f70ed552f64ca8764a977162c27852b38a424acaa5cc05100f552de3ce8ceea96b18943b654b38022006c0b254b180a2063403d54af86020bfc3108ef5803609ea759c3e507ce3bd4a3e8eb2a95b025405c54ab922a26daa54c6af01560ada9ddd3bb0d01529e34e88ba912f225c0ad54a58d4611329b0c28b245123ae9b088eaa94704941899491255e273aa48c63106265242a50c5db01c6082a431c91b10c552463959490a93f19bc033827aa93b065403d442b8caa10aaa4dc7070d79))) (q (q (ReplayFast.packedGroup 6 0x49fc7324837880e540c3179523049a1a7493f8f3310623d2c284924f121a22ec32b86551b3520c605788788bcf1a7404a80310bcd193e9d6926080331a7c750862f2a462d1c00c8e671cae101ca818e630a06493c489890f132a219432787290bd5193ea918ea11cd64b4413e94692a3239622f5c7d70ebd08861c488ca80331a7c73e8ea10d3e540c61f80190d3a18bc20380310bd6185439382211e7a140c39988cb1d7a0e24aa442218c9624d43b94019aa463a8441b8835044a088441885df0bc6193c32b86551172192c49a87730c4a1cec22f8019245a38fc1718ce08c2b00c4203869d049a185445d91d710fe2434a3c85b3249d17ae12680431d42177c2f18b451ea6192c49a87730e4e189430a845f10fe007c2f54c3f8d3a09343178c3f080e2d2c5a28f370a121ca494c924e987f1a74126862f1dca0f3c61f8eec968f1a7c93f8b46987f10343eb872923ad30ce05e8b4d837e478a5a3d5231d422d1c3cd8e651dd23d045a5c4070a3627348e3924e968f548c7588e4f0c963a843b887271cfa00c455fc69d049a18bc203841d121a244445d898d0cea1af249ac82b1046200c1eb808c90f314b4166486d84fa4922400c01f02cd17ae8e094788bd3245c44194ac801b00348d5852f806239f2094c5e10bbe14ba006c5e91d520034706847f025239f4a818ea10c6217aa350d27f1e6517ae7428e8f012e1ca428482c7083e39dc4868917122646944418995017a0af4727924b076e394a222d541083d04a62f4800d1d423aa423f8eb11cfa18cc09484448bd300347068e851d4218bc2f485eb0d3f0114a4045eb9d4218bc20e8e7c8bd31a6c04b85e78bba177c48b89111106263405e86c1037e15fe3e785d08a6f195c027828304bd14be5a38b4d09ba2d2a296c1f10bba177ca8f44458bba177c3fb85d1037e02f4a3c8097057a396a217c23b109e0fd48fe92aa82534ec420e40498dfa1362006c0af1d42085410e8129009238bc70f81f5001a14b471b8e2f1c2e02bc10a821d03ea154c2178e371c5e385c28d85df1ab110be2c0851b0c6200c420f8913132a245c441890d10c2025c2058db90bc2174c2ef857d0afe389c20a92251c1e093c395852f0f261e6445d869f088a25fc4a785e70a6e14e4029842e8bcf17742f085e31b0e169461945818bc2178c32b86551c06110470d452f8e561d7c2d580bc8a5b38dc7178e170a363a842ee85df1c561e6c2968d9e801b38dc0068ea08a5b368c2d28c3e89bf30bc2d28d7481c314b46d5400d8c620384713857d0e52141426f852f1c361954006452f8bc2178c21c864f001b003423a869b1c69137e0578225042a177c71184df1c3654a42f38dc689bf177c2f184931a9903862f085df24f5012609480490a5e038493f950309be177c799857d1add0386024812901c214bca81927f0b01179e08a8101167516062ee85e10bbe16047a58f3d09f636422c0c0af1d4220ac41185df0f363ccc282857d0bce11d43fe952b1e8d14be7508f210b021e6c297458189be14be93f8f1289bf17742f08d75283a359a24dc935093910a626f842910bd038693f80e0893301d405b400d8afa102ca68892910da250c45b800d09cd0f3e2f085e30cae195471e84411db1038602481291d420f3c76e8ef71dd21e6c24d84991c7a038477485dd0bc2177c6d58db10a5b15745ec40e18cae092c3cd8631081615f4772880101c21c9c30d897910ca1a0413e930a89333bdc774879b1b7e17842f184411db217742f085d30bbe178c24c449b9d423bdc774879b0a2236fc2ee85e10ba6177c2f18dd100521a8471e84411db212666a98d751ade359c24d84990bd617a42c0857f0a5e14b491546a19dd23bdc3cd86310cae0a0c0278681130e21e492c807a879f04a40248ea10d420f3c3cd8e94879f00c43198d89083e243c4328abf079d366e2f085e31c82110477f46a19d421a8432b865511711a867508f4b006218cc6c4841f121a246479086a1121e219443084070bc2177c1e787a11d86366c40086210c36367420a92251d7a093c45d8db326c2391a6d9c5dd0bbe47aca9c855b088a35aa6cec5e10bc610e47844d9b9e9617742f085df1e7a36462be8d9d0ab6365a6c4c51b0a1e3d2a55fc0310c6617742ef86110cae195445c851b083e367c6d189130b46546a45cc5e10bc6391c2208f08879f00c431984070bc2177c1e78f211e96143c20f890d12321a8445c8415244a3af412788bb1ade03862ee85e10bc611146c88d890aba038245cc5df1e7a15f46cf48018bc2177ca8346a18bc2177c309872729a2541c79e43cf806218cc41588230bba177c28d841f122626543508d9f1b46168c2d2875f1b4e30fc393872b0e5220041e795491d751a862f085df026e13e430d804304aa09f4930404982520124013803129023bb2024cf532a063cdc3948ea1168a18c478b8097081617842ef86a11ea21a6c93f8f4109fe1e6c6cd8d9f157e137c29588b90092003a350c6a11dda30e602286458c8a462a350cc392a063cdc3948b450c623c5c2058509083e243435088ba968b17842f186570caa390c2208f0282533a84a7f8e13269204a479b8eed168a13f46d9404980923c0a5a2c0af1d42384c9a48b4502523bb424680310c66025c20f890d123236f422786a18d461a826decc3929fe3cdc2058dbd0bc2) (ReplayFast.packedGroup 6 0x210445340f1887a03c416f4e1ba742019c70d52c98cba0154964825e9a2706d43ba4b299652344c571835315c9344e1af836b16392ca65948cef06a22bd2665c59f091d2f765ee8cef19960d7c5c84bdd97ba0dac1a98b9c97bb344c1a88bdca7c7313c5b6814b17c94f162e187fca75f06f41d653a180ce09da9bcc04f233d4d8e3bf8e3690cf15946ae41ab8356219a9abceb128294d5611a85670efe05c442385f512de4d0e44f88e9135e38d40cc83130f4d4ce60a881a5254148b6414882124594c663bf817124554bc642382350ace17d2974c8711d8d4b568e38420a593230c48f91eaa3cb08ec8f2527d89aa15e293dc8bf0d3225e2913c233244d496696685f4a49f066410181d6a45b17243fe52278ace4792912c21f0225488695591fd12b94796427936312b9476e121920aa397195c79051ad80a2467a05fc77f0f5502ee05f80030175467e016919ea357017488e519f80f2465e91089b6a2f74a5c2fa4f53847a032c0894f51aa7a1eaa6a3c0e905bd337e66f8d4706ca0d8c5ee4d4799de0dc45c84cdf9a8e337c1b58bae9e97083410c81129e8f08f40f94f4180ba10f2179c72b024a0bca70dc6f91c353cf6018867f8cfe107279bc69b1e053cce11e81129e53049435045e7866e179ca3e4f25935a1e9a790c633275d3ace3198eb29e3b157ca6142698de609a278bc5d927e93c4e11a93789e1f156ca12426f81e209ba784c62923953c0e31b919e9dff18c4a694bcb8b422f2a08ac095022917ae31a85ea8c2b18dc30a4ef78062107271bc83d1c6d3bb601494de9dd3168c96a4931897e24c2772c22f285d3b8642093e29dbb156c8cb48a78772229a76cc5151c9d3b3631b84189b3708e46cd4b458b4a2d12763c63325913b0e1f291e49d7b195ca784ebb805e538a75bc031083d3ad631b91ac9d63159ca0b4ea984724ce2750c5a925d123362ea88cc9d3721649054e1382fa384a61fc4d1187d3a3e14193e69d0b0eeca1d4e7d8f8250e273bc5c5281139ae11693569ccf09049d04e65845e4d52731c5c32631397e203924e938f101c4e3488b8486222a46ec24d11b92576427895c9b6313346d845df8bbe45ea72dc20d0432046272cc633136d395e04a869d0549394e28b841e9c9f18e420f40b58816025c05a885e9c8f010ca624e43806e0592720c79127c938fe32f8661107138f611f94309c6f1584a794e358efe0cca59dcd6b167612fc6a64e2f83661662715c2410c05387e3e18e1e9c4f019421d4e23842e083c0fa4e1f836613ac2e2859889db006c0bd84ec9c37199c21e4e1780c2089a709c26b068d383e11e80e7044d383614b808a9c0b195c12f4e0385364bc26f3d3690609178e2f180eb044d374611981989b8f1044337920c940f281c3154dbf845a08dc1198ae0957f156c55f4dbd92c625026dcc5630b5e406a5d4cdb91b7a336c0a58ba89b7b05440a68b869b732d545ff814f183536ce1e9937e8de31bc43154db18b7a114c6d1d3d10c0e0834108859b1b3b20a44624d9b81b2130c9fb92349397213c4e54d9181b6130436f849e9b13091c42d86048093522c34d849100921af2670c82110521ff2389c4d101d6090c3894c3f847a489a1ffc23f07fd2d160d28b44979715544e493990bdd2d1e11781da968b08bc0ee4abf908e506a4e6c977121247e2350c72b05e10036350800c929326bc3d346a18d4217742f08949139a355c2ae8d5a939b49fc74a49498d422eda49ad41b129226b245cc64b11712486325803f11730a2c12a48af8afa53a4a684879829633aa415c29701111a86a4186a110563bdc28c8bca9057148428b882a8d4321e4a4194ff1dca145c3504879a906142c2808bca906f192c3b84835805652c2418c319296d208e14694548bcf006c181405b852e00e402d45818066107c486811d024a0bc4a14928a85230a4493e452f90f62482296c24d0c5e529a006ce0d001a379c1e7c0d3011908961b18215833204a697583f080330d8c677400d801a0064235852f0bbe178c353845f011e11ac2368ea11cfa4f1448b8883058e02f473b81d51d3504560ea80bc803300347508ea900320454a918e050c5e11a470b80310bce107208ac019001a548c7028ea91c5e045471b8b4b139a385c4c7864d08c210944408e23245e371a08acea11d52006400695231c0a38bc0578835044a208c10a94ff1c4e0f3c70b846128ba1c747118dc7022a1c1c0808128879f192c34e85810c5e00c430a919f0e4e51d200ccea11d5218bc00695230d3e0064a81852d079e3a840068ea90d3e006429688372a06548c43c883109fa398a418c62f00621074487886512262654a9188311cd61e6c3af88af0c1e19f635a867c915f18bc018841d12222634a9184632936397a43ccea11d5218bc018800d0d3e006420e8911131a245c441890d234a101c296859f0ba6177c12680950d3a2afca3980b9233e51e435e88bb07ba0e2469481a3077608ac37f87050ca6076c45789928a5b540c31795230c261c9c2968031083a24348d288790e521ccc4188ebd1cd604d48ed947290f318bc018841d12222634a4d84631e4920dea8188370d42548c3948831105749fc7a5452daa0620ac10e8ee50e521ccc77b8eb50a5a0eacaa54837aa0618bca918837079f395c1e78ee5049a1a7420694e708c63b8241bd523106e)) (q (ReplayFast.packedGroup 6 0x158c69755e587665792b05c84b2a2158266378c650ac231aab03c0330a42488aae7c7452b9d56b629e857096bb2d74ad656059096542aaf2c1a31bf556ce1af9568ab5b56dcad64d67909257941fa4bb9977256cc6af85591acd580e80b850920112d1e0d285a5168d58069ab8eb1177957fe42683f4ab8b153ca134a63ab8a0dc453155fd909a1c3a90dd21b1fad4b96972870cabf741d486c879d21b94bbe42592ee9b7305346dc55f98476213c2fa91fd26191c2e426870aabef114c2594b5dab6e08cc1168b5cabeb033424545878f6a06942d58586a7eb03349fa55f3826e1d1a47dce6511f64d32aedc5532bb557c63219514abdf1d5c8bdc8470ab645ec55f55ed9c6a080c1cb55eb8eaa15842d693e0aa0f24cca83540f8eae5794a0755e9897e34b2af3c5c909a6123aaf2c9a70f51578e90a8ef0abc3015413053e9a7d2240aaefc3d7105220842e79516a71b09049c6480b8b66202a10ac55f042957761b585672ac95646ac8934c98430edc1dc8c20abb71eb4a1355d9878634aaaebc4d316795756162923e95ff08cc1148afeab87052cae155d3847617d2ae8c4c3177d17be1e985ee8da71b4c31552cd934a1f7a2f7c6d70f05076611a85ef03b24b32ae7c14109ed2cce2df87fc964333641b58ba695eb2c8457a8b3306d62ba257ac36306ca2bd2590ccef16420dc457155cd92f61f443d1542580aa5092ae5c7570eb62d2221bc43700d1493e114814b249d5726a928d7aa3f720a441091faab4b0904361558b8e2a5692758d3572b163ac2ae3c3b918215716531835913ed570e17493c8aaf355e45de4d15876e3452ae0c2af0159344e0dc8d12ab7f0a5c1468346ab7b15e483a55bb90920fc2adcc0eb09655526a8083cb2a9146b631b91acab6f08ec117823516a956d66788ceb0b4633a2ad9c5650abe355a5dccbb71772155c5e055b19c82509aad7c2b7003e0c12912c20f2449568e30b95a2a1db0c3c8764f09a2063fac18990ea951721241198f1c9493384c78447ada6961eb24ffc9ff22ca33bc1b889f093ff2924545836b13fd305e1d883bd077e305aad6cbad0452307210ac1730429509e9ab9426ab570dc41b28b88ab53033408b55a7859a0ea415b54f3819a53caad2c63b2aa1568e30c86faab430ef4618559f8c6e467a5f5cbeb07823222aadc6232ab556761de83bf17f1566e1d683d8ab331cec923559780c210f2acac4d5022d564e6af875d1af93ac67588d74aaf70d7cabd5555829a16cc42085632aa9563e1b8958eab2334243f2558f8aca4f9a916c6cd245956360a58229107a1d5cab4558b8aca356aac4c1a50415561e1af8c7eab0b34248fa41d992da080c90881d8ab0705cc3be95818aca0daca0c557f8efa05cca60d4c10f5555f61e48d1caaf720f41148565029a1d54ab452d78f6a4b5aabcc4bd176955de91d89e8aaeb13ac2e18598817f0d7c05f534382e21dfc9a14a6393fe0d7c5314693877a1a4aa98c8412a6155ce3fc8772aae324cc483556f845a0ef41f855038b5a540aa17c365285d55b62428720aad7188431286faa7cf053411983c10b6626e44818907113e22b49f3556982e21dfca7f5567868a0d0c0be8276aacb21040a585b12aa9558e2bc854ca9e7135c08b4e5186e2503c3ab8e50817f08d4a7992970ace211c05f5561841a1002aafc6cd0ff927162d989c4aabb1b343905525907a08bca92555b8c4e1bea920c1a3076e4902a98c2350ac6053c2d69530aab308d471b5557a52e1ea2a92c3c32a49555611485f112de25b444f921127cf4f9c0cc55258b621d5ca9285f0aaa751343db83bb13761f8a750c5d91d421ed44ad8980a7933a141dd81a32791554632f86888deb0dec8ed46f18dea1bc2aa7c5792371553641e87550f4d54f61b1821584660852a0cc14f0eb653fa10ac14b077a08529a5c41508221522475c4150e8a18aa0b4c37b269609940b440bf91d650649d580be90130d6405f419f829e19ec42285650eb6067a3d6d17f0a9d1ea63d688090f5154b63aa87e2aa571d5c42395250bd954a625d85ecaa4b25bc4b689af134a1e9c4079264aa4735f46b0875b19e12f9e0a78be6aa3f053c0a68beaaa3708d40b892cc938b1f8c4e281daaa331d74677550788864db2a71c9af134a538a913c371244d538e3ab94e2aa070efc9105321829a067a2e3c5c7264153fea6087a6a9e7159c42385f4a9e3134c39054ed803e006c07b52cda59a17ba7c4c14b06d6159c4238f8924b153a60c08348832f052c1e18e650b6225bc4b6889f2422065c1018b46a9cf154c720417782ee14e2604d4e929ce3022a74c14b029a33f2a73c14f18792c3611a8231161931f64238c7ca9c71f8440787a6a9bf017425954d3908216b42f854d18b7a1802433c8671af1531611e85e2a98716c41e092209f13080c7c454b782e238d2a58c59b0b2a06dc5cd5303909e4c0c4ae54a7908e23aaa4dc17102962272475c23511d5520642585f4a8eb05c40cc543b909617b244ec229113a0662475d4290ace23aaa1cc77f06be1eaa9e3d3c7033104a6119814b077a04a40cd54318fa225eaa17c3bd2441509632e8432a83b06f40da84f6a82f06041a354158cba53b2a04c22d078226e29fac24509aa0462450c4dd229d067e3d689b31142066e0cf81ff03354f9e10181daa7cb1d5c0a58ffe914f) (q (ReplayFast.packedGroup 6 0x24e4492464d8bb21754a72462d8bae17542e285cb1ad5112e326864708963bcc75785db0baa19047778707098a24e44c5862d239e3b12316ceef0bb617547798707098a24e44c5862d23a20ae472a444b9d5e18b4b63844b0c8e5b2c01994670a365b4420c890d2d9e24f427054678c3618b47a78e2d2d565b4449b89391e7e2184487842b08323c0428494671e695b2e323862d25b25b2c20e96cf897624344878861127210acb558f391e0a3d1429e8ebf2d9b121c22984f0ad57176c2ea96aaad9717642ea85150f365b2c20f4ebf8bae17646b144f18bb617646a5444bad8e3abc30d862d0bb6175422580312da24b6420e890d121e218448c893908565ad426287070c8e3ce47828f1b1e8a162c29e84f088973abc316844b0a1213844a1891d92261062225ceaf2d8e5b342428ebe800724744308927121a112c001841c9d7f3abcb6396cd0b3e186c31685db0bb21754b67842b2da23afc29091bd121e24e426287071e723d14782853d09e25b4e2de8d98ada317642ea85150f361064b65c9530ad13afe30d862d0bb6175475f8419121e24e4b6556cf8c5a176c2eb85d5123a218449d8927121a131420e87070006112cb614ebf8c36176c2ea8ebf2d9713143838f391c663d14a338f049d7f186c31685db0bae24dc49c8919121e1074001844b2d963afc2378f0d28ce3be2b66c61b0c5a176c2ea86471bfe1c1c262893712722184487842b237a106428a85092d915ad62ed85d72d695b2e2378e1cad9337d46ed8df128ce37dab63c6411d3d5b162eb8d589d7f145428d8f3f1e623afc78856bd8bae1754b5e52d98a12107c96c84e0ad873d3c6ff846f1e3513862eb85d90e521382b60c5db0baa131cb4484189b7b175c2ec87290a0a5b046de84e0ad83175c2ea87d70a0a16d2b5fc245010d5ae62eb85d90a121ca4b5c8420ad7b1f5c2da56bb8a36148478096191c315ae696c84e0ad6f176c2eb869b089110ae2ed85d908555ad604b844aad6707442db56b18bae176409384e2ad5f112cb56c91912c15aae38384c4ad532184a3656a78bb65a962ea8d4ead47215c300442d80a210b2b50c90d136d0bc639982f08d071e84341564f8b9e593ab4ec85507f9532634d844ea653195c027890d299246349f94ea98b620f0475446bb909617ca343c7d90c6a1aea071c0e30d0d4c2e98586172651234612688d0a60708ec981516380ce5a7213dd16304f55a7e5c4807516455a76337843cad371e342a756998eae313ab4bc4d30c115a569b48300aa47548ca8c8ce70eae357ab49cbe500ea2d5ab48d69115862b7c3ad8a5ead235464560875714a554663aa9518ad1f1d0439e8838ad1b1bbc42c84d32d171b4439144cb89965a2649d8910ad0f1cdc39a8838ad0b0a4c94e53df8f6a169c3ef52df908216b43ae87b727be17b2369c0e325bd1b2636486d28e1f1b7c260870ea62308dc9888106a5d74bacaff568190965a023d1c84509865a044b78971135e266c3d19683902a1c42b40c239098617d2b3fc37123f101fe277859c80fb01fc000807ca55f18e44b4872b255d04a61b181288c7f010431f567d8eb61d54678567ba1ba438c28790a2acf338fc344567782023e9ab3ac29724914db6a25936cace743741889062ace31b7c3708c9eab27564c3ad87571ac159be83b966da0f61f5c83e566b99da2c8cb34c4c119c9599e209840f0919599611b83f2a6db34e41d88d208d0f1b949b6868705b1598e9888104acc308dc6b3565f8c421dc2b2ec63d0d121884a38561d89765872b2dd097218a14747ea563b8c421a22b0ed3250edd586eb1d961d2c35565e3109596ac6b58d484e90e30a423f6ab2cc51d2131595e2609336acab169c3aa928eaca7434484f850b1fb9594684e90cf0a163f6ab27c3d72c9b1b5c402523387a248cab25c829103a1c7ab24c0d303f54cbe414881d0e451a1e49988d88d0b1a14343920c82bb213499783ee82af05740028156aa23212c1179510ac8f07440ea8fcc9ca700ac72956458c6e3bda76ec5a11db958660f7961895ff08c457f54b786be52da276c78909d93b660168ed88b8f1efc2e354178f22505a9d0c66f274139de3e38e76816b00a405a45318bb614c224dc5db093510a62048428ac0b5814a404e1b8cd2386ab21c8470be159068e38418ac7f00c42f4841cac7b57ec3cf87a121cd022600a801b011158eeb0d96398a2a145c7f0563795922b3c26e8abcac2b27441ab851709fa406297cc96312214a2631c80330a424be290dd61524364a22b1ad6351fc2146c7e756358a3e14748515633a0ea41e47b2902505065822b18d225068d58be074811291bb19a413a470b8e1657fa468c6a311a22372973c84b25ce1c3ab16cc6118de0dc45b655fdabfa57fab15cf6520f20a0c812468d8c821a3237dce5720a5199e33384a50df54bde6318c6b097a31b2385d2f70e154c4eafe9312aaf355e45df55fda5ee57f2a52c09d294958a6280851322a1405e28c851109fe405a97cd2f908393fbe7f68ff30a123fbab13c1270a164a2ab12c66904ed588e87485211fbd441688285210a16442a882d1090a1a4412b10c7071ef1587e004928aac3b43742908fd8ac37428c84d85191f9d586601e9184ac2f243448c844eac2b4a2428685212131584e3948766ac2335746a484bd1ab5583e31d868cac1b) (ReplayFast.packedGroup 6 0x804104880d0976180a351c5790425180ea7f814d253e30a2109c2130bae175425d8d6b0c0256942e484bb0c12175c5dd8d31185235c4ac78d6e89d73bcc7a2851709fa38cc9418f38842712ec5c6844b000612ec1098739105e4d2c378444b8c96000a109c82f14ba15342558d02800712ec10986a309d6534435184eb0b7a000c25d82130d4613ac6ab881d1d5e176c301820d0b3625446a440038976084c35184eb1b06207c6ab800308963abc2ed918b0b7a00440228603041e153c88e8d011a91360e2ed85d91a96355e2758db10d4534067a185191c612f660db802492a3254428a851109fe3bac2c58ee292a33b9c284851b1e62162c79f44eb8bb617546a786a30426112c75785d50976254420a8bd909d6356c3788d01086a18ac22d88c50432398c6bb87551ae9340637884b1096e116c10f969b0c552f662ec85d51ac9254635184530bb217545ec86a31d5e25446cc875d1a01340e10b821f1b3a16725ecc6a3042612ec52e8bd9105e20a425594450a992f6625d86a317b2087c5c64bd98976084c52e86a30a9a209c2568b8d88a62312256c219095a167252ec54b0a92087c41784b69003214c2e486008d4724fc1098eaf0bae12ec35188010c011a8e49f85c91d5e175c6ac85d70d452006429880092ab12c4259882f043e15424a8c4bb0d7217642ea85c31b5d1ae62ca859710524f3a326c1bd2675084e109857889e3170c2ca44c58baa356a109c2131d5e13142de85d70bb236ac2e48d970eaa36b2262c2131d7e131425d8da309e2084e75789550976112c00184c50426193435c8951171a176c52e4b8d918a12c410884350c0e215c34446b989763abc2258003098a255410985d70d71193625d8eaf0896000c26289550426175c32689510d7316f4400464d8bb6175caa8958b0dfa1bb47418ea70c6a1ae43aa87d71b1a16f474c42138ba6172499189510422084c5c6864d11892e362ed85d71a9929765c68d5292ab255475785d70b7a17246cf8da10eae33e23e3c7c30f8e18aa4aac0030aa612ec9e98d5f102e08044068bb71a5e0dc452e87aa898b255422984c508963abc2ed85d309762f646818d570426360ca8c8d949aaf176c2ea895508a6353a681cbd912aa114c262800308963abc2ed89511b052f664aa8453098a000c2258eaf0bb62f644a88d4897b325542ea85db08a62f647578d810eb633d25ecc95508a613142ed8d490976174c22582131d5e176c5c6c7551aa9084e99188530f7e084caaf967892ab13142a98eaf0bae24fcb62895517b21d6c5c6495589764f4c0018eaf0bae20046b78d31264a0dc4614814d102e0804104880d298125467a6851b0a3e3bbca2f8e30926f18e496c44c5898a3abc2eb8937098a24fe2eb85d51ad524e61b58d02926f1724400cd590d4735c43aa8d6e8c9b1bb4aa844c78bb6175c6bf44c59d5e176c2ea85bd0b86114c6c08d930eba33d2050c0131001000e2628eaf0006028473d44c5889651fa212c03b26b9028638386312d561314b68893712722184487842b237a106491889b70a36142401380311caa1a8c20c85090a361094050846f1e69028605084130832146c4db91bd08de38b46eb813700ba0092212c5092d763bf2001ceaf0c6210942638ef32da23d14326851b0a4214247a78e331e7224fc29e8f0508562184001890d1e36107401896ac927f04dc2ec85d509e616f46b2464d8c623bccb688f450bb2175425d8419121a218449e842b09c23c1479c853d1d7e5b4cb6644c78592131a27cc92308a1000e2ed85d70005131e21284c71cf63abcb0c8e82898f19342128eaf0c62131c49f8419121a21842158e7f1d5e379431896c10202372c3188419121a24f42708e8d1b7613e249fc4251cf513e602e85d70ba617642ea853d293253dc3108453095a36a427c813b002a5afa263c46d1cf618c42ed85d50a3614846fc8e2d00621074486890f10c224e42158951098e3c0401b805d23a9249628d8f3e8c9b3a4c2128eaf0c625b4473d4469a9ca3c42212c44b0c9a11a4241847f08d624fc6fb8f112d6a249449c8955084a375249fc44b1d5e24fc6ab89371232374cb5a8df90a3e37126e9cf150a3e517c70e4d57889624fc2128eaf12a2147c6e289551aad3716a2f8dda92a337e44aa8dd6927f112c757842512a2138449f89411272249c6f289552d6a374a4a8cde5084a17646e296b51e1a374c4aa893710c251b44a88ef89b8b1094494892512ca24e44aa8dd7084a175c2ea85b703a2355ea2f8dc492ab176c2ea96c2927725942db4469927637fc234864d1e8a112c75785db0bb217542128dd90202131c49b8861127a51b42708f051e72254629e8d569277112c0204469889611a46ff80418082462a234c44b084a376475785db0baa0404263893712325ad478d846923163d3c022851f1c651936753848308fe11ac2258eaf0bb6175432685111bf23c54b5a89251272131c08084251bad19362258eaf0bb61754326895112aa246449d84c71bca5ad408084251ba55b0e08084c6ad5b110cb615619859218c46f294e580625ad4491841c9cab37d4b648df11b86188472a46a39be63c5478696191c3911462ed85d7013a1a8c2285467812a0a92415c03910553bfe18c8efe9cab52646fb46b98d365adc8c986b893175adcb5696bc898b176c2ea96b7098a))))) (q (q (q (ReplayFast.packedGroup 6 0x229435b88f3125e25ec3a8934d263e364432c88d08b831704ac546f987761f92278c413082a1efc27840f58df2104420980f5097157b600e8017010d578e314861d0ee557068a6912d0a12454aac8c6ed0961562e0d993daab13159c56052b1882210540b881731ff13ff68b592b09ff329a47788ab69fef3fdc7fe857d1ff151ee3aa85652ad11ae635c82e297fb0f045fe4c1797fa305ca3d5575899e458aaafc3b52bd5542e26c8488a9d320e42c794e8aa0733ac2b38b88a9df0eecac844c9ad121322a74d68f09ed4af61e592bc887f19ac3c8843ea9c706e4ae054d197ca229c62d5123a246452c2909010873f1ab41cf82b6a9970f0caee53c1a7821002a60c3b91dd152d6321948ca9631b54365862aa93b30245af81511721526640e8746a8ff4d2ca22c14123715086108882105c515562aa9502a7eb0f4493151118986229a122c2450231443e1a88c8e9feb443c8888ff50a2a3ffa888c5170a3244429e7c7910705402642a94209f7f402c28890089f7734ec7dd85091f7d4f2e14b9454a5b3590430546258c4a4b629e0c21105c94ef6019841ca76700c49d1c6330cae19fa5e4c033024a145c0c88bc902b137061c58dc1054d4e6690a91c2a6df432c8618515212d4b1607482e482af4b140ab534b8f2253a299dc64f1cb14c4e2c595ce919f233ca3952e585621f241d652d9855a456a941c65729dd47560ca94b8a357013c13f949ca32712848b151918c42186c344518b894210f28acc8612941447613282e4893b036c11683db0bb657fca8689072b1224144cd89071266223442682370e1e1b7c06d862f093a041434d80b10d82464ca6451058b5e272a451c171114652da469c8d324793fbe360919124953d0e0d183bb03b93086af191c2981f1864a5a4bfd97fa305c6108c0e9e23146c75b4f0d8b16516277ec7fb248d097608e824b0e56049445d885f04ba1a8277cc3d308013afe2f0936e9d271a3c9604e8d8c42186c3474395a69a068c47d88f9097622b408c80af1dc90cc6174896f12d623a44798397072a080c150833104ae0b8273fc4c12625398e07493f49c57229c677439383460e4a43cc23f10f138468d381649bef21144818905135e266cb4187aa928b0f7c0b888b08a4f17c4293894512d9375642181a50b5637ea6e9c0db2cad37161c383468b1317cc9cc85889b7721641fe47838f821e0a6d7c3d32d3936b68b18e409b5718cca654da98c2e4b0a6d1c4c325ca48d26d0c3b9063d367e3708d9d90965a04261950a9b3344147f74d978336365611993a285e304bc1784d8da76202da6c1d34b0a9a089c09b943c9aaf18dc319863922b134ee27e85151f79340e30f86190d1534062e58e2a97b339049d0941697ab4e040f94bc5894246aa5ddc02f039e02f25c6d1a71c852976b238f8b03a63e524e4c24d012a217a4dcd3b3136d256e295946c9297210c1b289b91206538c480494995ca2b9c1748ae29273049c28688178e52139a37bd1a505490c7e1a982e90f6e1d5c37b88e1063d1bde47388f32bd91ae69d080f522c51a8e2d8822f27c116feb4091fd2bfd16a62d389c8898f16a49de44ab81b24dea225c20f24150fa64ad894a84270fa437b8838800712ec4068209040208142eb85db1026205c00187490426112c2df85530956131c5e28d8d0d7230d449c834b06e234ec9e986a311821fec6c746b98896587400144ab8bb6084c25d844b0b7a4f4c69684ab0896252425d85bd0426000c40b85db0402203442987bf26460834aba87710c86200c6a995ab0d7125262ba85bf8426176c2eb8d4d0976112c30482130bb616fc4a48d491aaa34b46a9958f1769252625d82130bb6112c61185c11c5516fe42985bf0c0106ee0dd8bd8927305342b294fe90f30f449b344af9da23b1428e8e10895b4f2c3f1444bad4e084e22584bb042612bc256800327a21fc43b944af8426175c43c84af1272216c5dd83711a6124e62ea85d710f212bc49c8bd489d7090c1fd44af8bae17546b5821310ae175c6b6821310b621e40018749102e175c40684af0aa61e9c4da89091a62080440683f4895f084c42d8879095a000c2eb8d311292192432184af09d63562257c0030e92205c100880d0e0e12ba4a4c21310a612b43b5800290f3175c6b744ad842612b442984aa8d871f8c9a295ba895b24fc00187390426208440e84bb08a612b22e9cc2b10f22ef2262d34507e512b625884ad1189084e2e982130989116e3e3862b08b6166a2e9c2130bae36c46ac42138976084c2e986c30aea1802361c4ab0b92174a35cc749075e1fecadd86011206154c4a446a3829a2544a7f83af06962302301c7370e7238ba2e9c0030ede175c2ea85d9042636a400184bb0b86175c2ea85d91b521efc22994b10e721ae2111c1bd0f960ea2109c5d7044635bc11185d70baa35ac109821109761b0c2a982230c0512be1fa89a70f4912ae3b78002844712ac10982191cc6088c2e980032d0e491a255c82f0426087c257854f1b6215e2109c6a309762e34351882904263404681853d0956193425d86b929ae000c3a48813040a080440685d50b8635dc5de8c2b14ba346a681c4bb2bed34066d886a292a316cc4a84a5d8b660eec4a8d3c11015180e2eb86028d47084c2a985d70d4635bc301cbbb0c060dac67446038bae35bc0018749102e) (ReplayFast.packedGroup 6 0x276c1988a5b0b3e48ec52f8cef0efe20fc07a8a510dbe176c99893dd148e2964a26896b24690cc619289db0b3e03d420984150b964cc49fa923b1c7a0d2c40e882129ae1b8c07a8a6115b62b5c5428d29246a0ee41984a619b4227e45418a79150213049aa4a45878e3ff2509c9db01ea5a3443c8a1d144a12fc4f4958b1451223e11893968ea321143a8431f83b22a2418f82c08ea3036c26086df0cf6223a18fc9db0b3e0c7c3a889e914264fd219ec33d04f1284e07a933113e24f7443c8a0b047257dc5228a1314e1291637e82392bee48d44b689a5142629d45308a730f6e0ee49324a13869618a430e86270c46104420a8ef1140e2844af78a0e8ea355dc18fc31f0ea2561218fc31f13b608c42cf8411082a29147788169247628545108a1306d605cc2af8075033a227c4b79643144a5a34513819f143d291691d8a168ea305a4539431f8c3a4cc407a859f13b60c7c00b88b2863f285c53a8a4514c208fc9ee83d110f20ee41fd8a6f2bee0d2c53985672a55076654482c113b6167c11581d926620c7c3a88a7f141a291453083b90296068c3db81db115a270c9328a7294ff187400b8a75116705a412a4751863e4cc44ed80f5004618a41928307037e22cc3a88a86916708ac2cf8ac114f2291c2ed80db07860d4445981a514fe16f4540955514f522ce0b883df11664fba560c17107be08ac2cf81a30776570c52885db01b621bc452880b14a50c7e18f89f7141b05a4ac2431fa66228444fc83bb141e0c7c4f84a09905e0b82455ca090c9a27e22acc413082a29dc3268a9683b32a2442a83d31b5e100410881d90d9e058c960829311550766544885507a610041078daf06964cc416085c913b608ac2cf80f50c5218743138623082210542ac80af0b862b0c2ea95f71582036c0ec8a09141a2edc4fc8bcb0f72212c36f923507ba2b520ecc1d915722af453d92b12b12069442583dd236d07660a6856303b12b0e1158ab11502282c55d85db01b60f740d18b4511664e6a2acca8910aa0f4c200820f1b5e0d2c99882c10b92276c115859f01ea103c2088413082a170c36b848b09762b042ed80db15862a045058abb07ba068c0a68b45278e154c2ac854b158d2d16208841502e205cc56eca6f1de22b1a561c023037e005c0b08add158629ea56ec0db07ba068c56e8abd176e4ac44259589236d2b7601181bf002e05845614ad5940e25ac2a8877712f52b0e314840f082a20dc90d4ac18822105453c8ab1155e280c5558bcb029a158c556951b1de2299a4ecc3d3247d27164ec8ef113c10b064ed8a89138a0b0251acda113ed271643c80f507a248fc207841301a6542a44ec23f07aa49c2371cadd150e2ad45698adf142229d436f884507ba06a42ed80db0f7212b6118931885832a2407a82c1015e4cc450d84ad0dc62b544e28a351582227251ace932bc62d145618a35081e10549408a1100ea3e02749c6290c3a1b5c1e9877110092d16ab08ad894470f4c40249c5aad20afc9ed48ab8c3a188c42c86d11d252276115889d1e862a049fc8a78913b08ac4559211230225b4732939115611b8eaea82c0895b4cc40578629004618740b486e3247e100cb468d89075e0afc1e9915f06961db42a993db11f6068c2568a11113a29d2256c1a3045603d41678405138a22745338a71095a29a24e2c40f082a28245079655176d22760b8949b113a053452948fb94c227e45428a472b1a2a1a371c16904564cc405780f515aa3fdc3718a7914c2036c4e28a87298223ec2d28a7e938b1754732896d12ee48444e283af2ad227e453f81a5128927167728b4525c523ee52389f91f122a12371c0f515aa4cc4011862902d20c1c11586e311f60edc4e285a5168a229490888f312da47d42f9884714e5271651194c11b5e29b4504834b26aa2b4247dc8fb0b4a297ca608a5691f7068c2ea8169045603d447d85f312ee291452889f101b6251247dc84719dd1b8e0d18405138a0eec73288fb114e4c2412686e29fef05a41159331015e2a045378ff715b227147a188a511e63a141748a589fef008c209841529820f4c8af8a59159a282c0a583b71fed2b5620784130976121c36895f715aa130455855f7897e130c559558b86be4d5450a42c1858256129edc413082a4f6c2ca821910520b8aac2c61d002e0952ab4c413082a4f6c2ca820d103a1002ab0c5a515a55306209841529c14b8e53f81a127b53ba610892e285830b040b493311dd2599c3688a7115062b7452d8da115b53ba636b9666858305a4207841305824cc424680230c520c1c36b8a87144729d43a8ca5f05d228ac01180171422057c0a58fc88df321541e4956124e90b0641f8169081e104c20a848d09121acc25d8751138a1be49ed8595041a086440e882908020b0417146f9a66220fc0b48a2304563ba45668a8114de29641dd95850df13ba62f9896d134a1be453f8a4707863ba2511ca25142a286451182392981271699889c495832b042d585b115992b0651285a3144527160b489c5142a286450b8da1145127162d88a8114de29646d08ad691a323442d985b11575234650f85ad14491d463e786290c3a100c6c4834b0eda154cb4890e314361f3cb48822b0b662edc5608a6914a6052cab4465982a21d744e244ad8776068c3db83dd107e1b7c26080db0bb616cc7a1932b095a)) (q (ReplayFast.packedGroup 6 0x1b943708aaf05822b3a3dcc5d50eaa20f43db83dd148e103c209897f12f625cc4dd85ed0fbe12ec35980d3091515be2788a8903b21d542cf883d0f6e291c2088413082a1b642b785a912aa12e425d821f0bda15444b7896d103e26bc4d2954d0fc60d2c1d783fe8b5328fc5158a388adf06a42788a89047e167c3db82c10ade0ebc9b3456f90b21d5441e8a472bd61f8c11c89c1138626bc4b988fd2a9a17b498d834b092a476c4ee44f18f6e08ecaaf43e9895a2a8c2268a6f1b42296207ac44d095a2a8c52380f509e22b1c5598acd14de05dc1f485a889e312b4551844d01ea1ee45358da114a903d65568aa3095a20f43db83dd148e2b5c55d8ab9156e29a407a81a9155615bc483897f0dca28ec0ec83b509e115be4b9894f11fa17c42f6931b03fe124c29d40f5948e03d414882c11476277c55e96810dc2497a226c411082a3bc4523856f08991ee655684ad15463b743dc83b914ad1ee676e877d0eaa20f43db95eb0fc608e411d89bb13c60764a268291147a1b94557401d8b962a2c00e44f186b22572256c32f15510c7e1978aa9063e16cc549431f863e281418f8ad707762a8c41e87b703460f7411492b1095a28ec2788aab0f720a4406c89de8f73291c2088413082a46dc55d84cd1b6225542588aad0db248aa278c5db150112b695882291546291c07a81d915560dc49108a850bb62aec483820b1cc6293a18fc3bb15461d54197883d0f6e1f8c4e188ad138226bc0d18a47063e4fbc4f486230f4d0c7e18f89f0865f13c456d92f3095a0076523801d002e15d419744ad94522b6c1ee8a970f722d1426981a90bae2a8c20884151de2280454e89db14ca211436f80db09592d165468a29099a2b6a56fc37115bb08ccaff4a2994522b6a56bcaa30822105456b4a29881e104c2e48a2895b715e453f417789ba05da56bc77d0efe3fe251fc6df0dca28fa53ec411082a1df43bf8a7c95ab124c2078411201a14248004ad1948e1e9c3bf8a64939b2734ae94ac9846a4962514c6d7090d289e3198ec70caa4a62507d2cb2c850cbe043832e941721548ed4a07847a0324b1749ff877e0d944ae49e9948e104c20a834b13fe27a4507840327ea2b5c5148841046a0f0c2d8814b0be225b49088b471506289a4f4c34b148e1d5c1b5840314164fd44f483c30d461edc3da88aa8c4718a430e86270c46104420a877d0efe281c77889f6958b0d9c1b98cee958708e49514ac181d24472559c411082a1df43bf8adc955b17642eb8ac49517135454542918822104c1484a8b881e104c0668488950b0dc4a0448ab882610544554a8387764a9a533c411082a299c7788aac938b104420a89c481ab081c06a8243019a47bc1fd806b25d92a063728de894ff291c2264a7d958a3bc45364a7ba59a25b253cca470d464f8411a89e894e7215477c4a618dbe39fa52fc9530835296e421931094a321343884a47948e2a4a527c0db13bd291e5008565154528d6564938313c128ae3708ab2944f2a143268ad0944308b40d281da94271ed442187e293533e1420d421d843a20e246fcfbb1f6914c631c872b05e2237c4d494d4889b103c84d844d082642e2226c531089a284c04b803100460b1c8448ef7122e28844418c329443025c48b888317763f62298c32f0c66561414d90d8889b0cbc22686370c66380c8aa444da1b61a6c50980970062187400b841d1e06243448b891110c22464441898d089a532405c80bd23a61ed40d2822b107e09541978411082a0a3485590cd1d2240cc29891ea943306c41d24a138c3a005c12a8a13065e0a5c5278a1909d6033454491651f5928661628f9e942f17642eb84e8942757b419749d597fa305a0bac17509864d4a13cc28f04f11016b54890c865f18a40118405081e104420984151ee6426c86690ab2172014401689d52b0a09f45098a65149e0c0c831812f05d2285c439890d130601e4a5c817104620d4483a82990516436481994690c66468c4e3832f108a506250bd1a510be492c04b904b05763e7a509c40f213610548668a130a122a4a509ca4f2b0a285c0a28a1320ea2804011836323c64fd45444a17881e1054866909b1fb2142c5494a138696104420a8ef106f62a545518a8915162802506c6370d7a471c4db49f9a32e01ea4a8c65d2bc123ee207841506ae44bc459d01d0a16453a1cac8270ffd0cc62a996148583133c20884132b210a4626895b883b30b040ec8291151203a407a8023002e104420a82432662057c1989383247e10041fd882106964c3c15088b3072a287451489e91456289c51284bd0dc61d5c11a8ef122f628821cac2430802208498782a10c5218743b6923f266223ec1ca8ad915ae4f9450548fb87860edc5434395a6620e545438a852bba27e21cac24301d20e5447d8ade9167285452f8a4714b20eec1ca4331954618741d780170046057c998833111f622cc37148fbad2218a430e876d2662104420a8951150e29ec4fc883d02a215941b582291e3a23ec7788a7c92a318a40119331060a28344a88a35142125460d1822902963fa41748a6914ea1edc41e86588dc728645158da1142d0cc69988a1514be291c4f887b7107a068c18fc22914be5a444a88a52858307646d98a8885230764544861d002e22cc31180e924663d4c9fa882105220b920ecca890582076418f8a131436) (q (ReplayFast.packedGroup 6 0x295e00b921894ab005c9c04685802e1a12529c0172679294600b9386949f005c68941af802e06ba378c0170de1292600b93be948f005ca1e4269802e09a204fc017013d1bce00b86f2947f005c9d240c7802e031a51ec017253528ee00b915a9473005c9064a37802e45f251ac01722fd1dd600b8774804b005c012462b802e18aa515c4071dee00c497a421d8436087224ac511092928a63708a5093ab0fac4ea4a258062106a50fc3c11ba9287613f93288b7f08ec2df42159092085250dc84f2ba5285631c8f10942321648f34a05846e57fa0dbc28d261501fe0db807e8007000c7104a0380063a22500c0031dbd27de0018f2c93e3000c79549e980063ae24f1c0031cb927860018f2e93bf000c78549dd80063c8a4edc0031df5275e0018f2693a3005c95649cd853e58ca4e2c3df263127061a99342832f08bc0cb49bb869658f210ac3710429202e114880a932f1e2c52449559086394247dc3c32ac9067e1b9819e91a30f7c78b48b3908e3c3a455c5192c51202636695e68d2708b434947df909220223e6c36b26a9040e03a81028f73083c1a443978b564fba151c39705460e623d9c0031d951b969fb85f28dc7068c32c465b847e4df2151c2a30cb51b6633d87108d8720849c4467d9042084490546298ac2534a313c0db2621188e2d893048c3b4d2c2ba45c1846e29822d4c14b0b0701d40cd456fa42224041f6444b86860d0440f844a8ab314f49db45318dbe0ffa27dcd77185616ac6b544ad8496195c33e88ba86af00cc1ab449799f6130c5924357aa1e107a198c35713a20cc445944958a2a13fc89444938a22143c27d912a889b29749544415845e08b41158b308827104c1df83bd1881104e67f83c1180510462bc8e40881f06340c88f7287ff213497d43e984664bac6e8432f909e27320bbc78702ed0c1e23d81f2858317dc2464291897213620ecc4d52b5103d6186853081ab21042f84023878e0ffa00ec02d13f1005e56d8017003a39f453b40179552005c54985a7003a156200bc0f515322a4c551875514fe18a430e876b01aa2a4c011840f002e10540ec85f7224a451c28581652025076654986290c3a1dac011840f002e10540b2928e82d71ecc3d8897881eb29fc2f2857881ab2a4c25d86290c3a1dac00e8aa301aa076407a829105820c1c249816a860f142c01180170822058480642c195462aa441e8411052218a430e876b082a44ec06a84931e7603d425d801d08260cbc2ac8a8d14362a54258877d0db23a82148c307154503d61f496910b96035425d86290c3a1dac5518a470822104c20a8291229e44ec24985730a52255407a42918b8a172c0ec80d50c5218743b58aa30a160b0425684dd05210b062e5859f0976103c208841309263c1c80681ef03e2122c35982c1159a12f43688ace858312542c184dd1552000c5238411082a20f49ef89c3137625cc4bd877f156612fc25e92ab138a2a249c18a351de229c20ecc1d9089a1714b4886290c3a1dac2078415225607642268413097610444cb84ad09ba2a8c2e5829185220b0407acab514ce2ac407a8a0285232a3425d841108261054148895513c2125c56344ad897610442098415155e172c14882c112aa2b344f18497898658da226c1d907d312ec207841301a612220ecc6290c3a1dac551840f082a0764183912a83b3103c314861d0ed6076420984bb0822265c00e8aa302d705ac197c41108261054294895514ce2ad450e957b1405076606a84bb0c5218743b5801d1546008c00b8411082610543aa850d150e193456984dd1596255455a816115a90356314861d0ed6103c20980d52d22448206ac6290c3a1dac209841503b25a4489f850301aa1714314861d0ed610542099691227e140c06a81d90b9618a430e876b08265a440ec8415227e140c06a850b201e07bc20891391e3e291c8a084bb081e122c359800309762a8c2088413082a15cc7788955065e20f42268ab3159a0fa4558444d954620f422689f714da08d49ef92d311991136551883d000600743bf80f5140622ac1f4c49725ae4f7a07ac77f01e90cbe5238ad9142229d442382352b65076655181d9060f1d5455441d98c5218743b58023002e104c20a913f0a160584807416b952a13742ac40d5881e104c20a911f227a14248a140218efe0d643d3401d95260cbc01080d50b962a2c2088415003a3bc49a386290c4e0e242e087cd0bba2a8c256883d0f6e0f743aa816b03b22a241f1885b27a613342d4955b10721ddc183831f8696100a183cad1135a25ec2eb8a9682d71edc1f583b514c605ac11b823313ad05ae3aa883d148e0fc436189030b4e26bc53e954c81ab2a8c18f8a1f0c521874197876b0712291c0118017082210540b38a1511f61b8c7788574804312b43db831f154600845128a1f11a21d5450a83b914f100861f480d5095a2a8c010844d14d236845294021954612b441e87b70c521874197876b0712291c01180210c4e103c20984150eaa16b4278928f089a076418382b721f241541c591190fc607b44e1848912e654a207ac35f2ab10356549859f0b8a03d42268aa3095a20f43db83dd148e104420a875507d2175427881d9151215bc3bb877f14fa154451b81a902d6188c11a8ee10be20ebc4b7896b113e21bc06c80d513b515be27881d90b8a167c3dc856f147a) (ReplayFast.packedGroup 6 0x13262649230a2cb567c822406980d206ea8afcc61065e31aa6d6cdad26954066a13901922c64d2a8add08d1ece0a0c8135155a3862e4a8a3c6330c5e42828a1c7d71ef544fe7c0834486ff05c4a47942882c7058c1bf5001a0022cf20b1d3f102c544f62de932ca2773e041a451398a422aa288cc23f1d35443e3c894269e1f3c3c88c836b221d446688c8b80a253308490447ab908a1eaa6dac847107a36d25f8d12917e22eda894d51f169e05445b94ff98c7a1fac69443ad875a1f147fc476d8c7a32bc3b6512186622eda80fcf85203d447e5a9835316a14476a2291c2a21b1f141d64a57904e4432060c0c114ad44661a98b74a21b1ac47c051078f964eba415c081105543e6428871ea07b195c32a903ca00b470c9db4d139a262e6a68dcd3919b21d5c69b4d0d9a3634348028cea9fd33fa45fe50cda73246e2642ccaf248d2fc6642814b17e142e602f8272a15308f40fa4fe9867e0ce414f47ed8fda3fa2087c10f0212089a82ac60908f2362280cc5532b611e268f98788a0271474708500f9c221484947414382860092352c6a50f8a18aa806cd77201a35f275fcebf0f1a18aa664cb8f06be3322806ccf117861f346885001a0022c8a805c01b239929b611c8a6d101e38da802cda11ae940065808b4315d6532c5a04ffda61e20848ed4ff98f9218aa7fbc58b2a413fbe09d8b9a9fd31fd441c4fb59f6a147428f91089f6b441c290910c9f5b146c7f84f898a42147c8964f858a2e146428991309f031e3c3c5862a8d571aac41c4c09981252745db46858d0a200a7a0c43b1e8215148f482269e7b28d47134f3b9e963d1a19ec66d06793cbe18b8cee91875054a5588c29ca7145c0c78e5306ae245c004887b14c13cb60a58c4e85fb0bf43154f2b8fde32ba794c6550cff18cc33f4f278c663cf2791c24302313c7e0278657299d3c7664d8b7906e232a2590cb211a6d3c5e09a80249e231f5c3ee9090964b015ca6f4aed95da2c94571815115c12c960a6814f15f92bb65768b2502962c0a787ccef2b0e2dca785d50319dd3c1e0dd85989df70ac435849ab94a62e4a32fc65f13560e1a34ad07703a23e4a273c6130d2a139c2bd845e9df3255c2b44ee5881210348544ee1a1ae1f5c86e4edf9a5a130469a487da95a272443e4bfd97fa0c0a2c9c5930d56117a76ec69d1fdd3b2e58484bf18c53b0eaf48b2c9d732d0c6aa84bf1aed3a861d182b69d2b485498a94fa9d2733b467284bd19d53a462d885a3185106e60dc81b500491bd637a837b09d6207c16296309d134bc48fe967e9cff53d4ae742b5856a06e49a74e5d87364852178c5b30d25018e18682f080bf018c02f82268e8b05043a293949ca31ca45434ab1805a2ac271fc631230d3886a0b84f49c370c4c79449698a4225a47c28e4e8d73386c35c93a083bf077c1134e17806e1c92708ce111c2e406428d90049c2f140c282900a9c23580c80f4e0f814e089a6f4c67b06e61ea2351c7b707761a8a6f3c23f03620f1c0f9476b8ed6177439a87370e2e1c6c41c45ddac761daa032c5dd00c928fe2ee8a3e9bbf1774b4a4dd58bba53a26e6c5dd1c21360e2ee8d82842717741094b8d8bba2e326e0c5dd1bcd34a62ee96789a271774b474caf8bba5a1a13dc5dd04f530ce2ee8e0e9843177471f4c178bba3b0a5fec5dd26d1027e2ee809e8277177409d4bd58bba4daa5e5c5dd24ad0b762ee82dc8e4b17743924b7b8bba469a41cc5dd1071089e2ee82268d2720f4a96456f845a0ef42b78692968f17740ef8724800b002c00280b882b7048c0e0815a968b1e7c9114b318e0e474256dce8d0ed9274e08089d28d17186c3454acb8c722b2a45ec72b064e3ca445e8efe8bbb49fc2ee8e9495b31ca42964ad787a20e1a468c2992491069e0d388d095ab4ba44a84293852653aa569c64b27fd2b4614f9248959f00b434e87cf1e052b363d08f2095970c4c95948af923224f44574ac98c820a3c9144ac780ea02ea55ed1bd121a0474092872b157a3ca220dd1c508352af631c91bd1552244c1af94bc85e30c9c17842798cca09e255dc19125152ade55b836715730d845d34ab796da0d8c6304ab5806e057a559d52708bd055e0198156935300cc4d4815a956304044dc4aaf8ece184c8d04aad86264aba555c2c7091d2aa68de803323892a8e06691ee953b18f474687709533013c53045e1943a39622eec5dd0bc2509a54bc17315912a5611a836b22f52a4e2b09294951b0daca074a8b95162dec2b38cae951715842b18b8095134e84720441b8066106a4d1c72b0c6a1f6434e87671346469408e8dc0950f049c28584e48f131e240bd854a950b18f4a8a4a818f361064489890f132a21948ce4a7f8f7e4f1253ed18d1d1e29e61928380872f06941cb4a7784720412534c0d914d129d63e184ef1c5d29c6321957280cb019470b47e1907e1d5c1b287e1268a542251fca3f03e9003693c8665001929be079802494db08e4af540c5818a3d1a371c7b70dc529ae3fd8739283a49d22c4c1a5045e1622534c4c304724ada3c4c5491c821e241814a678f7e1ffa532cc2122c6505a531c3d703f50116022946294c300ac6e64a5da31a381442f82cf1bbd155e2ab877d0b421374a1188cc802f005ca5846c9802e1b22312c0170c49116e00b845a8f8f005c3e341bb802e06ea52cc01717a9)))) (q (q (ReplayFast.packedGroup 6 0x1a27d6cfb51fda3eb47f94fe38062536a761c0311a8b1a74a6d46a79d8634ca1a0d1c7083902b61a183411f02087c35380ac97b7087c0564b8f971e35145ed8bac9a8b0dac1b18d4499bb0c4418d8fe2971f33bc66e8371171d2f6e1b28bdaa5b708e41178ae0a5af0ac431552d38c824a72966d60120e94b2e01f92908d7f390435f52ad966e356c25f8d48998333bc2b08565171d103e66092ad081d4b1e00691c4a57b135c3484439a2c610e2765cecb18d5103e83a840f1fb1442666690709df33be47f6851922114ade610862a9c4f3e041a34439a82e10e4713866b068d4ace9ac862aa5633e041a14a5f94be15aa957c64125254ab60ca81911eb94a9e01680769df3145428b8ff28ed32efc33d8bc08ea301d411887508ec7244c3cd8ef88d7f1afc2a7460d8ed218343b1435d8ea622ea1a8c657267509d613a93b6869f0d741a7835097b3135c5914275a37245e42a4854b0cda1afa139cbd904e64e8413a817f2d3531669538c58a5571b8497752a7958a4a9c5c44e5b86d631ba62cce5b18dd0d465b6835118b14a9e5628369178144f609c8304869f2b141b4834e9f7f4a9c69c83c31831349e89e8d5a9a2f3efc7c24c139a4e304c6a183bb1a2d4aa66388c61076a316a953c3bf2b4144f62178d2e9f67512c9b68cf08827104c6974d2798260f041d98d2683d713fc7d941e583d6079411341298252339a122c08b019a09120ddc1bb0b3931263f58c208f8f1f1c2cc4b678e0e3f7a52bc82f14ad0d76677835d19de31241af8b66a0270c14ab58dc0a01f3f34848831320b13fde7ea831b219504f601992c6827304e409e4e11a01e384428f9012825321340944f2390a61dba1aec37306b9396e627836b16d9091612280370112059261ecceb065e33625c5cfcf0a063f5a2f4c36d171509169248245011649f4a2a9279048a497c348808b01f2586ca7c84d5187a580459890d91f3e426c15c9147083e17a48254c3d973e3c2c86c4b9f99de313c33d8cec869f0d3c5cf4bcb9f9641f41899056970b52547e944c99b6a4102122c08b1e460dbc122838720e109169248e03048a132461e84e3880615e2265cbb719ce052c61244c9811603e41228c3d24be53e41b78553099509160458e5b048a0f8c1218bcb25b509160458245092203e461e94f91c060dbc8368f9320f641e40188707099109160458c3d170a0dbc83a906d1f2600c4a7c907b2462243448b893d110641b47c9803101f252b400290410d5e54847fb82450af641cca1384fd0a52138a657d07520da145c7e54c3da27a0e1a61dc7730d5755ac65746a98d521aaa581cc3d1606130c61d4c5587a2196a629cb0518aa130c62952a58636439a17dc2fb069142067e890b30636420293cd279006600c47c5467d896619f4258513d81163c8e04480391e450cee11e92bc85bb401c778421384260cec16e401986e20062385c6e10e152e1604594f9249257d21aec35d1709332e5cd8330952f148454b44cba0f63e4c836907120f218dc3838d350996332c2174245891e0914072913ca3d316bc2d68c3087470adc1f28839074647a2791ca471e454a8e8488fcd0a4241fa8bec5f722f93fde2458ff7091d4a6e89e848e8d17188434552958a06453a947d07d1f9614848364c1bacf6306c84d851b21ad306e28a85112139304e6098c41076a306a4ddc9bb2bf641e43cd907ca5031bc425b527f8de60b9293ccf97005e3f3a938c827105219c21b7c36f2c5949967c08a52a4bf135c0454b31a112437418d8fd8957b18bc59848bd863222f254bc313157915762ae8a968b1316942c449a38622268a371c3b90dc5495e41e92569f1314647c44969806625a20adc02f02b5008642480208c4b18643124aad8a422ab26dac0312a7d0ad64228db481db03b415a4a93908e2a4a92cc4c1260101fe3e1807e801b095c00644ad8c5e12b224ec4c1093926e601689b8a4af0d7ca3d465987861962896c69d1419228e1ef88a2844b08cc1124683850a1a0a80fc3b925bd401e8e1827111d50bf60da82fc9f7f143c80f4f85a00e3e147df441b8066106a803d12d225e147c803501f8a2a407a925c1a327dd48ce1b68b88a4334c9c008929093ab275490c5221946e0d1290cd44b1a7144ae42f890d083d404e283901322554836145913a9a830dac6a04bcd86ca0d8c5e651f586c62f0265bc2b92b35325e2a995c485fb0bf41d5413d827a089a26bd4f31c06135a606cc01181a30ba527ca4f23e9321e65b8c8d196a321c6d08c969a1b34346bb42fd85620bf41d45209946a1532606cc111862368460651fd985e35f44538d1e9c5735f46178e2b1a3d47d605382b6a01f4a3c80792a51c21135e26b87849b73300466c83c119e12ed62a98bb51a9236e461151e98222042c1134ebf9d7e20e28e9c23312970efc4a548dd8dde23728e2c05f04ed0e761ce8dc0a36f32bca3851a79052200a1f7c84907dd00361c2800ca3474d2c9d08ef095132a249a5471d903a20a438e4e9185f20df227dc4fb1d2230c42d28d70a33b31c463585b117c9465e0dd8596815b085c0568a369b1b00c46c68a24a30f13d4198517f8b62309247dcbe516da31c462788fb18d52e1e5b68c7118b2313c6358c6502e254c255cc8492bc90dbe5628ab919de0dcc1b78b868997132c77b517d882215da78fc2831e3d) (ReplayFast.packedGroup 6 0x51167ac82831f1d36fe6df8b54a87b145c7ea4d878baa17642ed8d86a4a349441ec542388ea4fc6368837ca5e742247ec830f20c5433e40f92f2828729540a14ef793763f946774bff97fe33ba5a3d0cf0a12438a49ad3f11ded0bde17b89348437086c5a34d178aa6345a1cec81d07390ad62f282b48677032419d5009879240222c9c0a90b253d0602e8f4094bb092c52e42a3901e0a8a0bac84b02e9508641e95cc970f0d3c5c34fe9903e3fa212ec31304b93fe63f98ff88ed718f43b54b47841a2d1a55dc51715751f861df87e0944f10245135007a00e505a1cec8290739507636d86dd1175005e4cb826d002d45be8b78dcd03f550661fe942107f5503e8428f9b03aa431287ec3fd07f62084a23458386e6160a7c0cf8117b53e367f581d503a63e327f5cfeb21fa07447d5540d82621542537d06d1f2641047b2907d14de41c25edcbdb06892a06318851515014b6e11a92daa81318843c59566a2b3456448652d7903e4b5a9f8c0312a811a9635283aaa72f03644514fe5a7e24e5a784cfe51e114fe60218724a0af41ac83e831120ad4fde1368346a7e34fc47f0831521214fc618b83191f992ffe5ff837116a14e5e835907d06363f2a408c13905fd0576408815c896712c42598821272d4fbe47494b683d307a467653e5a9060df28b6d16d1f3d4f861418fc4a2db063c7ac4935a2da009229dc55f0efa05cc49a853aa7b7433c7ed850d21c5453680d91530a1a45328ccd1991f454f1e8dc942685b7099c16d53c59ef659dc86553bfa11a1e6c848429d853a09129d8c015272b4e54310947ca4e349c4315461d8c3a0e029d7c655112f18cc44b53a581de12da1f2c3e505fd4e6e1558a4886fb0df49ccc29704892e366ae867b1abd07ce5c681f2a66b0fe442e5327a93e03c697080f08b3328ec99a8a4881e34c9c8b1861701e101a62de80690b314e5e10886068d870b7c36182e0a71b0a64348437da71a1a441be538d85320df29c4c63b0bb934a63f387ef1a510df61be9387a6fa4e0e163923ea70331c4a688c6a9ff73fec675537d8dae4c66b00857921eb548c3b790dca03b148484b4fe79fce445480e830f21e929264e882de85b70b6c5245315847e296260acc15076e5762987c9c112dd43be11785f49ff72e2467794a719853f9e7f3831b062643ba7f3cfe706223fea974d673211129e642387a686fb0b1c164837d070d28267b3908d204e0a0c98c437d94121b5c1be935526da0af412886430d664ba4232838117b64c3a1bec2c914f24d5436b8a0906fa0c9415e931526db36e47d992678482172c9334a7984a2282453c82410b964d0e9a1964894f34d5436b82bd1b7229e498a536ba76239629b4c5cb03f53fd60468ff4a6b336e49c68fb2a6ab0a2c1c3534fa132428c282909ca68b59442839658a687059409981f8a67b001c4dc4a09857a2822997c337295d33466688cd907663002996d3b72372527a994c6d70edd110629e8440a64f4b848b18a3b2b2e0b7a504c57914114876145921ca637104c4ea83a51c214ba695992e8a62b0b1c359931525d211e49595319a11a3d9c83f8351204d3fde7fb9084a62b4244495908d1ece41fc8459027142a21c64388e8ea623509c98052e9925642347b3904320fe025431989b894131b5c3b78a09058e0e1c1c0828b25d2509cb0d8b3119cd2826323804326c2059409a81310702282451b530fabe2303c89d8380941350dc3c5801685f7282417d530ba3ca34ba984c2e114760b7c417882913a204d4af95301aa46437251bd29502ca28dc09a834885f728ec16f821f05f627423a8cc7116862f0c6aa87511af54beea2492fb2b8e30c297dc3c3076e348297ac0971371449e5848c6d098631aa4bfc6e112fd29be31c9126856b0ad4420884b1b6d03be0778a6e98230ec460852f3904219c2976c6e102b907a659184c319d5078e0f481e3044d4ba69a592e923714a5600994768e871d0ca065151946e0d226fbcdf715b944be5a18d7b09823552893c095156112a617f8ddf060204e4254956a892b358461285ab1ab1124e24a8493225e146c893512f89264a548975131976e319403a8b368e83207c97643a5a9ea573c1d24495ab82125489884fd22a10e961d383a50e825072977c67b0e19480e33d92028523119414852ed904e20bc75f52e9a5d2573a975c0112c494ba6a7a921489570f842554c43860255ac6ef4c1598860ee460a52d7904e20bc4198ebea24f14148934e7f9cfe52221a0c3410d7927e6016804f13f143ce61584bf18453ffe23d956c9fcb3ffc18c830d1fc93ffe7ff830b21e53efe5ea92d71f7d312662492fca5bf40a44a89092a5ab28e43ff52b39f2a42140808f66a21300541824feda5aa182a707c5af085d028e0518e0e9f7f2f549594acf8da22b3c96f8b20959f2b3c7f684d32212215c39186e9235e135c9a3929b01422bb47e54acfa5be2c8415d82c525be3fb4269932f20da3d9483d9041159e3efa6eac53f1ba94b8e51e8722a5bf100c7f6401b803603dc09c4307860e07da53dc84114f603528fad091211e1f5c84540f382fe03ca7f6cfb51fda2c8659091c7ab5647d46774fed9b760b1c6dd960105721bf42bc909b1ee6436c896904a886f3e2c0808fd481e703cc21b4fbfa0d63ecca06906b1b733efc6dc4fb5ac0256f2034c2170432)) (q (ReplayFast.packedGroup 6 0x6e45ea4f2d8d3a47648e84be79e5a2f9c5f04741a492380c8d343e5903e0ce41f245498e82152295bc649008149c623c82cca4330a3c94952078c7a1a225e4c30b1791469e5678690a3470c6489c443f887e0d0a8c5c03723090a5614a8244a313253c10594dd0a7145be1c49460a2c30a3c90c4aa382022a8a876c6d127c942b692493f09fe70a649484f33831e145c0ab487f8c820a64331868e868318dc1a040bd812a462443f898d28e602f41dd8ce29e570a5c1ce4edfa42a4d2a559d0df1eea2acc8564c7d98fa37de0fc857898fb31f46fb90749cff18dc38392d89bef034c36b83d703f2173c9bb917103f6509c2a68d418086518a66ec0971d6a4dd49af4cdb99ba43b47f94c7d913a2c8263dd30724792f365db8c7b179a350263dccef06e2336a5cdcd1521f11a16b2786852cb90e5640f8394970f0f5c7994b4787ae034cb2792d11e651e9642487a48d0b1b3c42883d701a6173cb278f330d0a4b4238ac2991cfd173626b808b159d164e40288032772192c51c41f987ae07e229dc8450a7507e62e69649264a1c5423281f88a83150411341f98e2a4c942338715264a50cc2ff88530b9a0f5c0fc8803099a164a56cd2f9083d237e9a79449168d132683d8f93099241b238ac3d70b9a1b5c0698714911710e477847e7812e24d238ac80526921232362d47926ea338a2f3c859258107ae0f588de8b0b2e6c24944bd8c36185c2f343d590a218f43f386c50e2a3cac95b43918e0e0d020f6d1f3287e4fb20d5c40d15b1067676f8b2c82630e4491e412d8466157c3be837119ad046e1b888450efa157c37080d904620f840b985d915be4ff4481890711fe227c4a6820b12f60674a16809b0b0a04b41c8806d00e606aa087c3711bed04266b9842f1a6903060218243111617940608245021e044c8f880e501ce3c5c08d81370212468c04683d5170d046e122927082130914121810f022603ac44585e5028a0d2c26b8108821f03040f6808c8213283c26b8b6d18da318c63384bd0ab903064458043028a090c1f1834b09ae2db4636884b023612ec2ae8c670262043c084817f01821c9263cc24523e104c604681310086090c1f1916e8237222c26b8c6d10962db402181450696046c07280e701d6291c78b8c63026e12f42ae838318ce03a48d1411b8486046a445c131111631aa08dc2450235283e507884b18f9283e63c884518f505962b38235141e0662098d53507060f8c0218243273e52cc0b28b7b026203a4200881f06924ae413b5115848a481a10dd23f0af1043e084821b021d0a9e34e82a6a15308ec11a8ba68bbb18f42ee4ff59042469a7f7c66323153ede38d86909ed71d54aab94d29e8f20e419c8dde9cff0a6c5674e219c4239fa179c31305e53cce2e781fa9e3f35242608b3686fb1b3c1be4d3b886a153a2e0cc2d1602308c2e08c1883d734ec0f58fb69a8f017c19e4cd1ac46428261ec81f29310e76066839d022e135404696010af2593c9804aa38e0e3c7a53fc0e915451fd670885f706610e76066839c8a8315047f747bd8fb63c4487447bba1c21f648714667805200bc7ae459d8c6a18bc87342618cae098222cc9511ed50e767a5839d1e8e0f447a5839d1e8e42a4799825107ae291c08b828b0702521ca3f959526210e76a4184d706fa0e74a5592251e961164121837b23e248fc9bf84010bc6207408b94831e960b342ce848d29524584a90459dac021744231859d23e6088ca9192fb222911661ce94ab022e13541a5828b022e520c1c0825308b212ecb008db91fea349a22cc2cd244a045c68a8805258a116440f85f9244a0d24402859f022e12ec2e195cf0662334222cc7ff25aa1ef43dd87c12b5e50da1cec4d729060df408b84d52956580486e839d1b66548a1ced60105160ae46a382532956045ca4184bb244a3d2c1a584d707021fd4a578349091a29fc27a8141242a573c720839d079a116499a86671d7d29fe1d78e111a4d1fd608b94ab2c02437425d834b09ae1fd4a91960114fe30f2a57c82706724a3465b54aba4fa045aa53c5cf03f13eee34594709a2b208441487fe83d73eec0f54cd19a5e272c6ad4c1199a234541de8c10a93b013ca4747f58fea4cd29f0d2970f553a866bd867b1af935be6b7867b1ad903d619380f4843b3f749f08f5c814f029c10e86ad1d414ce65f28c2f0cf630b2985c7d9226f1a743b04d318c3e569a693d30b1ab530f62cf83af187a34c489b8d2723ca15bc6b54d319a6634dc6978c19267234c2a4dcfcd210e142c83f4b8d971a31929dcc6172cbd44d63e59134a26f30acafc8c18a26b4ee4a1f5133a5ae15426abcd57226e44d431a9132a26f18bc31891369a2b345460c47618c6a1d82a47d2a7005a53326b1cd6318d549c652391eea2b3272c6ba4ab3a2b2271a434c63910d116466bc8c2d2b9235ca09fd381189d02a609f80a90b222aca2d2c6310b4942e61f18f4b23e242e26b1cd750cf635ca613c0c7244916963cd875e89bf0ea4972927081c303842ad85a481c3137c07045a5984e16946b154318dfe50c2a44d0a121d2419c4b48fdea8fb00fc12a547b8506439a2fac8410be950f684b943d21851e267208788a8ef09949ec54558c6610625fecf8b1f4e0c4c7c843e587ca2ff2a25d03b1f8a0c4c81154498a36140c86a41e183c2057aa23c2832061) (q (ReplayFast.packedGroup 6 0x1a6c9e143e79b2a3742116c22d15fe36fa1f1c3e307cd23763bf8a78917b148445e48698d3a0d023b6ca3d0dde502446e46e7861a516a342c18d1551197e7d2810121910f9696b92088383013c530879b24da0cd20a4c1490532492485041499c063de47f980150532190432f945107ca052447a951d150a25147fa8c170d21052614c92cb1f4a070434282b921d2148431c814920a202542224685a11e0a6496581c1029243a431c8521063604f400584451f49197e32f814905324b2c37380f91d4a3e9408090c90d221db434293e48dcf0a6434892fd09ae21a46d4465f85320524924938b291107069c58fde82934e2c7ef8299029207041d790e9248a4b2c49581d121c1074e5db807517cd052614c8641253a052414c92cb0dce0ae40e988f705321a4432f937491ef21fc14c85f70aee10441c146e791ee1d2443f82991fe6009c00a92cb24924e2c8508ea52c463e948289039216218e48de824d012a1b9c4868ab1024e218486490d323d61a447db87170a52344a47bce031ef1052614c92491c06436c0a488f713023e0c8de890d023a2ccc1c14981862604944e7889512263b6485048f791ee070614c92cb0382423a47bc29925960ebc49581d121d223dc3fd90e091ef190414c8ada8edb1c6c38b876c82930a649658641029223dc8348fa9136a074487b87fb15b523de14c94571fe60054965864111ee43a44a2d51d079a2a1247bc1d311ea446c0e78fc291eb0f9439d8a850fe21fa441c8a3d2251052614c92cb029207060e78fa48293423c83390db1c063de47f98011002a0a649ca82b9004e4b2c924892b11ea07041a5822b01f63a9c8508ea320a240e48de8407009e24344e481210292049c10590d3120e48541f683c519b123d60c78519214240e431c949c90d31a1458047678a4218e474546e7880e014489545818c6e4bd219ac2831c7d026631a872b005621a48de96070faa1f444868917121e226404c42d38ab6590a12ec5210066101c39581250ece397c89c813d0faa1f4448689130452070408e89951c360bcca2d8171269a1dfc47b88f911ea23a41058981066a024434b825c81bf00cc2908868813325a45658229023a0bcc0d18e1b0e56049412785210066101c4e780df07321a7445d8099128a19444e240998096026442f40df8efe0f7c0b88125049e00cc20388f711f223d447489af041626042c0943901be194437f869705a61b9a730c1a30fca4caca7789c31392012c1054d258ca21a5c8eb40799cb2245c43d890d231a195c141804f0a6e3a3c44b9441272e01e2691c283274532562908e6083a732540e981cf1f8132567d881d1222d26d687881cf1f51003e058806d001d25164a289b528712cae5958d231a4a367c64a48aba62222ac28f8507229d3e267c28f891a2e14748a94aaf8fb218d45574e618c7204943958e6090d321a472753e5ad262c029c2c6d10d214ad623196348ecf18d43b392b51cbd477e080802910f6220c03b800723bd4dd614c93849adf35bc634535f8dc20b6236cc8450db1351e3328a3a880b3d94836906f20f2101472c4d3b8af215d420191549373025431b8ab1080e1a740e481c100523c0c1a089b7137220fc48680fb234a395c3708711133e082c090804d13912cce1928e1a906700b48d5425b9066351a04fc25b013d1e364298b3281ab16b406a43e5905e0f923c1c3c90f05079e3c68d3a83bf079c12d81dea6370ebc98d4175847205d27f4c82f1fd137566ea8d1298931fcc62445a986ce16a21bfc35f06fd0b7616e941695530c64554534f8a2e18dcb0f948e98ab17140698c54a67b1724b264e4188723902599c7bf166549fe11e80c9035e0f5ca5341af835e3d2a17bc25105ed2f6634288512bbe1c7a25fcceb19ca3a4c25f8bd881ab08d42b180d49d870a0ca2290211d8640a27f8d26d14c13fae422883f1af93ebe9588b92845b08a4115822d15d13e367c68feb1f5e073c7f85197a5ae15da335d43f2952465a2a5c0e924fd09a60748268887b15342a5866b08794cee122829709ae15e4b0090751d26135cabc836b280d20962bb942720e9056e7bb8101218d048e091882502b54cd65de95d115d54c9669984c31a6947368e6829ea62322ac8a652f9805e107448b889925f224d2983c02f1776073c97cc00b02a949be027802d0c6e39641418657121a4e8c8cf801d2676463438282312b663a3a90cc6412431415e3199056a3eb001c8cf5133850a1e840ca926ea0af4cf48cf4edd859e4cb2756c28d0489218e028886328d93a5e08093789d03402c7214715a9061c5273cc2c7057a506273ac579011a28d60fc876e8f7b28d489947bba3ea1ef43dd4e73a0b24244186906a94fb29f44864e6f8c6e3b72725c637003928de26187cc9347415c184831720d1265e1c08387051628da1c2c9970609096e0578385290639e412d82bb058a268c23782c91cea3ab47378e4b1d4a3a0431c838b0fb23b724d1c0af29060b141c282bb04b639e41648e751d5a39bc74b8e4b1d4a146c4d14385a5a20e1414c83e6870b0e149e583e7a98e39ca1c2c38504ae4b4414f83e387ce0f8c1c048078506201c747444580621112694c64307aa34a296cd03920423e3c6da9028a5734ae428e851721ad4ae67ec850f1fb5476682d8fcf0626428a0f0c13303c12f561ce83868373) (ReplayFast.packedGroup 6 0x3da4902848b088626744af88b102da05bc51541078b9630942de8d59034a014c5db82290b9235842cf86b3015e120450f8f69240a34bc20c923f0c1224341d79535248a24f40ee8f5d1ef622944ac897f0b0d014e10e8d61020e055c0df8f7900a6356c2d88f7508e611ec23185d11ed23d647b6857b144a025c34d961680a7055c7bc8107043a358425d8a91151e372c6e484d509a6133459b8d5d1a9208ac90f883f0d6a1adc36f80db110a460444688f3125e24144cf8d911cd61c446978655247e0f146738d1903463a14a26886f05da14d402988b7123e10c210ec1571ef21f3c10e8f5908ee119c7b492051eda1064488898d1d6908760ab8f790f9e08747ba847308c63da47b680311e6d04a67b78129184a07e4065822082533dbc12c9323048e34bc4008553176e3dbc38e81291ab9096606682219ab62cdc95684c31aba1b3442891ae843b041c0d5c1d12a663d720abc107037e11e423e8f751eb207440a3c08d1eb9041e083847502ae3da2083cc2509763de40a384d509a613342e581f9166e35746a48f751ac22edc06d883f0fba08c408393dd230234bc48283f2828f3de461284bb1ab6051c7ba847308f6118c2e285cf1ed248147ac8f6d1ab2358420c8097121a363448c823929164bfca1a41479ab630942cf81ab0af6168c6b08bd91ac2520c9028f69083224444c681471ef23ad4069964f168e0f5c531927f1eda4ddc8b8945909b212842a841ab984a35640d585bb290625947b49205123906ae0a38e1f1ef21f3c3eb92471ef5055e23e84651eb23db40189544828f15c4a138f72827b2fac64040b7930233ba002c27d048a09f409e924924a6001405b8fa305920b1415d803f21ca456c82794530d3a12f43ec83cf0ec2087205bc005027a09f41c8962b249202dc9f890e4816f02dc8ad813d000a40dc027827d2492494c318802d0c6e397c4868917122624448c68899110626544c680bd028e0874021922925a2186c25e87d9155e468430583110c1e184c34b90650ebe2ec409a8845064a098c0ab810111a5055e44191c10175051e98381cf158d02de0029037027a09f492492530c620b1c8728e5f1222263448b8883121a469431b804f04963a7474f802d080e0ae4827922f11961a7472b8d4519c627241c487b705a2096441f811f235222ec3978727060a4192002c13d04fa49249298631050618cc4e3890d122e244c48891a5110626544c680b7043a54149689039097a051ca22815722b60ae44e2902125b23b0c0028b4b245e232c72b8ce30e0a03fc9a88a8282af1f648d0860b0c2619ec3af4147816e0f3c10e40b7827a09f492492530c62271c488898d0506273c25e80b71f1e0b2416282bb2072456c81087d906361a74944867b0d0d02de4e784bd027a09f492492530c62271c48b888310f62434141815722b60b1c81c80b700ea2b2c81189c5024e06ac72e92150442408205bc9c5005a002c00480b7028e4a9a0abc9c7122e220c319802d0636073c4d48157001612624e7c13d04fa49249298631138e245c441890d0c660a0c325947d288a0a048188127138a456c0e78ac706ad27160168407057240844e4806f2959221e0e892f88c6304f4318821d0a42142c25e8281035518c609e827d00864b4425e850928c606aa1c8c28504fe40da0d5d44721a104f613e92491ed206ac7bd92d1043a04f42858f7105031ce441b413d9eee09f47af82812c56492409e93f11ef104f67bb827d1ebe06ac7bd9453007e511401392d1043a49247b486331cbe243448b8911234a220c4c6813d22b60ae47b08db51196351472b94ad19c62af411581d10f6e495406c8886827b09f49248f691cbe245c4418899121a46344889453004e00543198657039e02f49838bbb017608c4003800b012204f41878f630e7645cc192826307221a5c16b88d9111a041c73f87cf248d0e463198fe307224cfc44741ab84fa3ddc9248f690e9218c410e85210356005401f9445139e3de472f89c51222184c393872b0e5226347b18f71060a0e244658f611cba46848ad49cf9eee09f47af8281215a58aa4e2cf770e9218c410e81ab007e511413e8f5f24923da429084070cae397c4868913122214b44ca898d138906ae13e92491ed209543238f7903563d6415d82c51ec24c2c8ad41ab84fa3d7c7bb82550c8e3de49248f690a42101c32b8e5f121a244c4888995131a06ac29689c59ec20ae48ad831b155d06ae13e82550c8e3de49248f691cbe24344898995122226340d58f710c261cac8d08f6322b6485415c838911963d82318c27d1eee49247b484bd008654144e78f79079e511472f890d122624444ca898d138a06ae7bb86311ebe195c39481ab1ec20ae48ad87d90ebe19ec30549cf9ed214244e2d4631ee112f67bd947b20750abe157802485630a2c25e825484d7294413582b0936b146c7f048038caa2b32076c2a905c620a4076459985521662391c6cf17351c7642b84bb0d9a1c7491687228e3b172442b84bb2aba0f8c36684bb0e3a200c38a8c488e3b0f8c41491b70e39268e2608d5c8c0f3c8c303497f8e521434093919485630ac41579264900f0f844bf426788f649c20dac657100d03b615480ed075606d4128802504ce29224c0c9a31ce520c68639071219620c47ea4945a18e195485348f787c63cac14f48f5812e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x197471d92190e2e1c6c34340a9858602a4a418ef2853b025c2ed85d72d5e24ea054c2c31d5e18e401880a91e8a14543b18f1b053a24dc782429d85863abc23e8f550a2a17642ea8e4f121a244c4308957085a15a46ec879f053a3b0249bc5db09423522054ceaf0c720b0c49b8f05133a3ce429e80651e361d8c28d94931e9d019629e84a10876361c05485ff00c926761618eaf0c7214243b184e11e36250c2318913142a3d3a49bc2c313463d540188eaf0c72539449b8f1b1e7226747a78a15121a21842168e031bb126762eb85d51339268e0188eaf0c720b0c2eb85d5090a539449b851b1e363ce47a7899d8bee162c6b5458d885648c2067c58d019d11f628a847c930b390c6eb49538bb217543cd856912a65152492c515124911f62ec85d508f924ee2eb85d52d65248e48981d112751d8eb5a89231d6d13e631c8e4f2446243c30889848907390c6e74471857a278a161c2c31d5e0af46f28a031c9a11d473d84710a3611e474c44718c72280c2388482890b393c215d1dd085511160ea844489071194741447d8ec6393a238c4f91d6d0b0e75782c30bae175423e8471090a120c4f189df140227c4228851b125225942da87db12ff0b1c3d9495f8a361484716495992c216da216c5db0bb210b232dc65b0edd17a638293c915061cac45288bb0ca650c216fca052ae236420f9c2372cc506be33d86d9102a1eaa076c0ed194105ee3398004818f05ec06340ed81da09140f989591cc6033490084bb035e2edc6ad8eb1065d07ce0768c64835f0d842f440ed9942256416f83eb075e06bc0768c10835f03a411e8a07019206bc0f942df92b20fac5e68ca11cc60b7c13283811f690b7e4ac8ca105be4b14417815707d6257c1c042df994203a416f895907d62f3415c906a92bf094c128876127fe45424accca11a5e29fc69793991ffa0ae4275491f8af23f62469c76f116f548c7f048ab89ae380c1ce8690910b0edc925483984fa1a44002465b9f76214432d47eda7b61fb47eb85051fc1204640888ab202e3f82408c8ab229a3f842829014900307e404647eda7b6141c28f90d48fcb052c7e643e387c653123eec3e317a91dae1f18d2881470f8c051476187c63caa1eac3e307a915261f18548873b0f8c1ce472f87c61daa392c3e31e8d1c761f193f88d9b0f8c40846ab87c64712354c3e3188507ce1f181f283c70f8c0f144a987c612a2343c3e31ba9196e1f191b68c8b0f8c963463187c644f209cc3e3027107961f181e48beb0f8c80945e387c61aa22e7c3e30d5516ee1f18ebe8b330f8c3f6458787c63fe22a8c3e3190915061f18fe880bf0f8c02f453587c63d02279c3e31c2d01961f18064897b0f8c6ef44b387c6373224cc3e31b0512561f18dc084f70f8c13d447787c6178a217c3e318650fce1f18c2082770f8c09d43b987c61c9215ac3e316f5089e1f1883883ef0f8c11341b1898657e2067c3e30a81032e03a8ba68113358c6388c6d0112032c584912704720ad41dc8c5b019e10bc35d40cf878e06c411f859f0b4611dc0fb8c69019e518ca1f43b9856a358c0658b090472449c0448c7107e602bc1dc96090be90ee66378d6312da26943db8c6d07a25a6423b92550772313a23bc59f0b46196c63442b58196449c584808918de31b46388d63056a175499c919d1cca25ac4b689a5085e316c1ee87b707761f943f18793286110be5198a3126620f140ba8c46819731bc6388d6316da032c99c94cb189d032e04483d1019211da044cc6f18e2358c63084952c120dbca619339093206c419783e3047a4bdc21780cb187e167c0449413147d12666308c7118b613c4632449598c231bc6b191271d122db21f9cc6f18e2358c1f98c61076a489c5b643f39ac631c424a933918da0fcc62383d118aa034c6b785a31b362c2423bc4eb048a030479d43f39ac631c424a933907e6032c63c43f39ac631c424a93390f6e2c2411c83f309b231549708d6f054206a4a1a896b173e23cc1dc839887e71a4499883f31ac611dc638849918b511de9988ea108ee126624a933901a63e6a24ac5b1045e39949098f4288ef347c33d8d1c87e73ee406992fb058a444a1ebc05100390e4628e89b480370f8c809801f00350b461db8fcc84c73de40c68fde84b30c3c1888fe08443063c9a7421d8efe08748d987aa843b08a4a3a41dd89b218142e5808c82af004c0ab41d986e256ea0d5c28b04a609442cc40ed81d203b20abc01f273504a61bd8dae820f0f8c61d40fd87c63084006829e80a7014c7bc80fd020d014e36880531ede35741648117166e3c7c2618d5b1b6204a47b6846d1eea06ac0fc815683571b5c24a412980a63dbc1648117166e268c7ac81291ed228944868919294a0af47b041298886014c7b78d5d0592045c59b8f1f0986356c6d88d591eb2191461c847f002a3d747ba84b303a215f46128f711a0214f427940fd80a604a47b78f7903ba35740d58d5b03b2034c07e8f1f1eea36c424a41dd9ef2014c37e87210c7e3da4902841912220aec4c691d11ec106ae26180cd166d041e02981171ede041c11081578ede548c7bd410780a603f47ba8107184a07e494f8d611e46450a083c0fd1eea06ac7ac40fd80a63dbc5db86b3151e167c2e485bd0b9635846ac8c250f6a041c7ac8117166e03f405894831eb206941148dcb1b92) (ReplayFast.packedGroup 6 0x80440681150ff613346c7865919e5045600180850bee01fc0548de5022a3874b5a891908f22434b228e32822b02a46f281cf0a2e3b3a042c5d70baa35ac04282950baa356c08a85c310260814100880d0baa35dc32c8cea822b04542ed8003099e5a9208ac1150006176c2ea84d11a9d0456054841700061364229848d262e02142ea86d703b6075408a8c15180d076e054841708a60b1c24641d580fe02a420b8de51d923f34257829d1da1045603f8de5039e07547164085800637940548031037e021423282c31d05021631680850152105c2eb85d508fa1232042c5d50bb6175c6c581b300fe0214001846303ea08fc69e8bc703f60ebc0548209101a360408a8e2d0a1e089467a41158baa176c6c08bc7029e33d2042c5d70baa176c6c581b30152105c01a85c70b8a11442cb407f83ba01fc04280a9082e00d408a873924ee076c04687390b8a06cc2468643091645c422d41db83b600d403f8115010a02a420b85db0baa364c1338451a96a1232133c5d5022a176c6c081dd10260814100880d0b8a30dc32c8cf483b700d403f873924ee077408a80850152105c2ed85d50f7e170c24686430fde1b1c2dd86f11a9d01fe04281dd0152105c01a807f29c2165424687371bc501fe0ee80850c9a171414a81dd0b86167c08a8085028a000c01a874910260814100880d0baa11440ed88a5115a23cc4e187e31a560e6415085c304ce491c03f8e4688a307742e285c3022a175460a8cd3022a07742e285d50b8630541dd8d0483bb24fc08ac003099a135426981150bee17ec2fc81dc822b02140548417006a123408a87f90edd045600184cd0bb6175c6a68e67011902160468035146a120a001c0a908d2278431b811508a2000c6f28031006a48c4a72890d13be24f424289e9010a11c2242c4512a6e000a238cf0d13b911a601a946f022b11a44f0897f090a11a44f089f10152379401885d70baa07542db896711060454238448b8e7229c2242c9f10152140c4ee80350e7211a44f086d7248d11a60548417263911466f280a90062175c2ea846913c211444f8851d12461082228c0a908d2278431b845113ba37942eb848513ae145c3b1856913bd121623489e1090a27dc27089db006a11444ee80a90e72105c29e94bb091513866f280a900621632242c03508a227746f280a908d2278431b8739006218f4a4687cf0fd21fc43fd83f30f6618ac0e786c519ba278c35789de88d300d422889dd0e7252fc6f280a90062175c2ea89f10a3a07442db89652a7511466f280a90a165ac44a08943124e258c4898e5f13c2175c2ea96b513be11b4b5989f0857f38cc7a7829d1e3502a623485db0bb217540548d65099a352a054c0a9290638546f28451090a0afc775448588d2176c2eb8485099a16f46a6448588a21754a4180a90ba63852228c62d08d202a42ed85d7090a09040fa81b308a112160548e23006a176c2eb85d51ad6353c30181b30c96116e22d857903cd11462668d4c85875ad48da9494857f074414ac5db0bae17546118c2b1b6230a2054ce7b269200d2042c733025e285a01ec633083d00d6a4180a91d5e138401a803d1bde3bac28f83cf1c2900f601a84e1015200f4757403589c2021401a802d0e2e280c1618467052a3d3c2c58f14852b3abc31c841f1226259448689190586175c2ea85b90b6a3c6c3ed84511daa0afc734408589c2280c05482c31d5e37bc77982951dd500d62708a0301520b0c75780351bde3bcc7758085052b262c2338eda810b00d46e784e11dd602a46f789851d5e147c2828e15052a3b8a01ac98509c23abc04280350a3614244af8dd71e6a0a569f5918b00b2015c0ef4035810a138401a8295079e38b214ac2c309c23d3c50180330b1624da01ac08505863abc48e80330b7237641618eaf006616e44c284851eaa0a54722803512a63c14492851092a726149ae4485806a3abc01985b9058612149ae8f04923b0214161891d079e38ca48eceaf0c725af44b2891c810b3abc4c284e1140602a41618dff1bf2370c28d8dbd2d7a1c5c4b0803310c22464b5b8df3010a37742888e551be2254c5e28dfc930b03340548de4807b146c284895f1bf23cd401e9462926f119c78a45b98c7216e2492d1dd23791c5e757863901520b0c6ff8df90b732b64b5e458baa5e5ada270ca0301520b0c757847b08c637fc6f78df30d365adc4948919128624344c491bd1bb616e4270858a8b7302a41618dff1d5e14242c5cdf5026e391c8d08dea8ad3162c6ac40a98152280a27fc1371c8d11a6a418a00815302a4219c5db0baa356c2668d48885b13346bf40a99d5e10cc21680a9124a520c77540a9885a02a475784ff08d215a423981370b72118c76d45b98bb61a6ca4589191312391c8d08ec48ad311a42b4851908e638522b4c4731dcd11a631a851508c611a227fc47309fe00c428a96b91e6113fe77384ff1dc514462ed85d9284910b6a43948308663abc05486351dd6257c01896b91e6a04dc4c2803129ca107478a890d00ca21842168f008907175c2ea96a708fb114c6b544339d5e146c282851f08fa10cca418ee288fb144428d94831dcd10ce0548eaf0b3e02bc219948305863b5c032848c88671f5c2ed85d70baa520c70a8137169a16e44b08861123210cca458eda886704dc24180510bb61764a5084331dde)) (q (ReplayFast.packedGroup 6 0x243408e802d080e3a1c390872b062616ec4b48acb05e632542cf80df01321e640c1822909c1069e4e3891710f6243449e918d069600b4339840705ce4874303902f000a43041258871009e14dc09389391ca236ac42f807b01b208c40d34721a18a3f5484b905f0e560c4c45180de8c0f47cc90e83251d1e40ba29dd09721960a04860864b069618cc339883727fe1c9c82f8a870a52181c922946f210a1c841878cfd2c4e14ec6774607a73a192c9ff857327a6181c1c38381041e483243fc8771faa04d47214877914a091221fc43f205d193e3a4909721864dbc01e879b0c9d21c643889c68ec73e6c017876310ee2aac3b788d1058e1f3c86382b9219218bc362904690ef0a048608763218a141c3258145210a07ec9ff8c03061e417a3b1c2812182192c9ff92450ede417c84281fd061e300c28588b0896b3e6c0a2851f039e431492290848883430470190cb0882049c7018f6f212e00cc2038641053221fca3e90a71f3646f4028890d122e272444c90471d760ae48424441a12e430428581271ede1a1483843758c82198c34442efa972429a0a9c27d087e40bc147948302a5072e29493b682a7431c7b7818d20be0c2c0928145212e1d8c3198eb31596142c861965b2196430439c8153064a072c1eb90a68397110429e949f297612d20a9d05f0616049484b8eb3028a596c0c68acb2196142c86087391dfa421428e802b1d0e072c0a98895122639620e5c18d00560c2c09281cb0386073c45a887310ee047447782ef06f22ae41ba48b580f601f4025804d08a110fe82f830b024a09f4193843f1ede00ac0c6804f0f6621cc03d443f8536431c82f843f219622f4458d483212d10fe339834b04ae0a7c458905f064e0c2c13e945d212e2b54853843f198d22c6325945d212e142c70090c0887710ec46b82d6914b051414d829715a620c2451c7db0fae421416390c8896f0a4425b486fa5064eb401e48358c761a22416c08d1f96132e2dc84ca903702345d48fca882b56dc20a8c1c903302347e548138ede54647f0480d82ea5a02403c317062a3f823fdc0290c5e2a8a3a5c7790f621d2c41e82c31e491fe62578db48a3f147c7cd47f38c3e186434447ef811a3f321f9c3f30d111fa642488431b6d021625380848e870bfc3a1830282f305e461347e3805e00ac7ad468f90a61fdc30046898d1e1c5434447b3a31a047441693f28ed701bc4e447418e2a1d02311c3c10c451d8e3198aba800708ac001472f91b60e4238bce3929411b1e331864c8cb323ac89f464da40e1c5497e46498eba3f82321c5611ed518b636891b08b771cac18996068b7316e42dd8b568c070b8415c93c08bf30b1c1fe45e98696094414689aa8bb743a43ce90e48bb345148a5850d2021175e2e593d28bab1fa43f882268b8f13d4a0b91f28b7705340a88b888b7305340a78c0083830a0c0e045b78cf616d61228f7687ab431c1428f6e82cf010c92381fd02cd05fe967863d10a20f5497140c7a44a05fc06340d181a2514a2cac84903e512e695c8fcf0a26426a02bc0570971099e38a84d704ce47322c6c47321c1162e269960086e7548c6858ce71a320ba48344207ab9e29aa0c2c4c30472211c03a856706e658149a08f131032081c10181848ad3052c1de8fcc849317fc124452f96c22d541b28b508a3f07447ea4511a1e62c02287d1832d01000e00185e88a0b000c403450380063d4203cc00300f10266001809889c3000c73044af800626e212ec00304b912ae00191888917000ca184485800612aa241c003245511f6001942088e3000c45144698006554a22dc00328991146001937a887b000c4be443b800622d2105c003041510ce001886e885b000c458442b8006206a1c8c00313250b0e001897a857f1fcc3f58226853b41c47ea89451ede429ca35852f106907f663e964f24760a74021864b03fa265a14ec0d3170d0a5678b922084cf017414f422589864bba104d2152435014e8988052840b4d145c596508233045c08c80eb267508066fb876e83bb02340fc889d22aa15ca0eacd171f0a3e241c8901a822b195481540a9815235dc61585b31ab502a68f4917f1ac1021621e843a80ff13f484340359f6628646dc4003800600d2032c29f00834014993400380820b2400140418006280c753804108ce382c74180330b1611ec28e8e98806b00d473d4041879e000a01ac0350c920104001c0850006118c032843300050196054811500fe14742858f3f1e6a019478081d503ba3d320eac0a900fe14742858f351c1200d203fc11500fe02a47168e290a0638940328e1903ba07547184065810a019400141dd815218cc6f28031085610720eac03500fe02a471685031c12389208ac07f0152145c2878e2c810b021403f80031bca02a401a85d70baa045478a8e1d03a214742db896512263b1c72f8f1903ba3c6a08ac08500fe000c6f280a9006200d4b5a892912ca04542c582bf03aa077638c81db8ed64e220eac0a91bca1d8c319807f1e9a24ec71841159bca5ad448c890d00fe02a408a81d51c6218cca7241d5810a000c054841703aa00d208ac085000602a420b80350a3a04547a681d58e5e1dac2464115815218cc9de4085810a16f408a80850006176c2eb842c822b045404280030bb6175c26685cb186904560428003006a204c2ed85d7040a) (q (ReplayFast.packedGroup 6 0x431c319864b2a8e41c44378823205d011e0008037287a0bac01b90c300023f547b7818f287a425c07a80032196011c82f873b234e0a640bf8690808f425c01b80471f3619cc86180011faa3dbc0c7943d1d0e0494031907105324e14864863708360d5c18784af210a0ae48234063a12e00dc0008fd51792430a023cf6f00023f5401b90c3007e0b147f9908520e20c54023905f024a0b2455d86372191011e01f8ff320e200047ea800321960b148428315015e18f401b90c3031e1cec15d82c92596432413e828f044218dc7298a3b04562aec0e18b7302421212001c74900023f5401b90c30006011c92480631ede02b47f9828b218e070481740ad806e430c0008fd50e92000c0318f6f031e41c418c8b8880c7000470196751061000e0008fd5006e430c84b80031c06431c3cd85bb10ee417a001d0970c7200047ea8037218614643a48e871ede000c0c78ed91596431c486891720be469443d8063205e20cca4e90711fe600fc7cd80ad1fee0ae416390470ff24322056c037218600047ea818f1e66589c0e780b12182421490a8e5d058e0e2482382a72191018e01b90c31ede3b644898957132a245c478864100023f540c78acb20be18e428c828f28fa4a4408b8011052609e48388741064a1e7c18c8ae317220ddc306856d1d523cca000c69f00c6432c0008f6f006e430c84b936f1db2000c48b90c710f64e2c8388833087d018e0008f6f00c6432401b90c325a209f405690c727164dc4838902f032a013c9a48e4b212d02b605682ee82b300a431788f4815b000401b90c3082e000c27e81672181000601b90c31c06431c9cc9071015a4b4413e828d205e056484b8ebd130646340d3800104c20c94193917520bd069e01b90c3273241c405692d1051a40bc70190c702b2425c75e8987122a018c91890c882b34d24056d39920e2432c056830d10fe417a056c0372186380c86390cb0f3633ba031c0ad1c0600dc86180ad271641c47b78195058e421403190cb062e2e22056c0372186018c86590c70f360b1c84280ad1e5e41c2056c647057a411c1648f9b2a0a09f401b90c300c6432c3cd82c726c2551c8178f6f0cae00a419a864f130e11fc440940f28f1018e163803721864d2484b8063015a431c0ac93cb06fa000ca5a84fd2181056684290712a6e417c0a9c30919dd02b616482bd25a20b1c842864700864e2c14790712a6e40bc056905f064e0c24661406380c6431c36881da80c74d2401b90c30f4241c41be876e806f018c6a080631faa056401b842920e2054c27a853d214e14a47b7818d005609f40d38873053a218414791eb205d10a67ea815900c600dc14c8281218e432ca4190970a42000a0b3c1370e72059a0acc42908823f540ac90cb29064072220c28100c510a66a0806282b300dc7b781590c8251f408b913082b300dc8639249000503d613e828f0e41018e07a90cb218200dc0ac8fd50086520c84b85090006431c21483cf1f36397c486811d00c64e7c82f4063a71641c4031843f959240ba214d0c901ea432c0ac8fd5006e520c86090970a12000c863938b20e20b1c842831719cd056607a8159290611020acc0f521964304286815881eb03d45698d3b20e10f5638a965c85df4d2484b40f581ea430473a8fd50a16141c84b90c509020f5207ac0f504fa0bbc73a8fd50c9651f41eac4b50ec50bbe07a80371ede41c41ea827f205e0bbc39d947085df09f432592930eda196a07ac0f51cea3f52175c003218d03d607a8159290651c439d905f061e421416292451555056601b90c72906000a07ad0c1024e00dc7b7802b01ea41c40c68159112621d417590c71d6622c2175c0370d8e069e1778f6e81eb22c401b84170006431c14c8c50806f4e64a419071006e3f5484b8e03218e03d482f81a7219622f4756902e834f41c401b8fd501ea192c01c8255104610fa07ac03710ee3f5201bce031cea432c8639483048a0a5c838879d212e3ab4817803710fe518c82f80f52181000e0d38fd5000654dc82f4003834e3f5402190971ede271c48b887b005a0bac8388ce70006432c73a92d11172430c13e902f009e29f403d86091d61000e1278fd5212e271c4898995122e220c4868633005a101c743872b0622421416390c90852430c3cd85a50bd60b1415c8f9b208e36d489688cb0d3a000ca5644298086243449e94632a6a4304a3285290aee4f4c1c3828b14fa40ba175cf6f0ce60f546739097138e2874127890d234a00b42038e870612421416382b9058a43248238f9b20ae36d489688cb1cae02c407f80fb26be0bac0d1885f11b2013410541a79ede425c0a281a720be147c092907106163aca0d3d0971ede271c48b887b0ce600b40d3907107aa063403d80090d0a2b4c86541a7a12e2b4c0a289c7121a24f44308673005a432c0d390a7128a0144a3589750a5a430449c872908520934525904705723fda214c127092224f42148a27011e111c27390b48a5b19cc8f98745064a40bc0028ad48a3f3f5484b8f6f138e243449e88610c0e147c0c790c30a7619547ab946a8a3f181c7ea905f024a093c84b8f6f138e24444c6890d0c66101c9458357061e42141628f9b0a3e0b1c86482b9208e44b446582ed19c61c14296941d08d3194c2344721a88240ba303cfd520be049484b8f6f138e244c4ca89171132) (ReplayFast.packedGroup 6 0x433432c93130a591aa6a41961b24c6023225bd123096e449428c90028bbb1aa407586cc8a5f21542ee431597fe14bc1b583148e33082c46c935e8c7b1e944d38890889708c49c8441f883e0e849c6441f883e18f438a838707f2112c0e043d587aa2a72389c0db0de71b7c907931e8de335d469b8d1f1a0e30ba372c4d108bd040e11881028dab190434445858b0a124c09b81d481db0cc4076467d86de20922e6c7150b9919361e693728bf318d436241d781f6075a2dcc2390dc9166e0468c091f95040e06c810289d716e445b44b7ac72448a244cc9b065e3292236d3bf141111ae0ea80ec88831f3c409442587861f921d5c21502350b2e123920a8523130490f41e798c62c242608c6c807758049804003a1da1b5c0018441058e0ff4410821103ce00ec38986cb0daa1b44b079055096e0b2c002829085974e848bc93b7200e46e20f3c00303ce00ea148c6912c12022486c41e78da21c4c310861720aa0b1c1fd83fd041e084440f81e7104a0a443378347069d0a463788291250100ee82a86d100761c6426c403b8006415436882cb0241000e16383fd103a207c1fd820d09d64fd436b86d10bf24154001846b08ea11fc212803b0b3619f459a84fb2291000e27582c90bf2402c1fe881d103e0fec107820d27ea1b5c236800309120af412895bf075647b43b782ff0de60dca001c5f907fa208427586d120aa119401c80028bf3415432385f9103e2074410885510b21b2c9fa82c7057a39e4220820d041e08441d582c909d6193414f8721052219bc993865926591c8680092fb256519368c8869f05224a0464b8b350c9911b601c847908da1c643688609010e2c94090471ba3fa35d238cc2c702cd1bce235846d09734ae425c909c85070a0c03d41db8e2a076a367cb9320d51b1e1988bcc897b0f4c391427784ee12f2205c1a508151a8eb108f768c9b548c3b7914a8c0735dc2bc8d7d1ac2158487a457d8dbe212c498427785fe09dc36643a18e2a0e1c2be83a10c821c547468a3d274d0e869ba86610fe63fcc00987152596458432087190e360b341f982b707420e1c20087b9070515f638a86ef0c9a1c6c32096850af912563d492971199058e38a8e8d10a21b3c7f9864126ea4b2c0098015147a0fccb428661059a1f049ad84950c06058a326c64d0da22842326c715070d15f69e0838688971fac1f94385824e15f4457895880ff422403f907e864f00e4122829708060c9c0b383fb07fa021c107881f00ba325c2bc90dc864f091414b82c5078a36bc9fa829708063ab401c907d20760e1412181190002042c2798fe1064e505c2bb86c6864f1b341934385a07641f42018087237e402c8ff83851fc20bfc193d069064e0c2c6678f0b0c9a2fec3518cbe870b0e1422546c7a84e4372001c08700061362165c4eb048a0b2a34fc66310691a16330883485630ac400893b08cb74f5c9a0464fa42a36b2326ccc919dd162667c8c0319f633fc3da88410b1113f627e8f0887730fdc1dc455b98de319c6358b6d1d962a5462742d38ab6506c94b82d28c8b0c6c7e4461b84b2403a306c25906263f32303d5190b5a38dc4078a7a8b9f128424645bb824a0c9c3d9453b892630e4408441f8b0e177212dc02d083d084e12d82128a5b1f2477d439787860e5a0c2c67b0309046625d81188a432114901451f805a348a283c1451f1113f64038cda89cf21343f441d984660762270d483101109de26b8276898b093479641238126048a25ac40910c5122e28a8b44837b06f489a40e18bca0382242c7050915111e12190b88427084c3224441858e0fea214c20f043e18c220dc4cd0001074e12283d107a610a40e9841a887f5a7c62741d380c610fc57685b903a510fe04688d2885302343b78b8d26722e7c0a888b688371a447bb440b9cd60f049c9880a86fb1de4161437780c6476a1abce9122190cde3799624862f46647cf431596c20d8c60f412189b20482183cab32139048659a800081eb30346868ffb01ea0482179c19505df014472542eb89a2548214ec1fd01190a4e77c907484f308dc0d342778dde1bb4a7641c98e9622ea04cc3130131037e3958031080e0c4c4d8812501be46f44b485bb159624340e4883d0306047427082f28443102c0ac41c380c6100a04fc2b5013e1dd408941c19b5219320d3c843098a284a0b3c06309d503062e7924680c7090c066871302ce1354a11817f23de3d2c8f880e701ca069c0318401103a3edc1c180c1000a09dc19b8d30818303343898167284605fc7a591f123de03940d384d500c6090c6d9834b0182582418388fa80c705fc7a591f123de03940d380e702ce12ec6d984d7078a0f440e08063265e20e409f41c18c3e340c13b81c280c70f441e2817f23de039c8f8922502ce12ec6d992490696018c1c190190382491c0e182770c2e15e491482551b5a00546658d61184a356c6af952519cd070e002813e8383188430d82772275069e6d984d70ec2566460792470e6e173c1fc95a682ff20ac1224167a22a0a5c08b4121974a3484a658d1e81eb1794453900c815b0f1c8bb82e722d5018e26b919111564b3c2c3937e808f011c8444057972641d201dc03b084a46fcaed4047a0d61e84846403794ae2f6a001c05d00ad0006a4180011c06011a000c04700023f5484b8033006e50f400190cb2186)))) (q (q (ReplayFast.packedGroup 6 0x8f47a983e303ea10bc072845f0086009453a92470fba15e4b00829500ad020604080ab04a6016c08984d50fba0dbc7da40ab8c9602060ae81bd027e0bac055815d0c42059c02d80cd1e9648940618113010209a40dd82b703da05f2040c05b0226057409f80ab05d61f74310816700b603347a580c3022602040f681790a960adc0bec7cb196e088a0bcd48302260d54061805b01f2199433492bb26660f644ea92291f1a06e2040c16700b6033491280c3000644fc1a3950104e20adc1cd8080827f0574310805b019a489406181130006520c16683d9071204fc88381ed2a9205f40dd817906de4ad493541bd8c42030c3b941bb873a4fda09fc0cd02ce1b94009825502fa028400182cd075e13542bc84d100b60e74089948309aa07545e6813f052e206a0bec0c3258605760b38003019a016c7a580c3022618ac0ae87390f8e0bac92882cc82bb059c066808d000618ac221805b1e96030c089948309aa12ec0be81bb059a0f641d688eb037a384427d858902ba41da0ddc0030c5605f404680c3057202020bec05b1e96030c089800306960e740be82b9037627543e28e91075106ee046811309aa3f342e98ba909a20a5a0bec2cd06ae0f620b3c0cd0186044c26a84d702ce21742f141678006520c246415da1c60c647ed40c38226030c1c381bb0516030c089838102fa2b4c02d81670691030e061811306de31f4063c11309aa12ec0ae881b2c020cba061c17d09ae59740dd805b02fa044c001948309aa0a7c32582510146031c061919322c6129421a8dc7044e1fc4ab1864b0e7218ac24682bb0d61030e26a85790185031e02d80c68187016c2a780c30f5906ee0be8735106d05f60be81131726000c104839502fa07f4046834b0226520c26a805b06de2f340b3834504ba485427a95cf0376299a12ec579066108260be811317260d2c02d8167179a0f340fe808d2906135410487910ae6586a104c209068906ee70982f7238505f6089817d2c9e016c25d81bb075e1f7412e4297811a0334001948309764c0c8f2895d0b3e154c5da8907091a541c235425d90364d5c8f241bbac9e05f40898003097620142cf81791396206a0bec4d503fa05740bcc11300b61f720b3c17d02f1057604685d31f9504fe5c78fb4823f1f841df815c8187030c912411382ce0f1403193f51416090c02d80cd244a3d2c23b825d0376135425d811322c60a7c09f411381f2016ca418003037609740668297078a018c9fa91db103e282c1218113244a135425d8c97027e0ae41288a47023e15e47b982e50602424c82b90ae860300a4204805110fa4592172cf97235a3e62159c439293d0a5e8508f7921ca415c7d2428d861e1d9a12ec1bb000a09f4121805b00c6059c1bb881f058a48947a591f1088e0d1435586170c420f1488482548377135c348864109ae0ddc8c886890a5e199402d86f51b66059c03193f5078a0c0404684eb06e5005e8768016800713542bc800321da13542bc9601164241d2084cd730ac604220dcd0ff1efa3eac87d81ada6d602ea067c0cf09ed065e5dc907482c3274452a81f6827305848c2940d0ae5044634e86f6821b463c8fb8a8282170fbc48189af004103b60218f16814f0c4c12e40819fca0202051cb211049020e5e58319061a3f2202dc65909aa020c02d8b212b79016e04184d500b612ec0358a0b1ffa4fd40518c8316f23294655819717dd028e268808300b63ff426a8a0b27ea12ec08883fb078a028c053967106ee20ec28c8e0307c226ec2bb8a65181a403468690ef045e25acb0292ab064e1e4c24240a789ae2efc676836b0b21028e7158d74813f0dac4124083848a14643b0405ba906016a040c7bb089a302a02dc2b909aa15e4122810d052e0a340b381110216020c04085190b1e118c04f94e30566094c26a805b28c6485427e92b11e16015a02dc09f048a14640868297057a0a340b380a30222042c04180810b1e118ca7182b3003e016c12984d109aa135c2a480a7104a4ac431885f50c4255ac42e81fd09e614b45e640a38222027c051805b09a213541228083021614d4a7b854723720ae40b380a797260e04966409f80b60914701825309a20204041810b0222009409c809f104e207441486ad073e4d6c05383a3051a06e479e84de813f0444085824501060204012813b00b61344076881f013e14d490494f6813f044412280ed103e042c0418081004a04e404f8e0304a6043414b8ead05724884867816714b20bf460886ce81db0914040811102160434041858f08c6009409d81bb01da187c088810b048a020c0408519057a094c086858f09aa06b42e882b925a906b612280830222042c0408025013e043415c81ac81db1354088810b021a091404180810b1e0af402d8025013e04e409d84630376293c15b95a706760f342e8405b848a146412984d109aa0204041810b02220b3c15682ab04d2009404f8139027613b461e805b0e8e465c076405b86ee0914085882905ca2b0402d8b931049163e26882bd091a1c8ca9087c30b1e19ac12982688e47134424680ab2a42009409d8f068a3314643b74721995e41b483c93af20dd1b367c9907703a2132228ccdb324fa146432cc4d52c011466122939d04a64ffc14b82531d5a3ebc83a4501a0ea3f2c2808519221519260a786488a5b075419891870302) (ReplayFast.packedGroup 6 0x35ec83a85750af2028c4608d3503da017a051cbbf10ce018c83a85790aea07f46bd8d79075e017c2018d3480bf09042948d5d0eaa2efc03183ef0466359c66b810b11fe2404339880f1a1e485c4d2869323860604a0b85a704ae35b473b81b31b62017c6a8843911161b4c0a08ca705ba05841328423048a1012031c109185a0d2c0518d7300c634d48fc890712e635745df80d503e904261a580a31ae6018c6ae85af02122efa031c063185a0754676406387a2018a0eac0a31ae6018c1d7834b1aba06fc0a88d790ac24a840ea8590814735e41008d7b107a3574676875b00c60ebc1a58a9b01460f441e58bbf1a6a34740a78867046607643db895507ce359c8e988ff0ef61de4101862f11e613141cc40a384021dbc6bd8d791aba33b43ad834b185a16cc0518d350ade35b42de90e2840335e46ae8ced0eb6018c1d7834b03f230b40a883d31a6a4fa41f7406380c608846168bbf0402090c69a8221185a33b412e8d5c8487086c031c221185a33b46ae8bbf0486018c69a825d84ce35ec32483cf04b9099e876834b1aba07e4402859f021109761198d5d0eba0efc942825d1ae5018e1218d5d19da2efc0a78221185a018c13394b327d607f46bd875d00c62cfc1188d5d1af2219c92b8f871a1e01d41bd8c6c84cf357432481f484bb357473381f91ada35ec2d381a684870884616823d83fa1dba110cced1aba06fc0a88221077a34d491f8d73177e15e404685631fb108866ae8ced02a206fc3f74209a73a1dbc93a82b683eb07f46bd403b819a00ea0f6c3bf19d907560d1957c822705140c18112839340e481d87d72069070e87290e70fae437a07cc6ff01f105fe396873105850466125822081f31ad40e440cd819a016c70180f902fe520c122827d038605fc02d81191641070e83690791f2600c4319963f1d5a410481282bd20f606f638393a28233090c20181188377025431b84af1269000e31b892d1322000a0dcc2c109b106560ca8e4a834306348d1417d99de0d6465f41798da2135c0458715288646fc0bc80391d5a099caed81a1058a36ec0be95bc83431b4426b808b0e2a510c8df803902f23ab413395db04fa402c37e81a12232478ca4192790af242ac84d8f2921b1068626b808b0e2a1e140d0957504cd068626b808b0e2a1b44a2184d7237e022c0bc80390bd2576cade417d8da2135c0458715288646fc2f4417989a64e3a0b7c03f1fe5059e14582b082bb08d411c8aea828727646bd40a383862cfc42d82471af227646bd883d045610041e28ced0146347209fc08d02671dbc2754117880634da089c0af01f607d40d0820a820f1edc17840f587c210ea075d3d9024103a636894f081cf133c6a940e581b20e4424188db065226f2064c16d02de21aa062cb6d10f22f948768859247e4d9c1d0820d2c96032463880c5084a54041d440c990b243b491f83a10e3e1bb48fd87490c9615e41c1855b27fe2a22063c6e3194103169c084bb25ba3b2a061c0c31b763a6c15c8ee8818743b42f38e8d07424dd432082b91a8d02ae1229249159d028e3718d5c8093068c10540038006012204cc59903ca174202dc003000100ee066803a80af1d54a08403b822e000e01d881f0006015c413825307e5015e95e800380060264089838706de031a001c099007620bc413881f0226135402d84d7047a3d4c50380e501ce03a400180ed067602ac2ee40038226016c3ee809900b6281c01d882701923d2c089836f1ea603ac07380e5244a06fc02b80032906028c02180c51b320ae426440a384aa050c30c95a703e238bc9fd40998076209c40f811309aa016c074839d11ee03f404c823d0192281c7a580a304f50266061805b007603a41ce948301ea026483640c380b600ec413881f01d20e7407e88f704a61cfc19f854104d23bd204cc05b0076209c40f80e9073a03f4129882f0186044c04c83af13aa3efc1d382bb1e95026601d80e900b60e7407a81071f96520c02b8d99000604cc162910322023df404c90ea826700ec41380c30226016c7a58cb720d5041e01d825104a603a402d8827103e0e7407e80f50186044ca80815f026632dc17e89d520d503d608984d500b60e740518b9281d300ec417881f01861542055c7250f2219f202bc0cd00761cf4417805b00ae03a4503933305c64b14156866d0c56192c1298113018627541ec805b0fba0dbc83540578076044c26a805b00ae02ac3ee80f506de041c29f82731399041e07a84d50226015c02d87dd0cf903d602b805b02261f740558f4b00761cf4413881f09aa0a7c07e82530c5603d4051c791014503d612b80c309aa12ec8f9827b25ca08f407a40ab8076198436a4057818600ec39e92468077016c0668f4b244a02ac1f18a070186135426b80572ad6568c3b985790075020631086652a25015e26a80c30226135c42e813f019a02ac11e805b1ea603947a59225085e030c113805706761f1402192470932020202bc0ab00ae033426a805b0b8a3d2c91283e3140e030c26b9243020e00ea09fd48700ad02ae02b8463015504f6ace813c815703340019483011a016c07c813f01563f3a09fc4bb09aa044c06180570b3e36e42e99305175102ae7ae8f8b1fbe16047e940818226135402d87dd104a0a545c94057819a000ca41848d02ce033402d8f4b244a030c08984d50102)) (q (ReplayFast.packedGroup 6 0xec0754395807610fa1bbc03b1d01079e01d81e6824300ec090437380765002124c03b0491014e01d8052803700ec00d422d807608b21b6c03b16550d5e01d85c083d300ec0f4435580761d421a4c03b225d0d1e01d9126867f00ec96d433b80764a1a197c03b16050ca601d8c52864f00ec80043018076125a17ec03b12910bde01d8af485e300ec58642eb80762ca2172c03b16690b8e01d940a81ef00ec07b42dd80761362160c03b15e50ade01d8b1e856300ec593429b80762c8a14bc03b16390a5601d8ae2852700ec585427b80762c12139c03b15f109c601d8b0684d300ec573426780762c5a12ec03b15f5090e01d8b10845700ec587422780762c4a110c03b15ed082601d8b36840700ec596420180762d0a0fac03b161107b601d8aea83b300ec58a41d580762cf20bcc03b1691058e01d8b2e82bf00ec5a0413b80762c6a067c03b15f9033601d8aee818300ec57240a980762b82045c03b1631021e01d8ae880bb00ec57840599a064a4c713404985263eb46cc813b019d011e1ee8048807303347068039164236bc02c8039019a3ab47068179008e03ac045810900d6400402e815f010e0dac6ba8a691951021e5de8a6916f1017602380a900b300e459080cd1c1a4fd201cc0cd1c1a05e40238121092200e4043805d01160a6c7569079204a41bca9c8861121a520c8368633277a52cc7e54047819a38342018b21008e07f44164047819a38342018b2100b2520c02385f720ee41b4060851b0ede41f2060c0cd1c1a100c590948300b2011c2fe906d0072021c02e906f1d5a4094045829b20f205e413e9455121a21848c69539282a12441678163018241f20b1c0cd011604247f58e0d08062c84a41906d1a363ab40668e0d0072021c02e808b053641e481e906f204a016425d827d00d6515444b890d10c254e431395cb1645011e0668e0d08062c848368ead0072021c02e808b053641e481e827d2016058c3b781fd0dae172473e8ab5097230447e58721008e0b1415c86cc82c741d483c89bb20fa145444b4059819a38340bc808b05360004084816300b20484a05840313762c8483c870720f60b1c34795f1057a027e01a906a80b3058c0668039010e01740008e0d02f2016480593a5105e20842a7809f08065694590882c813f4cd4a01809f03d1058e066808b053604240008e0d0af2100c59090790e0e41ec16482c720d61b5c9ac4161a51e13220afcceb14d2320a0aac03302aa22544898ec7084243920a1c463000103e672f890d006218cc203824d1a8a44dc33a80f88283025ca4a81bf02171a6c4868911123226342278eb50af615fa084c0a300bd040e383805e81cf101c94c9644802736bc07380c50da2107c2f383d326ce0834166864b27fe082400980a304a9039e08184bc818b039c062810387a6058c6d740c5818a172407381fd018a214426b86d108f612042e191b1000217341a584bf0d4e4ab4288856f1675039e7ff80c581461b441628ff5259643e2061c0a324bd018e25d805b8002134c02d80a318b1016e061887900c62e9c03180c310f234cc02d8b2d0216028c6308075028234da061c0a300b6030c6358b3d185635d41158bbd00ea050c444889f0ba658042c140c38146030c617805b160208e49f2814116ad030e08180a3018a2db45e08b8901862f0cb009524818721643688daf07a60e845cd80c30e3e001497588b8818b040c08480a300b6022c11780c518de33bc03a814b1eba010c0af813701ce222444f85a90aa64f1a073c001243e039a062c109045e216405186d100b6159c0a08075087e23ec6d783d307424b040624141a5e225c48c0865a8213216405186d100b62c245758b4120022c8c4238daf07a6052c1d0855d25821c7ca21800516724e8437585790d7d040e02d8063082a2cb40518c6100022e9c03a8103243e0422081c063174e3064699805b165a028c6308889113e3364b0685a880c7028c02d83eb00c6040c1a58161045a05046358b3d177a30ac03a8143230224141f683bd19d50586081834b00c6028c000805b028231ac59e8bbd00ea133c6a780db14b607f46bb4143a43e00042678d4e8207018c000805b2bae018c0518179028231ac5de80c986da4afa031c0c9065e154c4e5859f00c6028c368810303fa050c3778ce115a62a24a0f41438aa621440008c17044e1efc07091b9099e193a081c0c9065e179488740c987d6028c1b7406387d6028c1b7805b0002213c05989cb0b5a028c37e84cf00c63524898862681672d0c11b83eb01460dbc1fa8903113e02cc06484d30c05032608180c91861040e00086d109ae4d1c2e28eb927a246c2064c0a307d60dbc6388603178616f4b5180751ac2154c0a6819a816735c43019347186206942698857046e028c1f5836f07ea241c44683db0da2479c65580d90416028c1f5836f154e2a9463886d109ae1bf40458bc300ea040c05980b10192263c30583871efd05062698000821708c45d34109899e34b2051c0a30e2a1e14269931881ab42843ec90a281471c540fe878509a6162c04684cb123d018e02f84d7166d017e051805f00c62c842cd40a381aa35e40518bbe81ab35e40318d5d01aa35cc2b095bc81ab050c03184031af2357402f8c2d1ae61584a928cec80bf35e45df805f01470dac676405f9af2018c5df886703fa) (q (ReplayFast.packedGroup 6 0x3f7c01c8f79005601b4007885f016a42f48c9805a8147520c85080091fbe028c0b3828b20ce02ac7d280d1058a43a4136908e815700e47bc9483228e42847ef93bd122e220c055809520a20ae40d681cf211d02de13680de81573f7c01c8f79005602e2051d483228e00e433990a11ef240e4002937880c7049c092906723e6434a004c01300723de483d800904fa0a1413f90e5255e40e2004c06321b63f7c01c8f7920f606340159483214202ac4868917127a21eca5c807b2162002402781a1207243a42ac93b721a614a4285946515a6419a031c0391ef23f7c83d802b00c640e48d5887b122e028c56880391ef23f7c83d802b00c640e48d5887b122e028c0c680b680c7004c03190b120f6520c90c8fdf2142145c01c8f79031a00ac87287a10396297a061c013243102de0f680391ef23f7c5db863f0a26163432f4063802600e47bc907b016e4394062806304fe030a062c86d002602dc87280391ef201447ef8a6110e6218406291eb0185031601c8f7900a23f7c5308873016e4394294852b21a6004c83d80391ef23f7c27a9067061616ec061d219207102de7ef80391ef241ec01591332906451a055d0a11fbe00cc8de90e907aa43948a3841c8147242c850401d8026439402890a1005a3a8c03583d521d218e400e919f083a08c44868861231a018c0a4907b04c6061c1e78fa5020203ec02f92190e1a40e44cf824b23d625443c384aa80c7428401683d521d218e420e891710f6014400e818f23aa3f7c9c5907a80b7025c85e846121624284049914728da528423190e100b605cc299812321a635047ef405b802603ec07f81011d46126c36f805e80a7195c07d80ff020200a4027824b1d46451c85084071e4226dc9d1801d108a24348c68e8f04be05c4a278999133e23a410594b702565362009c0a300a6004c1c14053814602aa009c06301464b4c05180ab070a107c0518383018a21640098879018618b4029811500b60c9c25d80b727890316051838300a60e1ca0b867c81674fcc22c405390ae18b4074867307b24d1c06280a3074602cc1b78053178234dc61793e71abd014e1b7883d00a634bc5d38203183231843aa80752641014e1b7822d1ace1d5402940b39afa34e442480b287474d1c26980c50c120e8c09980a300a50f662699347018a028c2a996972d4616f41ec8c6116da2f946328c71081631a21ecc4d310ae5a2c2a980e901460914374805310da134c9a381150da24a6c0508acf083e586a08ac0a3048a04521cccedf2371045608a816f022a0e16051838300c7018c3c242598eb609648344115959e028c92440f78cae0452052c0a501ed04e61fe881f02710dce1228f6486bf4b5c3d6435780723d92196c2171cb24392017c14d0306052c017843286573674a40881527c10bfe40a83fe85f33dec18d8f5c85cb05447ef8fcf1e6e3f4a171cbad010e2ddc4fd89fd1746212c15e42d383fa309215ec1750be50a3642382d284ef1da45b64053848a014a083c3bb020d018610f806084db00cc1464255883e3d9210ec7490c19085e87690a0841b4e1c8fd4149a1da05220acc24b02b107761a581dc83b718bc692400f80e6003a03cc02d00f1029e31a80a6806b0ebc01a419786be0872091c51d110d03f62af957e805f00bc091408584ee12a2030c061010902de1b984bf0eae0e6204fc3e106560cb438c403b8986143c53b401fa1da027c3b790ed2a462c8483e40178da2005c171839b05ca1b5c00685530d664e0c1a4803b23a6252c11b81ec802f007c0009537057a43b416380171c421b5c232937d08f211d42f288c10592191c35993692a2a1fd498d844d12563f348459087070a420a00bc6d10dae4df423c90ed058e230416486b3002e4da42268db906ad005e15e82c70c8e04d4021922923c64a5400b8742813f100c9be401fa1da4df4201800108ca0b2432390ed058e0af436b86cb013e0dbc5c982511f010036163937d247e0af400f86d1243202dc31d8673001a43b435991910d0a28ec1a1805f19b22e4c641829b046e1c2a05bd0ed265200341638980803f4ca400690ed058e26ec05b400da6fa065c00695f105f100360cb8853001a1cec200400d90a643b401c81970806191c87686c9058e0af43c7801f060a1f0493480fd001a085c6e2401f8f1e005400f825504da294a0cbc6d723e643b42018647057a0b1c0ed86210e761cfc1ec82ff0e861a9410682170432153438e819687b347cc2018015003e04d490481979726065a0edc2c721da100c5d892471dee2e4c0ed83d8832f14040cb42f9882a340482a90ed07f61054200905521da108c720911d219a46e49e882f909ed108e87684f50a76065a20ad05521da1052200d05521da100420ac47508ca11e42668e411d2a124c0cb4401a0aa43b430095a507f716f423f808d2b9e0cc48dc819687e72ee404686c720e9076e34f87890da21a440ed919121da11d423c8585032f2f340cb43ef89862b0cb4043e782c6130c69f43e3a64a080a1ecd48321da0af4164803914dd0ef601c829e873f0e7c7ee40c5818a13821d6c3e101b210b21d4cbc318e201d410043a7879e123a1d1c579268e02321d0c6db23ad0e7e5b38000833b13c415b403b80760672059c03b016506e601d81b8873b00ec99a415d807605721cdc03b2cd50e6601d8eb881d7) (ReplayFast.packedGroup 6 0x1a7401a8fa7016e0254781834105da24d441f86ff01ce074423440b7a14600cc7d388cb02a2233a04ed4832146029c87386331fc200cc00280b7007e41a416282c7061604947d3800f20fa591448691a5013a3dec15c800f1f4e5914486840720a61dacb1f40b7814e001487394832146059c7f2907d058a0b1c1428fa7001e3decb2281b7121a0ae416791a50df502d60078149058e3f92053c0130d22380c7bd94831fc209f414c828f1fca41f40c68e031ef640ec02780a701570b1c00740a79ef6392c85140a38cae013c7f88680813b059c0db82b9059e395c8298e49014e40fa04dc0130d2101fe00982dc80df004c1ce405b80260482029c6372392108201fd00f0c3619148344035858a0aec01f809b00a61f3c02d80350592003c32583cf0ee21ce439d809d090201fc037846f08f60004a4d838b01460c3c7e78e6f1fa5028e0098cd5056e130c669409d879e00fc325805b0ee21ce4a41820481371dbc01f406f80de411203fd05b20c2142c7e4406fa092142c7e3405b80fe01bc164803f05760b14237805a80ff026c03782c9007e0aec162847b00b7016c03f409b8026520c6ae80350592003c01f82bb079e000438380d3090e0f541cf904f2176427c04e803302161082037d48300260b2400782c50576410c34e83cf1f9a00d483f863700661084069890d122224644c686c10f9e01bc84584fb0af6525c841846708a65844000406f8ba211bc2bd9497210500d601f83d5006a0b1491f82c9057602bc01c92b700de01fe697807f00a6346203fc3b507660b4c6b0406f8026357400790431ece41fc8b4908d041234bc99b89c701b2035c088890c80a7192c0294035806a00fc1e792b7040a0a0401f4035802600d42fb803f09020b241e7806f00bd01ee0098cde80df0f54000800f0e0e0a04b294035807e1204162923f057617249239599006a1ce403f403f81a6520c00982c9058a0aec03d809b1aba02bc01f87bb179e05e4051923f1b4e36942b3803b030a036463a806f1941028e03d82c9058a0aec04d803f0f762f3c62083cf1a8615a467f403f8026167c16482c5057601ec04d8d5d001e00fc1e780af08f611bc0008707014648fc2de80ab1fe6104c84640ab8002104c0098fe51aba1c248418fcd20fe4244821906b013a46f40198a97121a245c82c91a512322264ae782a7294a525c84381a9098246ec6fd81628147004c6ae800f00021c242cf85d12c2253d405190fd002635747f980630601028e009961109220cbc6ae83e71826579484189bf2085026e0098d5d001e02bc4028d150b3e11ec2e4846f00020cbcb0887070e124b844628219042249a491c83e72bca58041b6407b858a0b241e7807b100a345424092a32c36486c009847b0b86172423780012b9e15cc29e84b11d260964a03407b879e0b1415d807b29064a8cb0d821b13a901ee1d2921b09021fb2037c6c305165062031c00f09761c1c8b492a5073d016e3b788550b25014e9268770806f004c32080530d1219841ba80431fe648641ea800100860f3ca9b803713020d0c9d4829a80a70ae40218ff309c6010c1ea8ff3079e52145908a6e806f4fd42018138803b1b5c00f400f801e00e47bc400f80de016c007806f0c96018c01b801d21ca014c9b0907b0f42436c0ee876e80df018c8338037001e010c00e90e90bb61cac83d8d4121a604bca4190a1065a014c284890d26c20a2c9aa811d127a0e0c40b83250af61a8417a83110712423c0f083d307f20fdc921821280c754dc0074053803a001481c800f079e3e9487290a1228e014c9bc4037801e00dca9b9066806f00dc8749483003a43948508e59121e2194031907b050a51a4858800f079e3e940148f210c22178481c8913132a451c18686e70916142486d855921a500de00e90e529064284031907b0bc240e472c890f10ca0a14a3490b100ce003c1e78fa500523c84307890d234a010c82b865f006e0ae4847815320ce04d4157954a806f003c32583cf1f4a010c8288095054a496c1678389293e0accaa584a1006d018ea4190a1001e0f3c7d2802900860074872806321d24b4445c827d239640e2031d483003a43948508e59121e21944898995122e220c486893d228e003c1e78fa500520cd481c816720ce1cac6a090d30a1237b43b2875f0622423c15c953520a243842d5947880b74d24007401d8026016c339814920f6486481c827f003a0dd4858405ba90a003e004800f02924392007c0a32906451c01c86732142101c0048fdf1ef200ac9de890d231a003c668805b20ce059c81c80050496013c8e58e8f0a6e014ca20832501b23e940c58063057611c442f809b20a1016ea41803921423f7c7bc800f21d23a8c05b826d1f4a0b14847400fa906451c01c90a11fbe4ef448680a3080e00247bc802b001e09f40bd807500de03440b38fa50cbe419c091824f024a438442f809708c642f2007c7492906451c01c90a11fbe4ef448b887b121a4634051840700120d2c7bc802b1d46003c81c824b009e472c28f8e8f0a6e014c5308283108a0c943bf80d91f4a060c0c580630f4e0aec42f89b320a2026c105400f8012520c8a3803921423f7c9de8917110621ec0518f790056059c49090671f4a197c1278125001e01ec091800721c22eec922908e801f245c441890d10c2028ca4190a1080e))))) (q (q (q (ReplayFast.packedGroup 6 0x17c42d824702d2344490580211afa3fac1ef877f02e243b46188cf1001e052c0cb89c129fe0dfc33a86790dfe10f43a7927b1c090686970805a83230d8c6784047915a068c0eb804682e7114c03f41398bca180a08dd47700b500860fe80211af904463398257077900869ee81fd1a72044420d81fd040207f425d817306e2008412283a9013600bc7b24021897607f40b9805f1a02154c09c823306e20fd448189af11d206fc08d8d1102e238d43ef802107d22ab43839483042e41b208dc4bb03fa05cc02f8d010aa62a945538111027208cc1b883f511fe485c48189af037e51dc655811b01b24d7c6b48257282e3584876967d001e1c1c3d4411183fa04e40b982410b96017c100808304660dc41fa8905133623fc90b89071266223448188e9129a0f6c0df8aa7154a04446aa827d01b6487c16f853124b21c3c0f9807300da109c33c86750d361b14089809726ca04b49648d69096a50a40b68d1129ce0fa20b9c1fd178504b61b8855f02e604b4a16923707d1063601e814f02c1029e002802f053e054c0008035014e1c1c007938703ea31848e38ccc814f3e8c0ad81f4805f0004876800f014e00bc048d483213d00be01790ed001e18dc000803500e2054c1458091031a3d7c9d98f58831b00b4506860f0cfd02467bb8fa31d2e40da038c00f0c6e000438386a31f46056c8fa8ab0805f43b40078637080e0d2c000800504ae059c0c59231122e220c02f87070d46459c74e8289049e231c01a8fa323be3bb45588071037e08a4048802f011a0e7a0c5c031005a00d47ac40ff989a03fc3118be082f70f5423185c90fee15e4b008001001e029c86c401380260f8a02fc01300bd05be00981b882c7004c1cd40eb802603aa0b0c0131ab9055600981e682a7004c6364149802609da0a1c01303a504e600984e68113004c044401b8026006a095c013141d049600991908247004c99c412180262e3208ac01303d104460098354821b004cabc410b80260d1a081c0130ed104060098b9e81ff004c19440fd8026161a074c0132aa1037e0098bdc81a3004c16040c580262dfa05ec01317a102ee0098b9c816f004c5af40b5802632e2045c013011502ae0098cb280fb004c5fa404d80262f5a025c013175d00f60098bde8057004c65d4011847a0232006cf9f1f463d64015800d015621ec48b89c7002100ae28b8011a9063e5a006c00d1f3a3d647d180b529061ce43258f9f1eb245b46f08f970c6600ac7c988b90516059c008833d066e3e44092928b061e3e5415f9246805700ac01e890f10ca244c4ab891710f618cc3d082850d0615b4530807d1ca6212c117804b009a130c22881c50b7102d67cf8fa300563e9c18b94a31f22059c7c9948306320a1427c8f96801b520c7cb84071f463e7c0a29279007a24344898995121e21940068fa712ae245c43d8861016a3e4c75e81910f423e3c92e856b03963e6205ac4db1f3e3e8c9e58f5912b63e64055828b04e902ae0028a991f1d00367cf87290f36524477f85a51f223e4c006800f095a059c7c740a78026040a050d0e7013b1f64846408380260d2203cc707001d01667bd87d71ee9009e00783af00663f9401f86350fb20c6c0b38f8b004e3f147ee807900720be402c86670ff6000404186c1131e11844408b8481071a6c2308fd280f300cc18d83af1fca009c7ee803f02ce3f1432b824b001e3e2c0028e070fb218d493c8fcf00f2101c20e8f0327461d3c3cc879303b649cc48689170d320e449cc918d1106236c17c80590a6e48f405d4059801e00cc01f821d089a0be418d81671f163f140e681c70cce009c7ee86570ff6000402c800508e601e67908fce80b33f74019875b00b1009e14c9249004d016603c87fb1f9e11cc00040498142478c124845f09460ad200ac6731c06020c17380771fca0b1415c8015051e027405a927900661acc02483dd00b20c6404acfcf1eba3e2c04a8fc6813b171c90d4015810601dc00a8fe480b33d947e5906d1f2641042578160809349ac18c8fcf1f16232c7e3401580264a4400a82c705720b14320868b06060c1402c8389078a083c10f836f009249aa03bc0132719009e01981490c6a3fcc01380110106059c0b782e71c063f3c7ae8f8b1f8a5914027890d122e244c488886110f6220c4ca898d012a3f1c15c8fcd239e46843ec860f0c261a6c7e9809d00ee02ec114844d02861c2405394052626486a053c0131c063d7414c834b0ce603f4346946b0cc6420204ecfd31f1619cc019810101f610dc7f792b521021d7ca9c88450de50256b228911131a245c441890d234a18d45a5963f28e651e467180ff2791020e7018673006600fc8ec8083058a0ae42038639029249e45fe9645121a245c48891a51106263404a8f5d1f923f1c896824f0e562d2cb1f947328f2338c917941d01fe043204ac3131ec639b40dd903e8067520c053809d012a3f9401f909121da059c173903b006a003c8738fe1214600cc0de80010cae18cc7d39645039e3c9c8e5890d122224d437f918d017a001c00580970122381413090bf05ae4ad446a93ef02a9025605580c505ce0ae41d794832146029c87386331fc200d4829869d214600cc7d380b7012a3c0c1a089350f6e07447428d0924a9031615c9053049a520c85180a721ce18cc7f0803320d20c2c83e90ed001e) (ReplayFast.packedGroup 6 0xec675822b19122dcc11c80e5188a4fd4677834b06f64d8c63f40e599d6017c0c28cee819f034c11f83d12c92010c9a14045817e33ac2cf85ad0b42011408380e4808b330467585ad017e017c66c8045019e027e18a85be808b33ac02f8cd926fa07f415895b501a606c41d780450886114c2be8cf6807702fc675809f0b3e168401d8101020f17bc3df81fd1809040601d8ceb013e16b405f80e598163154ada403b99d6027c2d680bf00be045466c80e51982036411d86e114360fbc6ce92ab007625ac014862f242e1b1491e40e58232033a04fc05f017e045467580e519b208ec4e5930505361aec4b5921712e625dc37092e72c16212c6cd8a6926a648f44de8029119e0e341c783ad0a0a027c0c3879706f223b474740e580be04546778ceb0ac250ec4b8899b0a4225ac90b80bf26fa03940678be1247a0a84080801b06960ebc1e98a6d1815039602f811519de33ac2b0943b12e2266c290896b242e4df41e880ff01ca48f207fc23f04f60a549fa8a73046a0d2c1bd82b126c60a5a05fc0bf19dd0396150801a817f33ac117805f022a16bc35d89771212039466c930d075e02fc07f8139069625c44cd896b242e4df400d82a11e3a1b84514811105a9039605f80ff02720d2c6758561045e017c08a85af0d7625ac90b81bf1b5e041c08080e5191104063708a691b3e4eac4de40bf81fe04e41a580bf19d608bc02f81150b5e1aec4b689a5032233646d78100832302fc02f80ff0272046c14b8ceb0ac24df40d88d0702fa0ebc0b1c2a90035041e6d780e5056104060b49331199e041c65f40ff827203fc13d8ac5052903fe675805f022a16bc0b1856101fe040433c87590f45058e33a86dd2a2103fe675822f00be04542d786bb0272058c5178a2d12da26940df810701fe312c1e2933102ea3112080cceb045e017c08a85af0d7604e40b18a2f145a15840c881010f4506462d7874d0f3a368c1d0951082c733ac2b089711336017c08a8ac50cf6089436c87a30dba1b6c3aa874d0eb227bc4f691d6827302fc6758561045e017c08a85af0d7625c44cd896f135e058c09c8191052e04a40d7827a832302fc661805f19d6158411781150656058c09c8129020104e66758139037e03920b1cceb0ac233647078cea817f058c0c881bf032e0d2c05f4197832e33ac11793630271065e02f816303221dfc6758561045e04542d786bb12de26bc4b9884b26fa0f4c42a8daf069623743a4820d0ffe1ebc14585052782320a0c8c05f19d608bc08a85af0d7625bc4d78561037e1dfc192808d069e0e0c3d58fcb026719ec9f140bf80be04546758daf017e04ca0b1cceb0ac233641ac8e0e829f1f6c3d140458b8a06cc0fd8597008a12320a6c3c70445045608a829a823307f4158411582320452099c0e517290466b3480170976008c6d88ce9023233642eb808d099611046734119802e008c1f581191b7230042d5952304f104c6383870108f90466677884d07b612ec00b8b8902c6471c0118adf1a0236c447f890119d226943da81190e061c1c161879327be339a08cc55319de005ca91966081cb02343e78132802f172400b401b806a0b3200bc0e5002e006c429859280371b5c4ec811926aa0464072885313b2133409885ff0c3a2b4c3fe8ce10f82006c15c82e0826304644ec8381026219341cc413183f220045dc84cb1fb1046608c81f91059046608c885305962e4a08cc8530232083c0c085750c09046608c834515a61e34ae780e503f2520c4ec84cd111615d41f94119a51a192c946878b0ee1039607294830b921b5c162848e81cb4cf442985c90c964ee451c9516813f1b8406c83e1013e0392087c00100f2427a058cf5d050a3f72053ce010409020e7b480a72052118c08c9094808f0a2c53e8fc4802f133400b40239786008c02381911a71011e09c8d77063e008e6be80230aca3582010c0210046154c09c8d771b12167c02383a918e2017c6be806b813616da023c1391aee0dec9ee8d1119e235f4618923f078a348444282e927de22a2010c1391aee100c100805f1a72281447f83db004608c409c8d7700d63d940c78189008e0084618849d1aaa4ed465580d9086606946d88d70804304e40108d76808f080402f8d39140a241c09c8d771a423ecc02381a880d701ac1ab4023804634840588139279a35da011cd6119e2020c058802300be053c0cd889b11ce043c1bd8c71033e35f2087ccf11a220ba4a5b8d7c8163008c09c8d7700be34e4426810f1b2d020e1ab8023875202c469c81391aee216c0418d210262008c416413199e20804118805f06f634446be8feb0efe05c4ac08d6081070ea404180b11a7233c410080d900be1b841f08231029a0dec6888d7d1fd61dfc17489c108e22354098843c829b04e42018d76816333c4100823100be213450289031afa270468880830dc223fc90b89bd04ae2a9c55283ab1ad24d2c17388e31ac2548c0a7832081070ea4100823100be32ac0cb8d39109a281448180b1010633c46be89c128ee3442058c0b11af9043e6b0814d035102c602f81971a7204e46bb810f016206a60108c30816306fc100805f032e34e45028907115a240c44f884d195601cc1d48231154a33c46dc953d249e270410a816d0162344425a82df28ee35520cbccab040201b41d48075046204e46bb8aa7154a)) (q (ReplayFast.packedGroup 6 0x2a4066877d157e0d2c0fe82f70ede088405691571e9204c203dc08700de1d6c05e8abf06964fd403d40a9810e17940378573000605142b084c303fa1dbc0548330815f1ea433d8b6e815b15cc0a2889d0ede4484054c5d908e62042043c06f000602fc2b088470eb602a419f80b716b203942619681175245ec4b9834b06d2447c9f18169008a2d3a037c0bf0ac217943ad808700de02a405b968112de26bc057954f16a501be0fe806e810f01bc0fe806f000602fc2b0875b015202dcb4080e512de2ea44d780af16a6021c90a91c306960dec09987a8810f17949be87832012170c103406f800602fc2b080bb010e027c4bb8909015a48540378b63016e27944f389ff17520f14998880d169d01be3ad85e50ac2000c3b780bb010e027c4b789af015e01bc02540ad8eb61584043809f12de26bc057804b12ee242411c876f00060514423906904b2470c1858a6d07e21ea40c68bb30cf60dec5b8406f83021e440a2857900de153c8a5807f094e02b40f285c52b9e3f9a056d4830a0d021e05d84db0ede000c0a280bf0ac217943ad8221015216b4056896f12da25dc4a389af134a242429180af13fe105c0258087030208fc06781b303ee03442bc806f0822129c25b40d18bca043480f8269006a379a067c0d12b9e017412c8056815b08842d68561108e179405640bb8ac2211c2f2875b2a9e012c1a988dd136625cc04f82210b5a02b603785ec813f158411c96810c5200f2025c0bf0ac203045a980bb13e627d45d084c301ca407c5cc8b97078e037a001c5610eb6027c06780ad215223344b78977128e26bc4848525015e136c00185e5009627fcaa78b988097553c5d04003815a027c2b080db000600f40728bb28007027c05680db0ac217942b9875b0ede3f8404680cf215223344b789470a4a136c4238527082e124c0f78977121202fc4ff804b0986000a06dc221010e0bdc2aa80cc815b1d6c04f876f1fc202342f2856101fe02b42b980cd18aa0174a7e88a0815b027c07f8221019e1d6c3b78fe1011a158442380db01820bac6d0877f11ba4d8c13489ad03fe239c056833281b7179406d85ed12de251c29284db2a9d03fe3ad8561019e08e4466896f135e02bc08380bb013e251c29284db0ede3f8404685e501fe07c4aa781070472033c04f876f0bca1d6c2b981050179041e3ad8561019e08e4466896f135e02bc4238527080e130c083901f022227cc5cb83c501bf203406f4111819e130c3ad8561047223344b789470a4a136c4238527013e1dbc7f0808d017e179407f81ef0af2000e20b937d22ae07ac8a5803108c64504aa18002820f1d6c2b080cf047223344b789470a4a136c4d780af013e1dbc7f0808d0bca2e8407f81f12a9e15cc5e98105851a0d2c35440ffa2a6553c2b940cf8eb6027c3b78fe1011a15842cf85ad044200f407280cf176503961b285be813f02fc2b080e50b3e16840fe80a9016e2d6c3df85ef013e2d52072c75b0ac202fc06d88470bda25bc4a38525135e02bc2f281fd09b602345a9954f0ae62d6480d84dd0b862d6a06dc5e500dd02fe2b085e5017e01bc0a881bf011a15e480840bf817e211c0a885af0ac250bc3ad81bf011a3f843b7822f0a4e101c549896d242225bc4d780af248212ec07280db020a19ec07f947716d24cc45b54105809604a40a440ff897619ec0f6822f0bca03fc5d183cd05c503fe1e9812913d62da44068b6481cb08bc0608b97017627cc5cc83c9057a037e9988b7481b71d6c2b081510b5e2a4c4b789470a4a136c4d780af037e02347f0876f285e08bc2f2849522ba0da43bb877d01ca036c06087a301bd03962bc901a81b717542528ef116de04a45d540bf8bca01fa057c35311b900ee67380af0076005c09f40af807602bc9ee8cd8815f02bc0728ce4815f00ec00b805f109a0a6c08a823707d61b7c06d80bf0e22267c4d0888d12120414b3280af075e4d6205fcb891496293405f803b002e33c407f805f109a0a6c08a83eb02024db4b32410181b61b7c426823707b6241c47f8905111a24cc4cd8291093e1c3c03686550d6e1ad49dd86810f62260c16188610f0210c207fc29b01ca339406d805f0dbe292c52680ff109a045411b83db07d62c845c48a050c4e0ffc16f95fd0b2a240c48388ff00e601b433c86750d6a2534499931f012e04b4a36891b02d60df44bc40ff8076005c01140e580be045420d803a817f48cc13e83eb070e09f41ca8372808b1b8446c899f137a0444388403b99ce011401d805f022a33ac0728cd904761aec4bb8909017e08ac78e8a04817f02fc9be80ff0796058a07fc0bf03fa33bc0728cd919d603fc0ce82b081ff02fc07f81fd19de0114675805f022a039466c823b0d7625dc4848a0506b2046c66784f102f903fe67580e519b2011402f811506de272a072c0e5017f02fc60040e583fa0394675805f008a0454660943b12de26bc67782b1052a03fca8c8de881cb034c9fa834b19821dbc677805f19d603949248101172a061462b410199d608e402f8cef26fa546471b864314da181c3bd87790c5e19ec35a80d51f4e28b407340e599d608e406980e526fa017c0228115198250ec4b5892f27ea38f4410826f07a2006c156881f06961dbc67781690516094c128829927b24c54a31939f187a18ac33884271b2233dc9b18cc481cb) (q (ReplayFast.packedGroup 6 0xe035808f098600ec00187cd002a311c9fa837b1915000e0018ca0811f00540848c4680d701ac5f740838dfe0b0a035c015188e04240358ea9193501ae01d85b100d648d4888896d2422020c64c83c517020e5c2128cb12a02088a041d4cb00eb02fc650406b813a02d2024c5b10b46097462a8266802b09f400a8b79188e01d40ec4015809201ac04183d3078a0f44122803b188e023c1b480150b6a19ec015807d013b532c06240159eca00eca41825527160052047c0b502762fdc64c8cbd098600f2041c08300924e1c00d81bf01a609149248f59240a3da449a80d31eb2023c04b8f6d2952379c52294b301d901ae035804907a2020e12280828123040c0a5812281072fc40a3406b809248fc0558c4700d632d2024c1d9188e012403a8b788093020c6528017195601fc11b805f01222fbc7358907111a0a4464f8db11946012465040918106329400b8cab00fe311c2e58b79048a0324876800f0ede0162041c05f00fe311c65080910106441404cc4c303b1024603f8ca117de07f404891f9120e076465589730b5a48d2048c07f188e020e1b0803a8103035c49a4065a0ea001c7e540538dbe463a028d48300290126735890711fa22b41e085b30f6a069c510850d098d00267e5800920ee3e4c820966d0d2a17e201bc66108520202014c02300be00a433d80888053368c04e87a2804b19ec19d401f867631ba005c75b0de1001e1e780390016001c0128553028a520c00f90ed0022350401788df006e016c043848d092205cc22a805f060e00a401181fd100a0f4c0244029a1da003c37f87050d6a00a201bc039004a007c0178d410022520c1e7800b000e154c0a2803921da003c00b802300b2017c35a87bb0dfe12ec01d8feb0052438c84e8fa10eae396401684cd091a0ae419d890d2396354c221904d234a038ca334029a1da1eec1d78039001e016401d914706961f5c3e990a31f4e3aac86a832324de23840e482c302fe059c32980e7049e41a200fc029002e008c3b78403000e007c590966e8053016ca4183cf000e4df48cd848e801700e401b84bb004a3ddc00390df1d3a154c0a283cf29063e8c84f802900a20d2c87680111a82003c6ab81c321ce00ec86888df0842014c7f68729121a244c34c8697127a26542f588450a061c443be899928ca1394471800b088a0c72028c01d004a41e4a41909f079e3ddc0078637016e2434a9b906500a200ec8578309061a423487382b900ca4b42028c051080e00941e78fa3005200941e78fa3008600eca31830921a2423409782b91392413a01bc007003a520c1d34007804a00dc2fb8377005e020c83c801d001e00041e7953729063e8c832909f02b6001a041c0370bee02440004037806e00040418091813e017a041d37d079e00dc0008039004a00bca9b800f1f46419483c815b0122001e1e78fa300723ddc31b8ab1016e001c005890d13a6467c08e836704fa0d6c35092d121cd00de23983cf00724df400780250106427c7d18637016e00dc23190ba810711cc1e7803926fa003c8a3805b08c612440418407016e24344308099014a02f204cd37d001e00e41e78473228e118c04180b7122226344898995121a101c02d84912a6e129425395ad017615c42a18545013202bc2e887cf0baa3ad485f905d216e420c28483112c2502ee49e891900be15ec2e180230d6a112482e90b7049e1ccc09788bb09d2195c29493b72059020e02d849126fa451ca9b83cf0072003c01290951ed23e5c82d80bb29163b4c014892d12521f3c4418943292a06fc2e8857b0106350484c408380721ccc0978083039613a205ecf6d2942429205dd0951ed23e5c849869b012e1c5a05bd645136e3d62052d37d001e1a6ca9b83cf007224344888861131a3ad43e780371eb23e447cc824f0caa51b445d85290e4e1cac399924724ee3ef201bc917110600c40a04025804a54dc03b83d52a6a260401d4025803a00e406180430c8252141e78037014a017402d848d08aa115c0128570814b00e401b84cd007200dc1e7948502de110c05b85ff00ee100c00b84bb0c82010c06183d50ce602ec3dd82b9096652cc98480a4817705846a181791b0a213438940b7807200dc2fe864107aa521446f813701d21a1a012c0f30f7a04dc01240af83be078c04340ad85fe18f2054c1012a19027e00e8078810f4df402e848e80ff01fc63080cb040501fe122838706de3d9203dcc7b2d0101be0aa8b6d18c6112c0fa405d8b9e01fa026c0170edd012e01d8ac51cb500f6453803a80071d6c2f28561000601bc043804b009a136c27a807b104a017401e80bd2d0203944b78bab135e0dec057403d8eb601bc043804d09b6000c27a807b00ba08e43be88b31c6e130c0fe803c80bb0174066407b861607f43b7906880bb1df42b08a791366253c29c81fd03fe38dc110404b810e01bc2b088470bca1d6c02580cd01820baca0d8825136626b41c0894f11ce05dc9ea805d05ce053417e404b8ac21d6c03d809f009625bc1a989af11b901ee0fe8086809b021c2b0884700f602a411c809f2d0217c42ef85a1009902a6043806f015207f406d40a980de033403d80870bca15cc00181450ac2211c3ad80a9283626cc4a7855700ba07f43b785c5102102a61a593f480f7021c2f2806f0ae6000c9be85610eb625bc4b589af00f6) (ReplayFast.packedGroup 6 0x3c04c803524f200cc145827d00160f4c1bd83f907ee008c03e87570155002e01d80b100ee00cc145834b0aa60944129803504fa002c04180172b25020eb1a8033003a003c2ce82b9069600e402e80830701002e1d784bb0aa617dcac98d2703fa002a058c03b00a2520c01a803904fa02c400e807100bd02c62a984bb0076007401a80390066003c0138fe5012a026415c8fcb014a3e4c738906d251e41049fa83d308060f1407c871a815f02c47e540ad9e06184ca02407180e2043a051cf69014640a2055d1d92396512a04ac0350696520c0198fe524f20c6418682b9012902a67ae8fcf07ae3f42052d06d1f96003c83e8fe5251e0ae405290410f9e44da04cc03500723a7484682b90131011e01c8f5d1fba3e2c7e780472c89027e01a809e814b00d4a418fe5013f0ae4264916f24d502767bd90e7207621c4851403180521e6c01880498f360f845408419112e1f443ea89171222183c32986510cae10ac441898d0d7a3d7c7c788d7005a0122018cf69036a40a2014d09f1f463ddc81b904f080e00c49bc89f90d3a21a46da8b4b119608c478187b7034600a2041d279064a020c1f0809901ee0274727890d121e463443280b3204249847c780f91f89027607b8f69212640a496f90450812092c0da88bf0d3a1d3c4bc4099a13e3e8c7ee8f770376413a001c1a10005025e0758002812706ac001408f82ae000a045c0f1000502265248002810b0b6c001408385f6000a03fd309000501f6167808480f718940014075a7b2000a039ca3b000501be170800280db0ab4001406b8556000a032c2650005004e47288e312e6240c1f68c191a66004c73240578046017c68d87d725d9014e8468a7d1ecd012e04980f4804b017c1438025051101269af80d901ba02e201ec0fd038100ae35a835c80530eec06c86e107c220fc036802911b223e44e1850505b247841514029915a082c0c18a828033012c015802900960064085815318d607d40118be5146228cc732803d0092316a014c1f500a6012c00c83d1013600a4044908c8053012c1e88053013600640a98c6f2c1231ac0118089029e00a2029d3dd009707d4032804b048231bc5b6807f02a62b7c482899b120226944838933111a240c44f88ff06e208cc42683db003228c463885cb24ce316c02b815500de318c36f92591b220a44029845b012e01cc08987950efa12d40b6819880af499c9548c7118de054c6d88c6900ae3192032cbe518de2db403f80652b1e3192032c0190045012e085962d2c12457a00cc017009601fc1c3801916da00ec025807f06c60dcc0fe815300ca063c0a585bf04e5019602581fd16da00ec03f83631031012e0fe8017009600ec5b682f117d2052c1e9812b18de36bc91c820f00ca170c639808d0eb6560c7e68fe118ee0edc9e78c5f040e558a032c01707a64df43c18a2318be0044168404b82a6212c01d8b6d002e0bc49be87cf03fa0194637804b0ace01ac5f182710296130c0468c5d1e2616bc3ad852700e63f6c7f0841702f60b92035c3d3002e4df400d82a116da31bc2b39239041e5a741c1804b05e2054c998878320121be4001859f0b861d2419c807b051a573cab1829280cb0f4c0fe803b011a4f8c7e683b717c9012699883c502ea000a015d23f0286100a00cc245177a07540648c6a802b43647b9909b0516096c53e90328007012400a93cd0005005664d801517de32a40ec80490b960904032801716f200640478add12022694483888d1206238c119803b07b632ac01587570982374c90f811306450196024801700760fac09e83b124ce324a00ac01500930124652401580762de400c808f15ba241c4568015002e019409d8a41148632f41cb8cb11b6232b426080a880cb005c6558b792b1e3282024c065009100ae64f8db1194632a402b8ca08007324c0018075002a311c5c1802b17022df4201837b00d501d600b802b16f901ae01d8da116e9000e00180230056324c00a8c47002e4df465a812907a632340fe803b00360ba45f982a1296e0edca158392805700ac032806a800701d43e7807d0006020c9fa407d80fa2fba041c015188e0dec643407d992601d403e8ca5013200f203ec003015501d6649807d016a20f403a407d992620fc03e813b04624f745fb80c7007501f641f8c9300eb005462393dd080600ec1bd8da104862fb411880c680d7000c65e406580ca32a40158c9a80cb32a40ec806516f2213c2b392f106e216fc4bb81fd121201f4ab7803a80cb076400a8c4709860422024c003004500ae00180491706076400180490056130c4238239002a311c2b392f112de01941bd803b13823242032c567000601249fa8bf90076052c1b58064809300ec0fe804900ea2d3a024c015188e07f401d81291e1e076411c806b02960124645406b80fa28dc5f640498ace211c2f2937d02e256cc0b287490b3e288a001c0030276022c024822703da159c01d83bf23a62a343839226809307b4420804900d60974a65803a80d70054623815d27ea00ec0f6837b0ace090c987964280070054623806b0006020c5c093f506960dec01d8c8f02e254c465040839516000c5c08c9d016a00642df4003802a311c08480030bca130c0418b770ace3c742444083800600ec78e8757098608e442083db112216fc4e5811f015a23fc3e987950105)))) (q (q (ReplayFast.packedGroup 5 0x5ca8c87d7005201940018403069a027a014c15f00be1b8402289bd12e6485c91a88ff1aea599408b4017a166428c86e907d21ce3dec01688028023005c008800a802f0b1c01d800f0072004c005800704fa005ca4180772b2642cc85190dd20fa40ec7bd80550329005e009805f1fd6008ca4182c70076003c00580070072017c35a859d0086094c15c807f006a0ebc13e8017026e13fc60d81c3039203dc125803123c6428c8298fa7037e36d200bc00b00be1ad437083bd069616741f0814504fa3b9400b95190eae1d4c0148a9f01ee4eea00bcee52166428c829903b0646435432e80b7049a23840bf929880271dbc00580070086004c03393b722c619bc01a825326c20ae40458041264e3b7409a80ed219a23ac077845d29c5004e0058043007600e401a825305720dd403f83bd0026520c00b40318eae1d4c55093ba802f0074007859d077a002c003827d1836017c01180711dc201746c48381064a00c404e401386960dd41298035007200741d7800b000e010c0a2827d03e213fca2f805f00e212ec03083b9002617ec38e401380462d7403480130645005684d90dd1ee64364819875706a1003676e93b700d60f92005d4830076094c0058049001a005400b93ff2c024bca00ac76f00150036005800d07a61dba006c051003a002c01e83af001e00e40248099228e00d413e805f00e209441298047001a49143b780a7002e07f400a805b010e1234248830708ae11540b981d106be0384615405180760074005803d075e003c01c80490132451c56982b904fa0a7c020840f01522f04028830b0f42418a028cf6520de0bbc836404980161dbc00b8578804f0944129921504d647ca005c049001600ec00e80350072009c7f28b3105320a2c9df94831411012601d804907a6564c0194049a90600e401d800b005e0a2c14c8033003a003c31a82b9075e00d413e92792c36026402380150f36028c7908049011603da017c051081e26ec5e0400b807202c403b802f04fa00d401d80b10516002c027c01d003601dc1a580390066003c013859d1ece4234813804f290641fc504805313f21d5c804802080a7009c0078f670b3a41fc02989b6809f009c01c800f1ece013c7e687e31f2a00fc0199215210e1034093872902b2420c23086af20fe2974b50400b875e02c41458077069600ec01a827d00160f1404983cd290600740078033097649e404c80690046015c2fb87570392472c84e400ba906002a034c02300ae346c3ab915880170ae4058828b003a094412980350072002c03a808f00f6022c0378097011201cc0b7845f105213bc034400b816201dc1d7803b003a) (ReplayFast.packedGroup 4 0x2542a98e7100124a3c7e58f9324d6410483680a50bee0e2407c83d327ea1c6a006c5151d9a02b4015890c80170064001c00b053a000c01d800d00ee07044c08253001a1a2403b81250006007400d800b008600dc1358bb0801b1dbc001803b003a006c1508253006a00e4005800704fa017c011800f0142167437f945f001a0044145801508da03541e187d921663dec7d3903b00aa27e4461959f0326062407d804b12690046006800b04a6000c01d801d0046517c02f800f014201e47888feb003600e4003804304fa0ef44dd8981002e095c09a87d900520212006c05f00760074001800f0046028403c80010016094c3dd945f0b3a00d401c800704fa118c006828b002a11b406a83c30fb23e9c3f390be801b000c01d801d0036094c00583bd1302009c00380431dba01b400640038022030c15c82c70016094c9b080350072095c00983af000e09f4007805f1fd6008c01692452692350492380711dca1c9c25d8031008200f40268002808341bc202852b20e500f613e803d213e3ddc17990ae807b017c37083e10d6e1ad413e87a1153e057c01493bb137a1f4c329872e8063426c86c8f9f209642ac86b86550c2900b616380130016001c00880c30072008c02f8feb0076003c15c825326c200d412b83af04fa520c4dd80710976)) (q (ReplayFast.packedGroup 3 0x59c009800720fe0c4482d400780be002c33d80130076000400380090022000c04d800502ce4ba45508a9f0cee091400e800f0b3a062c00640138006091400f8f7a8023000400380030021000601d801d0012017c001809b1fca00fc031803502ce0004002804e8013000c009800915ae0232009c0030012001c008c09b1376000c62c801f06e50026163800f075e000c04d924901320024b0d81208013000c15c805f058e026c1d7800f0012492404c807900020d2c00580050d7219ec01c83870706040c00f83d322fa01640104009858e003c15c803500720ebc02f80030136520c93c809900f2000401d8033005e) (q (ReplayFast.packedGroup 2 0x496880350072040c02f802500f219ec464815f003e22347ac8f5d1ed2223c0a58080800f000c04d800b007600049688039015e001c9fa8090800f002c01d800300722adc7b2805f0cf6007a000c0030136002401d8001000e423487383112a6e4192003c00300764924008800900be026c00580050cf6) (ReplayFast.packedGroup 1 0x800325a2026c0038fdd0076492400e800f0032001404c8c59061e41e40b39064800f001c1a580030136002c002825700760074007862f2492)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32257 : (runProg 6 (evenMask 217) (s32257,get4 s32257 0) p32257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6293 := (m.poolC false [20, 23] [30] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h86 h88 h90 h100 h102 h106 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s32257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3226,Z7128,(R u1 Z3 1)⟩,⟨(R u15 Z730 15),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1656 u88 88),(R (R (R Z5105 u36 36) u90 90) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2501,Z6098,Z2501,Z2501⟩⟩,⟨⟨Z173,Z3378,(R (R Z7513 u24 24) u88 88),Z173⟩,⟨Z979,Z4500,Z979,Z979⟩,⟨(R u102 Z1968 102),(R Z5420 u90 90),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2671 u36 36),(R (R Z6370 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z366,Z3615,Z7641,Z366⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z4758 u36 36) u100 100),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2140,(R Z5573 u90 90),Z2140,Z2140⟩,⟨Z2862,Z6587,Z2862,Z2862⟩⟩,⟨⟨(R u79 Z557 79),Z3774,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z4964 u76 76) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2304,(R Z5819 u106 106),Z2304,Z2304⟩,⟨(R u63 Z3030 63),Z6844,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3250 127),(R (R Z7293 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z753 79),Z4168,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1737 u38 38),Z5147,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2531 113),Z6143,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3437,(R (R Z7529 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1023,(R (R (R Z4583 u36 36) u100 100) u124 124),Z1023,Z1023⟩,⟨Z2004,(R (R (R Z5466 u36 36) u100 100) u106 106),Z2004,Z2004⟩,⟨(R u49 Z2717 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3651,Z7747,(R u1 Z408 1)⟩,⟨(R Z1312 u18 18),(R Z4815 u90 90),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2156,(R (R Z5671 u36 36) u100 100),Z2156,Z2156⟩,⟨(R Z2908 u88 88),Z6628,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z618,Z3832,Z618,Z618⟩,⟨Z1491,(R Z4990 u76 76),Z1491,Z1491⟩,⟨Z2349,(R Z5846 u106 106),Z2349,Z2349⟩,⟨Z3091,(R (R Z6955 u24 24) u88 88),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u63 Z3267 63),(R (R Z7399 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u79 Z788 79),(R Z4361 u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1817,(R Z5177 u106 106),Z1817,Z1817⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6276,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨Z275,Z3501,(R (R Z7546 u24 24) u88 88),Z275⟩,⟨(R u86 Z1111 86),(R (R Z4668 u106 106) u124 124),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2040,(R Z5510 u90 90),Z2040,Z2040⟩,⟨(R (R Z2778 u22 22) u38 38),Z6487,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z452 65),Z3701,Z7811,(R u65 Z452 65)⟩,⟨Z1388,(R (R (R Z4866 u36 36) u100 100) u124 124),Z1388,Z1388⟩,⟨Z2219,(R (R Z5736 u106 106) u124 124),Z2219,Z2219⟩,⟨(R u113 Z2955 113),Z6676,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z676,Z3876,Z676,Z676⟩,⟨Z1516,(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),Z1516,Z1516⟩,⟨Z2378,Z5954,Z2378,Z2378⟩,⟨(R u127 Z3154 127),Z7032,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3318,(R (R Z7495 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z941,Z4424,Z941,Z941⟩,⟨(R u102 Z1951 102),(R (R Z5258 u36 36) u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2622 113),Z6326,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3563,(R (R Z7562 u24 24) u88 88),(R u15 Z318 15)⟩,⟨(R Z1177 u88 88),(R Z4733 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2104,(R (R Z5540 u90 90) u124 124),Z2104,Z2104⟩,⟨(R u63 Z2815 63),Z6544,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3742,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1405,(R (R Z4919 u76 76) u124 124),Z1405,Z1405⟩,⟨Z2254,(R (R (R Z5773 u36 36) u100 100) u106 106),Z2254,Z2254⟩,⟨Z2987,(R (R Z6779 u24 24) u88 88),Z2987,Z2987⟩⟩,⟨⟨Z703,Z4028,Z703,Z703⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5059 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6045 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3199,(R (R Z7094 u24 24) u88 88),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3233 63),Z7133,(R u1 Z9 1)⟩,⟨(R u15 Z737 15),(R Z4104 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5112 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2505,(R (R Z6114 u24 24) u88 88),Z2505,Z2505⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3394,(R (R Z7517 u24 24) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z4516 u36 36) u100 100),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u102 Z1972 102),(R Z5430 u90 90),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z6375 u24 24) u88 88),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨Z383,Z3619,Z7651,Z383⟩,⟨Z1289,(R (R Z4774 u36 36) u100 100),Z1289,Z1289⟩,⟨Z2144,(R Z5606 u124 124),Z2144,Z2144⟩,⟨Z2873,Z6600,Z2873,Z2873⟩⟩,⟨⟨Z574,Z3810,Z574,Z574⟩,⟨Z1447,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z1447,Z1447⟩,⟨Z2319,(R Z5826 u124 124),Z2319,Z2319⟩,⟨(R u127 Z3056 127),Z6880,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3254 127),(R (R Z7310 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z759 15),(R Z4184 u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1783,(R (R Z5152 u36 36) u100 100),Z1783,Z1783⟩,⟨(R u113 Z2537 113),Z6151,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3454,(R (R Z7533 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R u86 Z1051 86),(R (R Z4588 u36 36) u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2013,(R (R (R Z5471 u36 36) u100 100) u124 124),Z2013,Z2013⟩,⟨(R u113 Z2738 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3666,Z7755,(R u1 Z421 1)⟩,⟨Z1349,(R Z4836 u124 124),Z1349,Z1349⟩,⟨Z2189,(R Z5700 u124 124),Z2189,Z2189⟩,⟨(R u49 Z2920 49),Z6636,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z634 15),Z3849,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1496,(R (R Z5005 u76 76) u106 106),Z1496,Z1496⟩,⟨Z2355,Z5853,Z2355,Z2355⟩,⟨Z3095,Z6969,Z3095,Z3095⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z3271 63),(R (R Z7405 u24 24) u88 88),Z88⟩,⟨(R Z810 u76 76),(R Z4380 u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1892 u38 38),(R Z5222 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2575 113),(R (R Z6293 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3514,(R (R Z7550 u24 24) u88 88),(R u86 Z287 86)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z4684,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5517 u90 90),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u86 Z2788 86),Z6503,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z465,Z3716,Z7823,Z465⟩,⟨Z1393,(R Z4888 u106 106),Z1393,Z1393⟩,⟨Z2236,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2236,Z2236⟩,⟨Z2965,Z6685,Z2965,Z2965⟩⟩,⟨⟨Z682,Z3881,Z682,Z682⟩,⟨Z1530,(R (R Z5034 u76 76) u124 124),Z1530,Z1530⟩,⟨(R u102 Z2388 102),(R (R Z5973 u24 24) u88 88),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3165 127),(R (R Z7082 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨Z139,Z3324,(R (R Z7500 u24 24) u88 88),Z139⟩,⟨Z950,(R Z4444 u106 106),Z950,Z950⟩,⟨(R u102 Z1955 102),(R (R Z5272 u36 36) u100 100),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2633 113),Z6343,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3575,(R (R Z7566 u24 24) u88 88),(R u79 Z334 79)⟩,⟨Z1236,(R Z4740 u76 76),Z1236,Z1236⟩,⟨Z2109,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2109,Z2109⟩,⟨(R u127 Z2834 127),Z6552,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z3756,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1409,(R Z4925 u76 76),Z1409,Z1409⟩,⟨(R Z2263 u36 36),(R (R Z5778 u36 36) u100 100),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z2991,(R (R Z6796 u24 24) u88 88),Z2991,Z2991⟩⟩,⟨⟨Z710,(R Z4052 u76 76),Z710,Z710⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5069,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2466,Z6054,Z2466,Z2466⟩,⟨Z3209,Z7106,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3238 63),Z7153,(R u65 Z19 65)⟩,⟨(R u79 Z744 79),(R Z4120 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5128 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2515 49),Z6127,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3412,(R (R Z7521 u24 24) u88 88),(R u1 Z195 1)⟩,⟨Z1004,(R (R (R Z4563 u36 36) u100 100) u106 106),Z1004,Z1004⟩,⟨Z1977,Z5442,Z1977,Z1977⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z6381 u24 24) u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨Z397,Z3635,Z7696,Z397⟩,⟨Z1295,Z4800,Z1295,Z1295⟩,⟨Z2148,(R (R Z5616 u36 36) u100 100),Z2148,Z2148⟩,⟨(R Z2884 u24 24),Z6611,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z581,Z3817,Z581,Z581⟩,⟨Z1467,(R (R Z4976 u76 76) u90 90),Z1467,Z1467⟩,⟨Z2339,(R Z5833 u124 124),Z2339,Z2339⟩,⟨(R u127 Z3063 127),(R (R Z6946 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3258 127),(R (R Z7314 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u15 Z763 15),(R (R Z4213 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1789 u36 36),(R (R Z5156 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2543 49),Z6159,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z249,Z3460,(R (R Z7537 u24 24) u88 88),Z249⟩,⟨(R u86 Z1058 86),Z4636,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2024,(R Z5501 u124 124),Z2024,Z2024⟩,⟨Z2750,(R (R Z6400 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z434 65),Z3684,Z7765,(R u65 Z434 65)⟩,⟨Z1362,Z4855,Z1362,Z1362⟩,⟨Z2203,(R (R Z5712 u36 36) u100 100),Z2203,Z2203⟩,⟨(R u49 Z2929 49),Z6655,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z647 79),Z3861,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1501,(R (R Z5010 u76 76) u124 124),Z1501,Z1501⟩,⟨Z2364,(R Z5864 u124 124),Z2364,Z2364⟩,⟨(R u63 Z3125 63),Z6990,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 Z3292 127),(R (R Z7409 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R u86 (R u82 Z902 82) 86),(R Z4392 u90 90),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z1897,(R (R Z5228 u90 90) u106 106),Z1897,Z1897⟩,⟨(R u49 Z2595 49),Z6306,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3525,(R (R Z7554 u24 24) u88 88),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1142,(R Z4704 u124 124),Z1142,Z1142⟩,⟨(R u102 Z2060 102),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6519,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨Z478,Z3725,Z7839,Z478⟩,⟨Z1397,(R (R Z4907 u76 76) u90 90),Z1397,Z1397⟩,⟨Z2241,(R (R Z5765 u36 36) u100 100),Z2241,Z2241⟩,⟨Z2971,Z6696,Z2971,Z2971⟩⟩,⟨⟨Z689,Z3885,Z689,Z689⟩,⟨(R u86 Z1540 86),(R Z5044 u76 76),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R Z2397 u106 106),Z5992,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3182,(R (R Z7086 u24 24) u88 88),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z149,Z3328,(R (R Z7505 u24 24) u88 88),Z149⟩,⟨Z961,Z4460,Z961,Z961⟩,⟨(R u102 Z1960 102),(R (R Z5276 u36 36) u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2645,(R (R Z6353 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u79 Z343 79),Z3587,Z7586,(R u79 Z343 79)⟩,⟨Z1259,(R Z4746 u76 76),Z1259,Z1259⟩,⟨(R Z2130 u106 106),(R (R (R Z5550 u36 36) u90 90) u100 100),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z2846 127),Z6562,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z518 15),Z3761,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1413,(R Z4936 u76 76),Z1413,Z1413⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R Z5782 u36 36) u100 100),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R Z6800 u24 24) u88 88),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z716,(R (R Z4068 u76 76) u90 90),Z716,Z716⟩,⟨Z1629,(R Z5095 u106 106),Z1629,Z1629⟩,⟨Z2477,Z6067,Z2477,Z2477⟩,⟨Z3215,Z7114,Z3215,Z3215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3245 63),Z7162,(R u65 Z24 65)⟩,⟨(R u79 Z748 79),Z4144,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5138 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2526 113),Z6135,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3420,(R (R Z7525 u24 24) u88 88),(R u1 Z206 1)⟩,⟨(R u82 Z1011 82),(R (R Z4576 u36 36) u100 100),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1989,(R Z5452 u124 124),Z1989,Z1989⟩,⟨(R u49 Z2705 49),(R (R Z6387 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3642,Z7729,(R Z403 u88 88)⟩,⟨Z1304,Z4810,Z1304,Z1304⟩,⟨Z2152,(R (R (R Z5665 u36 36) u100 100) u106 106),Z2152,Z2152⟩,⟨Z2897,Z6619,Z2897,Z2897⟩⟩,⟨⟨Z588,Z3828,Z588,Z588⟩,⟨Z1471,(R Z4980 u76 76),Z1471,Z1471⟩,⟨Z2344,(R Z5839 u106 106),Z2344,Z2344⟩,⟨Z3082,(R (R Z6950 u24 24) u88 88),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R u127 Z3263 127),(R (R Z7318 u24 24) u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u15 Z767 15),Z4340,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1812 u100 100),(R Z5173 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2549 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3465,(R (R Z7541 u24 24) u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z4656 u106 106),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2029,(R Z5506 u124 124),Z2029,Z2029⟩,⟨(R Z2774 u38 38),Z6423,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z446 65),Z3690,Z7775,(R u65 Z446 65)⟩,⟨Z1371,(R (R Z4862 u36 36) u100 100),Z1371,Z1371⟩,⟨Z2212,(R (R Z5716 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u113 Z2946 113),Z6667,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z658 79),Z3868,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1507,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1507,Z1507⟩,⟨(R Z2372 u38 38),Z5882,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3140 63),Z7019,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3299 127),(R (R Z7490 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z924,(R Z4408 u90 90),Z924,Z924⟩,⟨(R u102 Z1905 102),(R (R Z5237 u36 36) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2608 49),Z6316,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3542,(R (R Z7558 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R Z1154 u24 24),Z4720,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2081 u100 100),(R (R (R Z5532 u36 36) u90 90) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2806,Z6536,Z2806,Z2806⟩⟩,⟨⟨Z483,Z3733,Z7852,Z483⟩,⟨Z1401,(R Z4915 u76 76),Z1401,Z1401⟩,⟨Z2246,(R (R (R Z5769 u36 36) u100 100) u106 106),Z2246,Z2246⟩,⟨Z2979,(R (R Z6717 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z693,Z4000,Z693,Z693⟩,⟨(R Z1549 u90 90),(R (R Z5049 u76 76) u124 124),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6023,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3195,(R (R Z7090 u24 24) u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3357,(R (R Z7509 u24 24) u88 88),(R Z164 u36 36)⟩,⟨(R Z967 u81 81),Z4484,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z1964 102),Z5307,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2658,(R (R Z6362 u24 24) u88 88),Z2658,Z2658⟩⟩,⟨⟨Z353,Z3595,Z7629,Z353⟩,⟨Z1274,Z4751,Z1274,Z1274⟩,⟨Z2135,(R (R Z5567 u90 90) u106 106),Z2135,Z2135⟩,⟨(R u127 Z2852 127),Z6571,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z550 79),Z3765,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1418,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1418,Z1418⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124),(R (R (R Z5786 u36 36) u100 100) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124)⟩,⟨(R u63 Z3019 63),(R (R Z6804 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z721,(R Z4076 u76 76),Z721,Z721⟩,⟨Z1645,Z5101,Z1645,Z1645⟩,⟨Z2494,Z6087,Z2494,Z2494⟩,⟨Z3221,Z7122,Z3221,Z3221⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3227,Z7130,(R u1 Z4 1)⟩,⟨(R u15 Z731 15),(R Z4092 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1657 u88 88),(R (R Z5108 u90 90) u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2502,Z6108,Z2502,Z2502⟩⟩,⟨⟨Z179,Z3380,(R (R Z7514 u24 24) u88 88),Z179⟩,⟨Z980,Z4504,Z980,Z980⟩,⟨(R u102 Z1969 102),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2673 u36 36),(R (R Z6371 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R Z374 u24 24),Z3616,Z7642,(R Z374 u24 24)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z4761 u106 106),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2141,(R Z5577 u90 90),Z2141,Z2141⟩,⟨Z2865,Z6588,Z2865,Z2865⟩⟩,⟨⟨Z567,Z3793,Z567,Z567⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z4965 u76 76),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2312,(R (R Z5821 u106 106) u124 124),Z2312,Z2312⟩,⟨(R u63 Z3031 63),Z6846,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3251 127),(R (R Z7307 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u79 Z754 79),Z4172,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1757 102),(R (R Z5149 u36 36) u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2532 113),Z6144,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3445,(R (R Z7530 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1038,(R (R (R Z4584 u36 36) u100 100) u124 124),Z1038,Z1038⟩,⟨Z2007,(R (R Z5468 u36 36) u100 100),Z2007,Z2007⟩,⟨(R u49 Z2719 49),(R (R Z6393 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3661,Z7749,(R u1 Z411 1)⟩,⟨(R Z1314 u18 18),(R (R (R Z4816 u36 36) u90 90) u100 100),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2157,(R Z5689 u106 106),Z2157,Z2157⟩,⟨(R Z2909 u88 88),Z6631,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 Z621 15),Z3842,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1493,(R Z4991 u76 76),Z1493,Z1493⟩,⟨Z2351,(R (R Z5848 u106 106) u124 124),Z2351,Z2351⟩,⟨Z3092,(R (R Z6956 u24 24) u88 88),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R u63 Z3268 63),(R (R Z7400 u24 24) u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u79 Z792 79),(R Z4363 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1871,Z5189,Z1871,Z1871⟩,⟨(R u113 Z2572 113),Z6280,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3505,(R (R Z7547 u24 24) u88 88),(R u86 Z276 86)⟩,⟨(R u86 Z1112 86),(R Z4672 u106 106),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2050,(R (R (R Z5511 u36 36) u90 90) u100 100),Z2050,Z2050⟩,⟨(R (R Z2779 u22 22) u38 38),Z6492,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z455,Z3703,Z7814,Z455⟩,⟨Z1389,(R (R Z4867 u36 36) u100 100),Z1389,Z1389⟩,⟨Z2223,(R Z5737 u106 106),Z2223,Z2223⟩,⟨(R u113 Z2956 113),Z6679,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z677,Z3878,Z677,Z677⟩,⟨Z1519,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1519,Z1519⟩,⟨(R u102 Z2382 102),Z5955,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3162 127),Z7036,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3319,(R (R Z7496 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z943,Z4428,Z943,Z943⟩,⟨(R u102 Z1952 102),(R (R Z5269 u36 36) u100 100),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u113 Z2623 113),Z6328,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3566,(R (R Z7563 u24 24) u88 88),(R u15 Z320 15)⟩,⟨(R Z1179 u88 88),(R (R Z4737 u76 76) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2105,(R Z5541 u90 90),Z2105,Z2105⟩,⟨(R u63 Z2824 63),Z6547,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z3745,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1406,(R Z4920 u76 76),Z1406,Z1406⟩,⟨Z2255,(R (R Z5774 u36 36) u100 100),Z2255,Z2255⟩,⟨Z2988,(R (R Z6793 u24 24) u88 88),Z2988,Z2988⟩⟩,⟨⟨Z704,Z4032,Z704,Z704⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5061,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6046 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3200,Z7095,Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3234 63),Z7136,(R u1 Z12 1)⟩,⟨(R u15 Z741 15),(R Z4108 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5114 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2510 49),(R (R Z6115 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3395,(R (R Z7518 u24 24) u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨(R u82 Z998 82),(R Z4548 u124 124),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u102 Z1973 102),(R (R Z5433 u36 36) u100 100),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2695 u124 124),(R (R Z6378 u24 24) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨Z386,Z3620,Z7677,Z386⟩,⟨Z1291,Z4778,Z1291,Z1291⟩,⟨Z2145,(R (R (R Z5610 u36 36) u100 100) u106 106),Z2145,Z2145⟩,⟨(R Z2881 u24 24),Z6603,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z576,Z3811,Z576,Z576⟩,⟨Z1452,(R (R (R Z4972 u76 76) u90 90) u106 106),Z1452,Z1452⟩,⟨Z2326,Z5828,Z2326,Z2326⟩,⟨(R u127 Z3057 127),(R (R Z6887 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3255 127),(R (R Z7311 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u15 Z760 15),Z4188,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1786 u36 36),(R (R Z5153 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6152,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3455,(R (R Z7534 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R u86 Z1052 86),(R Z4624 u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2015,(R (R Z5472 u36 36) u100 100),Z2015,Z2015⟩,⟨(R u113 Z2743 113),(R (R Z6397 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3668,Z7758,(R u1 Z423 1)⟩,⟨Z1350,(R Z4842 u106 106),Z1350,Z1350⟩,⟨Z2191,Z5704,Z2191,Z2191⟩,⟨(R u49 Z2921 49),Z6639,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z643,Z3854,Z643,Z643⟩,⟨Z1497,(R Z5006 u76 76),Z1497,Z1497⟩,⟨Z2358,(R Z5855 u124 124),Z2358,Z2358⟩,⟨Z3096,Z6971,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u63 Z3272 63),(R (R Z7406 u24 24) u88 88),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4381 u36 36) u90 90) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),(R Z5223 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z6294 u24 24) u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3517,(R (R Z7551 u24 24) u88 88),(R u102 Z288 102)⟩,⟨(R u86 Z1122 86),Z4692,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5518 u90 90),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6507,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨Z471,Z3718,Z7826,Z471⟩,⟨Z1394,Z4891,Z1394,Z1394⟩,⟨Z2237,(R (R Z5762 u36 36) u100 100),Z2237,Z2237⟩,⟨Z2966,Z6688,Z2966,Z2966⟩⟩,⟨⟨Z683,Z3882,Z683,Z683⟩,⟨(R u86 Z1534 86),(R (R Z5037 u76 76) u106 106),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u102 Z2389 102),(R (R Z5975 u24 24) u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3166 127),(R (R Z7083 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨Z141,Z3325,(R (R Z7501 u24 24) u88 88),Z141⟩,⟨Z951,Z4448,Z951,Z951⟩,⟨(R u102 Z1956 102),(R (R Z5273 u36 36) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2634 113),Z6348,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3578,Z7567,(R u79 Z335 79)⟩,⟨Z1241,(R (R (R Z4741 u36 36) u76 76) u100 100),Z1241,Z1241⟩,⟨Z2121,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2121,Z2121⟩,⟨(R u127 Z2837 127),Z6555,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z512,Z3758,Z512,Z512⟩,⟨Z1410,(R Z4926 u76 76),Z1410,Z1410⟩,⟨(R Z2266 u36 36),(R (R Z5779 u36 36) u100 100),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z6797 u24 24) u88 88),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨Z713,(R Z4053 u76 76),Z713,Z713⟩,⟨Z1606,(R Z5088 u90 90),Z1606,Z1606⟩,⟨Z2467,Z6059,Z2467,Z2467⟩,⟨Z3210,Z7107,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3239 63),Z7157,(R u65 Z20 65)⟩,⟨(R u79 Z745 79),Z4124,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5131 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2518 49),Z6128,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3413,(R (R Z7522 u24 24) u88 88),(R u1 Z199 1)⟩,⟨Z1005,(R (R (R Z4564 u36 36) u100 100) u106 106),Z1005,Z1005⟩,⟨Z1978,(R (R Z5444 u36 36) u100 100),Z1978,Z1978⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z6383 u24 24) u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R Z400 u88 88),Z3637,Z7715,(R Z400 u88 88)⟩,⟨Z1298,Z4802,Z1298,Z1298⟩,⟨Z2149,(R Z5650 u124 124),Z2149,Z2149⟩,⟨(R Z2885 u24 24),Z6612,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z583,Z3820,Z583,Z583⟩,⟨Z1468,(R (R (R Z4977 u76 76) u90 90) u124 124),Z1468,Z1468⟩,⟨Z2341,Z5834,Z2341,Z2341⟩,⟨Z3073,(R (R Z6947 u24 24) u88 88),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3259 127),(R (R Z7315 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u15 Z764 15),(R (R Z4215 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1791,Z5166,Z1791,Z1791⟩,⟨(R u49 Z2544 49),Z6163,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z258,Z3462,(R (R Z7538 u24 24) u88 88),Z258⟩,⟨(R u86 Z1059 86),Z4640,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2025,Z5503,Z2025,Z2025⟩,⟨Z2753,Z6410,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z437 65),Z3686,Z7766,(R u65 Z437 65)⟩,⟨Z1364,(R Z4857 u124 124),Z1364,Z1364⟩,⟨Z2204,(R (R Z5713 u36 36) u100 100),Z2204,Z2204⟩,⟨(R u49 Z2932 49),Z6656,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z648 79),Z3863,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1503,(R Z5011 u76 76),Z1503,Z1503⟩,⟨Z2367,Z5865,Z2367,Z2367⟩,⟨(R u63 Z3126 63),Z6995,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u127 Z3293 127),(R (R Z7410 u24 24) u88 88),(R u1 Z103 1)⟩,⟨(R u86 (R u82 Z903 82) 86),(R (R Z4396 u90 90) u106 106),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u102 Z1899 102),(R Z5231 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2596 49),Z6310,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3536,(R (R Z7555 u24 24) u88 88),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1148,Z4708,Z1148,Z1148⟩,⟨(R u102 Z2070 102),(R Z5528 u90 90),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u86 Z2797 86),Z6522,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z480,Z3726,Z7845,Z480⟩,⟨Z1398,(R Z4908 u76 76),Z1398,Z1398⟩,⟨Z2242,(R (R (R Z5766 u36 36) u100 100) u124 124),Z2242,Z2242⟩,⟨Z2972,Z6700,Z2972,Z2972⟩⟩,⟨⟨Z690,Z3886,Z690,Z690⟩,⟨(R u86 Z1541 86),(R Z5046 u76 76),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2401,Z5999,Z2401,Z2401⟩,⟨Z3185,(R (R Z7087 u24 24) u88 88),Z3185,Z3185⟩⟩⟩,⟨⟨⟨Z152,Z3351,(R (R Z7506 u24 24) u88 88),Z152⟩,⟨(R Z964 u81 81),(R Z4464 u124 124),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1961 102),(R Z5294 u106 106),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2647,(R (R Z6354 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u79 Z344 79),Z3589,Z7587,(R u79 Z344 79)⟩,⟨Z1260,(R Z4748 u76 76),Z1260,Z1260⟩,⟨(R Z2131 u106 106),(R Z5561 u90 90),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z2847 127),Z6563,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z519 15),Z3762,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1414,(R (R Z4952 u76 76) u90 90),Z1414,Z1414⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z5783 u36 36) u100 100),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z6801 u24 24) u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z718,(R Z4069 u76 76),Z718,Z718⟩,⟨(R Z1630 u24 24),Z5098,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2478,Z6071,Z2478,Z2478⟩,⟨Z3216,Z7117,Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3247 63),Z7163,(R u65 Z25 65)⟩,⟨(R u79 Z749 79),(R (R Z4152 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5141 u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2527 113),Z6136,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3432,(R (R Z7526 u24 24) u88 88),(R u1 Z211 1)⟩,⟨(R u82 Z1012 82),(R (R Z4579 u36 36) u100 100),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1990,(R (R Z5454 u36 36) u100 100),Z1990,Z1990⟩,⟨(R u49 Z2706 49),(R (R Z6388 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3644,Z7732,(R Z404 u88 88)⟩,⟨Z1307,(R Z4811 u124 124),Z1307,Z1307⟩,⟨Z2153,(R (R Z5668 u36 36) u100 100),Z2153,Z2153⟩,⟨Z2902,Z6623,Z2902,Z2902⟩⟩,⟨⟨Z589,Z3829,Z589,Z589⟩,⟨Z1478,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1478,Z1478⟩,⟨Z2345,(R (R Z5841 u106 106) u124 124),Z2345,Z2345⟩,⟨Z3085,(R (R Z6952 u24 24) u88 88),Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3264,(R (R Z7319 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R u15 Z768 15),(R Z4344 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1813 u100 100),(R Z5174 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2568 113),Z6255,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3467,(R (R Z7543 u24 24) u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z4660 u106 106),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2030,Z5507,Z2030,Z2030⟩,⟨(R Z2775 u22 22),Z6428,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z447 65),Z3691,Z7786,(R u65 Z447 65)⟩,⟨Z1375,(R (R Z4863 u36 36) u100 100),Z1375,Z1375⟩,⟨Z2214,Z5727,Z2214,Z2214⟩,⟨(R u113 Z2947 113),Z6669,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z659 79),Z3873,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1510,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1510,Z1510⟩,⟨(R Z2373 u38 38),(R (R Z5899 u24 24) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3151 127),Z7022,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 Z3300 127),(R (R Z7491 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z935,(R Z4412 u90 90),Z935,Z935⟩,⟨Z1911,(R (R Z5248 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u49 Z2609 49),Z6320,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3543,(R (R Z7559 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1168,(R Z4724 u124 124),Z1168,Z1168⟩,⟨Z2083,(R (R Z5535 u90 90) u106 106),Z2083,Z2083⟩,⟨(R u63 Z2808 63),Z6539,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z484,Z3735,Z484,Z484⟩,⟨Z1402,(R Z4916 u76 76),Z1402,Z1402⟩,⟨Z2248,(R (R (R Z5770 u36 36) u100 100) u106 106),Z2248,Z2248⟩,⟨Z2981,Z6720,Z2981,Z2981⟩⟩,⟨⟨Z694,(R (R Z4012 u36 36) u100 100),Z694,Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5052 u76 76) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6031,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3196,(R (R Z7091 u24 24) u88 88),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3359,(R (R Z7510 u24 24) u88 88),(R Z165 u36 36)⟩,⟨(R Z969 u81 81),(R Z4488 u106 106),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1965 102),(R Z5308 u124 124),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2665,(R (R Z6363 u24 24) u88 88),Z2665,Z2665⟩⟩,⟨⟨Z354,Z3596,Z7633,Z354⟩,⟨Z1277,Z4753,Z1277,Z1277⟩,⟨Z2137,(R (R Z5568 u90 90) u106 106),Z2137,Z2137⟩,⟨Z2855,Z6575,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z551 79),Z3767,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1425,(R (R Z4959 u76 76) u106 106),Z1425,Z1425⟩,⟨Z2295,(R (R Z5787 u36 36) u100 100),Z2295,Z2295⟩,⟨(R u63 Z3023 63),(R (R Z6805 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z722,(R Z4077 u76 76),Z722,Z722⟩,⟨(R Z1653 u88 88),(R Z5102 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2495,Z6090,Z2495,Z2495⟩,⟨Z3222,Z7123,Z3222,Z3222⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3228,Z7131,(R u1 Z5 1)⟩,⟨(R u15 Z734 15),(R (R Z4096 u76 76) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1659,(R Z5110 u90 90),Z1659,Z1659⟩,⟨Z2503,Z6112,Z2503,Z2503⟩⟩,⟨⟨(R Z188 u76 76),Z3392,(R (R Z7515 u24 24) u88 88),(R Z188 u76 76)⟩,⟨Z990,(R Z4508 u124 124),Z990,Z990⟩,⟨(R u102 Z1970 102),(R (R Z5424 u90 90) u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2680,(R (R Z6372 u24 24) u88 88),Z2680,Z2680⟩⟩,⟨⟨(R Z377 u24 24),Z3617,Z7646,(R Z377 u24 24)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z4770 u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2142,(R Z5583 u90 90),Z2142,Z2142⟩,⟨Z2870,Z6595,Z2870,Z2870⟩⟩,⟨⟨Z569,Z3794,Z569,Z569⟩,⟨(R (R Z1445 u76 76) u124 124),(R (R Z4966 u76 76) u90 90),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2314,(R Z5822 u106 106),Z2314,Z2314⟩,⟨(R u63 Z3036 63),Z6870,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u127 Z3252 127),(R (R Z7308 u24 24) u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z755 79),Z4176,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R Z5150 u36 36) u100 100) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2534 113),Z6147,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3451,(R (R Z7531 u24 24) u88 88),(R u65 Z233 65)⟩,⟨(R Z1046 u22 22),(R (R Z4585 u36 36) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2009,(R (R Z5469 u36 36) u100 100),Z2009,Z2009⟩,⟨(R u113 Z2731 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3663,Z7753,(R u1 Z414 1)⟩,⟨Z1341,(R (R Z4819 u90 90) u106 106),Z1341,Z1341⟩,⟨Z2159,(R Z5690 u106 106),Z2159,Z2159⟩,⟨(R Z2911 u88 88),Z6632,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u15 Z622 15),Z3847,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1494,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1494,Z1494⟩,⟨Z2352,(R Z5849 u106 106),Z2352,Z2352⟩,⟨Z3093,(R (R Z6957 u24 24) u88 88),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z3269 63),(R (R Z7401 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u79 Z793 79),(R Z4372 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1885,(R Z5208 u90 90),Z1885,Z1885⟩,⟨(R u113 Z2573 113),Z6287,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z284,Z3506,(R (R Z7548 u24 24) u88 88),Z284⟩,⟨(R u86 (R u82 Z1119 82) 86),Z4676,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5513 u90 90),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2781,Z6495,Z2781,Z2781⟩⟩,⟨⟨Z459,Z3708,Z7818,Z459⟩,⟨Z1390,(R Z4884 u106 106),Z1390,Z1390⟩,⟨Z2224,(R Z5748 u124 124),Z2224,Z2224⟩,⟨(R u113 Z2958 113),Z6683,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z678,Z3879,Z678,Z678⟩,⟨(R u86 Z1528 86),(R Z5031 u76 76),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u102 Z2383 102),Z5959,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3163 127),(R (R Z7054 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3320,(R (R Z7498 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z948,(R (R Z4432 u36 36) u100 100),Z948,Z948⟩,⟨(R u102 Z1953 102),(R (R (R Z5270 u36 36) u100 100) u106 106),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2624 113),Z6332,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3569,(R (R Z7564 u24 24) u88 88),(R u79 Z328 79)⟩,⟨(R Z1180 u88 88),(R Z4738 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2107,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2107,Z2107⟩,⟨(R u63 Z2826 63),Z6548,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z3746,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1407,(R Z4922 u76 76),Z1407,Z1407⟩,⟨Z2258,(R (R Z5775 u36 36) u100 100),Z2258,Z2258⟩,⟨Z2989,(R (R Z6794 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z707,(R Z4049 u76 76),Z707,Z707⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5063 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2454,(R (R Z6047 u24 24) u88 88),Z2454,Z2454⟩,⟨Z3201,Z7096,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u63 Z3235 63),Z7144,(R u1 Z15 1)⟩,⟨(R u79 Z742 79),(R Z4112 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5117 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2511 49),(R (R Z6116 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3397,(R (R Z7519 u24 24) u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨(R u82 Z999 82),(R (R Z4560 u36 36) u100 100),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u102 Z1975 102),Z5439,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2696 u100 100),(R (R Z6379 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z392,Z3632,Z7684,Z392⟩,⟨Z1292,Z4780,Z1292,Z1292⟩,⟨Z2146,(R (R Z5613 u36 36) u100 100),Z2146,Z2146⟩,⟨(R Z2882 u24 24),Z6607,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z579,Z3813,Z579,Z579⟩,⟨Z1455,(R (R Z4974 u76 76) u90 90),Z1455,Z1455⟩,⟨Z2328,(R Z5830 u124 124),Z2328,Z2328⟩,⟨(R u127 Z3061 127),Z6889,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3256 127),(R (R Z7312 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u15 Z761 15),(R Z4197 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1787 u36 36),(R (R Z5154 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2541,Z6155,Z2541,Z2541⟩⟩,⟨⟨Z244,Z3456,(R (R Z7535 u24 24) u88 88),Z244⟩,⟨(R u86 Z1053 86),Z4628,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2016,(R Z5486 u124 124),Z2016,Z2016⟩,⟨(R u113 Z2744 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3670,Z7759,(R u1 Z424 1)⟩,⟨Z1351,(R (R Z4849 u36 36) u100 100),Z1351,Z1351⟩,⟨Z2197,(R (R Z5709 u36 36) u100 100),Z2197,Z2197⟩,⟨(R u49 Z2926 49),Z6643,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z645 79),Z3858,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1499,(R Z5008 u76 76),Z1499,Z1499⟩,⟨Z2360,Z5856,Z2360,Z2360⟩,⟨Z3097,Z6977,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u63 Z3273 63),(R (R Z7407 u24 24) u88 88),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4383 u36 36) u90 90) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),(R Z5224 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6295 u24 24) u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3521,(R (R Z7552 u24 24) u88 88),(R u102 (R u86 Z289 86) 102)⟩,⟨(R (R u86 Z1126 86) u88 88),Z4696,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u102 Z2058 102),(R (R Z5519 u90 90) u124 124),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u102 Z2793 102),Z6512,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z472,Z3719,Z7833,Z472⟩,⟨Z1395,Z4895,Z1395,Z1395⟩,⟨Z2238,(R (R Z5763 u36 36) u100 100),Z2238,Z2238⟩,⟨Z2968,Z6691,Z2968,Z2968⟩⟩,⟨⟨Z685,Z3883,Z685,Z685⟩,⟨(R u86 Z1535 86),(R (R (R Z5040 u76 76) u106 106) u124 124),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2390,Z5986,Z2390,Z2390⟩,⟨Z3175,(R (R Z7084 u24 24) u88 88),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z146,Z3326,(R (R Z7502 u24 24) u88 88),Z146⟩,⟨Z952,Z4452,Z952,Z952⟩,⟨(R u102 Z1958 102),(R (R Z5274 u36 36) u100 100),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2635 113),(R (R Z6349 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3581,Z7577,(R u79 Z340 79)⟩,⟨Z1242,(R (R Z4744 u76 76) u106 106),Z1242,Z1242⟩,⟨Z2125,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2125,Z2125⟩,⟨(R u127 Z2840 127),Z6556,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z513 15),Z3759,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1411,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1411,Z1411⟩,⟨(R Z2268 u36 36),(R (R Z5780 u36 36) u100 100),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z6798 u24 24) u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z714,(R (R Z4065 u76 76) u90 90),Z714,Z714⟩,⟨(R Z1627 u24 24),Z5089,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2475,Z6062,Z2475,Z2475⟩,⟨Z3213,Z7108,Z3213,Z3213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3241 63),Z7158,(R u65 Z21 65)⟩,⟨(R u79 Z746 79),(R Z4136 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5134,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z6131,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3417,(R (R Z7523 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1006,(R (R Z4568 u36 36) u100 100),Z1006,Z1006⟩,⟨Z1980,(R Z5447 u106 106),Z1980,Z1980⟩,⟨Z2700,(R (R Z6384 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨Z401,Z3639,Z7726,Z401⟩,⟨Z1300,(R (R Z4803 u36 36) u100 100),Z1300,Z1300⟩,⟨Z2150,(R (R Z5653 u36 36) u100 100),Z2150,Z2150⟩,⟨Z2886,Z6615,Z2886,Z2886⟩⟩,⟨⟨Z585,Z3823,Z585,Z585⟩,⟨Z1469,(R (R Z4978 u76 76) u90 90),Z1469,Z1469⟩,⟨Z2342,(R Z5837 u124 124),Z2342,Z2342⟩,⟨Z3079,(R (R Z6948 u24 24) u88 88),Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3260 127),(R (R Z7316 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R u15 Z765 15),Z4252,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1808,Z5167,Z1808,Z1808⟩,⟨(R u49 Z2546 49),Z6164,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3463,(R (R Z7539 u24 24) u88 88),(R Z268 u22 22)⟩,⟨Z1063,Z4648,Z1063,Z1063⟩,⟨Z2027,(R Z5504 u124 124),Z2027,Z2027⟩,⟨Z2755,Z6412,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z440 65),Z3688,Z7767,(R u65 Z440 65)⟩,⟨Z1366,(R (R Z4860 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2209,(R (R Z5714 u36 36) u100 100),Z2209,Z2209⟩,⟨(R u113 Z2940 113),Z6659,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z656 79),Z3864,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1504,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1504,Z1504⟩,⟨(R Z2369 u38 38),Z5870,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3127 63),Z6996,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3294 127),Z7485,(R u1 Z104 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z4400 u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z1900 102),(R Z5232 u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2597 49),Z6311,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z300,Z3539,(R (R Z7556 u24 24) u88 88),Z300⟩,⟨(R Z1151 u24 24),Z4712,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u102 Z2071 102),(R Z5529 u90 90),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6527,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨Z481,Z3727,Z7846,Z481⟩,⟨Z1399,(R Z4910 u76 76),Z1399,Z1399⟩,⟨Z2243,(R (R Z5767 u36 36) u100 100),Z2243,Z2243⟩,⟨Z2977,Z6703,Z2977,Z2977⟩⟩,⟨⟨Z691,(R (R Z3934 u36 36) u100 100),Z691,Z691⟩,⟨Z1542,(R Z5047 u76 76),Z1542,Z1542⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6011,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3188,(R (R Z7088 u24 24) u88 88),Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z158,Z3352,(R (R Z7507 u24 24) u88 88),Z158⟩,⟨(R Z965 u81 81),Z4468,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1962 102),(R Z5297 u106 106),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2652,(R (R Z6358 u24 24) u88 88),Z2652,Z2652⟩⟩,⟨⟨(R u79 Z346 79),Z3591,Z7626,(R u79 Z346 79)⟩,⟨Z1261,(R (R Z4749 u76 76) u124 124),Z1261,Z1261⟩,⟨(R Z2133 u106 106),(R Z5562 u90 90),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z2849 127),Z6566,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z524 15),Z3763,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1415,(R Z4953 u76 76),Z1415,Z1415⟩,⟨(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),(R (R (R Z5784 u36 36) u100 100) u124 124),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R Z6802 u24 24) u88 88),(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z719,(R Z4071 u76 76),Z719,Z719⟩,⟨(R Z1631 u24 24),Z5099,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2479,Z6079,Z2479,Z2479⟩,⟨Z3219,Z7118,Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3248 127),Z7166,(R u65 Z27 65)⟩,⟨(R u79 Z750 79),Z4160,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5144,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2528 113),Z6139,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3433,(R (R Z7527 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z1016,(R (R Z4580 u36 36) u100 100),Z1016,Z1016⟩,⟨Z2001,(R Z5462 u124 124),Z2001,Z2001⟩,⟨(R u49 Z2707 49),(R (R Z6389 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z405 u88 88),Z3645,Z7740,(R Z405 u88 88)⟩,⟨(R Z1309 u18 18),(R Z4813 u90 90),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2154,(R (R Z5669 u36 36) u100 100),Z2154,Z2154⟩,⟨Z2906,Z6624,Z2906,Z2906⟩⟩,⟨⟨Z590,Z3830,Z590,Z590⟩,⟨Z1480,(R Z4988 u76 76),Z1480,Z1480⟩,⟨Z2347,(R Z5843 u106 106),Z2347,Z2347⟩,⟨Z3086,(R (R Z6953 u24 24) u88 88),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u63 Z3265 63),Z7334,(R u65 Z66 65)⟩,⟨(R u79 Z786 79),Z4352,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1814 u100 100),(R Z5175 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2569 113),Z6256,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3498,(R (R Z7544 u24 24) u88 88),(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z4664 u106 106),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2038,(R Z5508 u124 124),Z2038,Z2038⟩,⟨(R (R Z2776 u22 22) u38 38),Z6448,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z449 65),Z3697,Z7804,(R u65 Z449 65)⟩,⟨Z1376,(R (R Z4864 u36 36) u100 100),Z1376,Z1376⟩,⟨Z2217,Z5728,Z2217,Z2217⟩,⟨(R u113 Z2952 113),Z6672,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z660 79),Z3874,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1512,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1512,Z1512⟩,⟨(R u102 Z2376 102),Z5902,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3152 127),Z7026,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3316 u124 124),(R (R Z7493 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z937,(R Z4419 u90 90),Z937,Z937⟩,⟨Z1913,(R Z5251 u106 106),Z1913,Z1913⟩,⟨(R u49 Z2610 49),Z6323,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3553,(R (R Z7560 u24 24) u88 88),(R u15 Z314 15)⟩,⟨Z1174,Z4728,Z1174,Z1174⟩,⟨Z2084,(R Z5538 u90 90),Z2084,Z2084⟩,⟨(R u63 Z2811 63),Z6540,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z485,Z3739,Z485,Z485⟩,⟨Z1403,(R Z4917 u76 76),Z1403,Z1403⟩,⟨Z2249,(R (R (R Z5771 u36 36) u100 100) u106 106),Z2249,Z2249⟩,⟨Z2984,(R (R Z6734 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨Z695,Z4020,Z695,Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5054 u76 76) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6039,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3197,(R (R Z7092 u24 24) u88 88),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3372,(R (R Z7511 u24 24) u88 88),(R Z166 u36 36)⟩,⟨Z970,Z4492,Z970,Z970⟩,⟨(R u102 Z1966 102),(R Z5310 u124 124),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2668 u36 36),(R (R Z6364 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z357,Z3613,Z7639,Z357⟩,⟨Z1280,(R Z4754 u90 90),Z1280,Z1280⟩,⟨Z2138,(R (R Z5569 u90 90) u106 106),Z2138,Z2138⟩,⟨Z2859,Z6579,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z555 79),Z3769,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z4962 u76 76),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2300,(R (R (R Z5788 u36 36) u100 100) u124 124),Z2300,Z2300⟩,⟨(R u63 Z3024 63),Z6818,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z723,(R Z4079 u76 76),Z723,Z723⟩,⟨(R Z1654 u88 88),(R Z5103 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2497,Z6091,Z2497,Z2497⟩,⟨Z3224,Z7124,Z3224,Z3224⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3229,Z7132,(R u1 Z8 1)⟩,⟨(R u15 Z735 15),(R Z4100 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5111 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2504,(R (R Z6113 u24 24) u88 88),Z2504,Z2504⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3393,(R (R Z7516 u24 24) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z991 u18 18) u24 24),Z4512,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u102 Z1971 102),(R Z5427 u90 90),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2686,(R (R Z6373 u24 24) u88 88),Z2686,Z2686⟩⟩,⟨⟨(R Z378 u24 24),Z3618,Z7648,(R Z378 u24 24)⟩,⟨(R Z1287 u81 81),Z4772,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2143,(R (R Z5598 u36 36) u100 100),Z2143,Z2143⟩,⟨Z2871,Z6597,Z2871,Z2871⟩⟩,⟨⟨Z573,Z3799,Z573,Z573⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R Z4968 u76 76) u90 90),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2318,Z5824,Z2318,Z2318⟩,⟨(R u63 Z3037 63),Z6877,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3253 127),(R (R Z7309 u24 24) u88 88),Z35⟩,⟨(R u79 Z757 79),Z4180,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,(R (R Z5151 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2535 113),Z6148,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3452,(R (R Z7532 u24 24) u88 88),(R u65 Z237 65)⟩,⟨(R Z1048 u22 22),(R (R Z4587 u36 36) u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2010,(R (R Z5470 u36 36) u100 100),Z2010,Z2010⟩,⟨(R u113 Z2732 113),(R (R Z6395 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3665,Z7754,(R u1 Z415 1)⟩,⟨Z1343,(R Z4825 u90 90),Z1343,Z1343⟩,⟨Z2162,(R Z5692 u106 106),Z2162,Z2162⟩,⟨Z2912,Z6635,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z633 15),Z3848,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1495,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1495,Z1495⟩,⟨Z2354,(R (R Z5852 u106 106) u124 124),Z2354,Z2354⟩,⟨Z3094,(R (R Z6958 u24 24) u88 88),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R u63 Z3270 63),(R (R Z7404 u24 24) u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u79 Z794 79),(R Z4376 u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1886,(R (R Z5212 u36 36) u100 100),Z1886,Z1886⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6292,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3508,(R (R Z7549 u24 24) u88 88),(R u86 Z285 86)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z4680,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5514 u90 90) u106 106),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u102 Z2787 102),Z6496,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z460,Z3710,Z7822,Z460⟩,⟨Z1392,(R Z4886 u106 106),Z1392,Z1392⟩,⟨Z2230,(R Z5750 u124 124),Z2230,Z2230⟩,⟨Z2961,Z6684,Z2961,Z2961⟩⟩,⟨⟨Z679,Z3880,Z679,Z679⟩,⟨Z1529,(R Z5032 u76 76),Z1529,Z1529⟩,⟨Z2384,Z5960,Z2384,Z2384⟩,⟨(R u127 Z3164 127),(R (R Z7068 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3321,(R (R Z7499 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z949,Z4440,Z949,Z949⟩,⟨(R u102 Z1954 102),(R (R Z5271 u36 36) u100 100),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u113 Z2632 113),Z6336,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3572,(R (R Z7565 u24 24) u88 88),(R u79 Z331 79)⟩,⟨Z1235,(R Z4739 u76 76),Z1235,Z1235⟩,⟨Z2108,(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),Z2108,Z2108⟩,⟨Z2829,Z6551,Z2829,Z2829⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3749,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1408,(R (R Z4923 u76 76) u90 90),Z1408,Z1408⟩,⟨Z2261,(R (R (R Z5777 u36 36) u100 100) u124 124),Z2261,Z2261⟩,⟨Z2990,(R (R Z6795 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z708,(R Z4051 u76 76),Z708,Z708⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5066 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2465,(R (R Z6048 u24 24) u88 88),Z2465,Z2465⟩,⟨Z3208,Z7102,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3237 63),Z7151,(R u1 Z18 1)⟩,⟨(R u79 Z743 79),(R (R Z4116 u76 76) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5127,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2514 49),Z6120,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z194,Z3399,(R (R Z7520 u24 24) u88 88),Z194⟩,⟨(R u82 Z1000 82),(R (R (R Z4561 u36 36) u100 100) u106 106),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u102 Z1976 102),(R Z5441 u124 124),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z6380 u24 24) u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨Z394,Z3633,Z7692,Z394⟩,⟨Z1294,(R Z4799 u90 90),Z1294,Z1294⟩,⟨Z2147,(R (R Z5614 u36 36) u100 100),Z2147,Z2147⟩,⟨(R Z2883 u24 24),Z6608,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z580,Z3816,Z580,Z580⟩,⟨Z1456,(R (R Z4975 u76 76) u90 90),Z1456,Z1456⟩,⟨Z2338,Z5831,Z2338,Z2338⟩,⟨(R u127 Z3062 127),(R (R Z6918 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3257 127),(R (R Z7313 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u15 Z762 15),(R Z4199 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1788 u36 36),(R (R (R Z5155 u36 36) u100 100) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2542 49),Z6156,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z247,Z3458,(R (R Z7536 u24 24) u88 88),Z247⟩,⟨(R u86 Z1057 86),Z4632,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2022,(R (R Z5492 u106 106) u124 124),Z2022,Z2022⟩,⟨(R u113 Z2745 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3680,Z7762,(R u1 Z426 1)⟩,⟨Z1356,(R Z4852 u106 106),Z1356,Z1356⟩,⟨Z2198,(R (R (R Z5710 u36 36) u100 100) u106 106),Z2198,Z2198⟩,⟨(R u49 Z2927 49),Z6647,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z646 79),Z3860,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1500,(R Z5009 u76 76),Z1500,Z1500⟩,⟨Z2361,Z5859,Z2361,Z2361⟩,⟨Z3124,Z6978,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u63 Z3274 63),(R (R Z7408 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),(R (R (R Z5225 u36 36) u90 90) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2594,(R (R Z6296 u24 24) u88 88),Z2594,Z2594⟩⟩,⟨⟨(R u102 Z291 102),Z3524,(R (R Z7553 u24 24) u88 88),(R u102 Z291 102)⟩,⟨Z1129,Z4700,Z1129,Z1129⟩,⟨(R u102 Z2059 102),(R Z5520 u90 90),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u86 Z2794 86),Z6515,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z475,Z3722,Z7836,Z475⟩,⟨Z1396,(R Z4906 u76 76),Z1396,Z1396⟩,⟨Z2240,(R (R Z5764 u36 36) u100 100),Z2240,Z2240⟩,⟨Z2969,Z6695,Z2969,Z2969⟩⟩,⟨⟨Z688,Z3884,Z688,Z688⟩,⟨Z1536,(R (R Z5041 u76 76) u106 106),Z1536,Z1536⟩,⟨(R u102 Z2394 102),Z5991,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3177,(R (R Z7085 u24 24) u88 88),Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z147,Z3327,(R (R Z7503 u24 24) u88 88),Z147⟩,⟨Z960,Z4456,Z960,Z960⟩,⟨(R u102 Z1959 102),(R (R (R Z5275 u36 36) u100 100) u124 124),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2636 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3585,Z7583,(R u79 Z341 79)⟩,⟨Z1256,(R Z4745 u76 76),Z1256,Z1256⟩,⟨Z2128,(R (R (R (R Z5549 u36 36) u90 90) u100 100) u124 124),Z2128,Z2128⟩,⟨(R u127 Z2841 127),Z6559,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z517 15),Z3760,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1412,(R Z4931 u76 76),Z1412,Z1412⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z5781 u36 36) u100 100) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R Z6799 u24 24) u88 88),(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z715,(R (R Z4067 u76 76) u90 90),Z715,Z715⟩,⟨(R Z1628 u24 24),(R (R Z5092 u36 36) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2476,Z6063,Z2476,Z2476⟩,⟨Z3214,Z7112,Z3214,Z3214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3242 63),Z7159,(R u65 Z23 65)⟩,⟨(R u79 Z747 79),Z4140,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,Z5137,Z1712,Z1712⟩,⟨(R u113 Z2525 113),Z6132,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3418,(R (R Z7524 u24 24) u88 88),(R u1 Z201 1)⟩,⟨(R u82 Z1010 82),(R (R Z4572 u36 36) u100 100),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1983,Z5450,Z1983,Z1983⟩,⟨(R u49 Z2701 49),(R (R Z6386 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3641,Z7728,(R Z402 u88 88)⟩,⟨Z1301,Z4808,Z1301,Z1301⟩,⟨Z2151,(R Z5656 u106 106),Z2151,Z2151⟩,⟨Z2891,Z6616,Z2891,Z2891⟩⟩,⟨⟨Z587,Z3826,Z587,Z587⟩,⟨Z1470,(R Z4979 u76 76),Z1470,Z1470⟩,⟨Z2343,(R Z5838 u106 106),Z2343,Z2343⟩,⟨Z3080,(R (R Z6949 u24 24) u88 88),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3262 127),(R (R Z7317 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u15 Z766 15),Z4320,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1809,Z5168,Z1809,Z1809⟩,⟨(R u49 Z2547 49),Z6168,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3464,(R (R Z7540 u24 24) u88 88),(R Z269 u38 38)⟩,⟨(R Z1075 u81 81),(R Z4652 u106 106),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2028,Z5505,Z2028,Z2028⟩,⟨Z2764,Z6420,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z441 65),Z3689,Z7768,(R u65 Z441 65)⟩,⟨Z1369,(R (R (R Z4861 u36 36) u100 100) u106 106),Z1369,Z1369⟩,⟨Z2210,(R (R (R Z5715 u36 36) u100 100) u124 124),Z2210,Z2210⟩,⟨(R u113 Z2943 113),Z6660,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z657 79),Z3866,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1506,(R (R (R (R Z5014 u36 36) u76 76) u100 100) u106 106),Z1506,Z1506⟩,⟨(R Z2370 u38 38),(R Z5872 u124 124),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3128 63),Z7000,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 Z3298 127),(R (R Z7489 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z917,(R Z4404 u90 90),Z917,Z917⟩,⟨(R u102 Z1901 102),(R Z5234 u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2598 49),Z6312,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3540,(R (R Z7557 u24 24) u88 88),(R u15 Z302 15)⟩,⟨(R Z1153 u24 24),(R Z4716 u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u102 Z2072 102),(R Z5531 u90 90),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6535,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨Z482,Z3729,Z7848,Z482⟩,⟨Z1400,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1400,Z1400⟩,⟨Z2245,(R (R (R Z5768 u36 36) u100 100) u106 106),Z2245,Z2245⟩,⟨Z2978,Z6710,Z2978,Z2978⟩⟩,⟨⟨Z692,(R Z3976 u76 76),Z692,Z692⟩,⟨(R u86 Z1546 86),(R Z5048 u76 76),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6015,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3194,(R (R Z7089 u24 24) u88 88),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3355,(R (R Z7508 u24 24) u88 88),(R Z163 u36 36)⟩,⟨(R Z966 u81 81),(R (R Z4476 u36 36) u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z1963 102),Z5299,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2654,(R (R Z6360 u24 24) u88 88),Z2654,Z2654⟩⟩,⟨⟨Z349,Z3593,Z7628,Z349⟩,⟨Z1273,(R Z4750 u76 76),Z1273,Z1273⟩,⟨(R Z2134 u106 106),(R Z5565 u90 90),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z2850 127),Z6568,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3764,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1417,(R Z4955 u76 76),Z1417,Z1417⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z5785 u36 36) u100 100),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3018,(R (R Z6803 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z720,(R Z4072 u76 76),Z720,Z720⟩,⟨Z1644,(R Z5100 u124 124),Z1644,Z1644⟩,⟨Z2491,Z6083,Z2491,Z2491⟩,⟨Z3220,Z7120,Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3249 127),Z7169,(R u65 Z28 65)⟩,⟨(R u79 Z751 79),(R Z4164 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1736 u36 36),(R Z5146 u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2530 113),Z6140,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3434,(R (R Z7528 u24 24) u88 88),(R u65 Z226 65)⟩,⟨(R Z1021 u88 88),(R (R (R Z4581 u36 36) u100 100) u124 124),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2002,(R (R Z5465 u36 36) u100 100),Z2002,Z2002⟩,⟨(R u49 Z2712 49),(R (R Z6391 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z406,Z3649,Z7744,Z406⟩,⟨(R Z1310 u18 18),(R Z4814 u90 90),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2155,(R (R (R Z5670 u36 36) u100 100) u124 124),Z2155,Z2155⟩,⟨(R Z2907 u88 88),Z6625,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z591,Z3831,Z591,Z591⟩,⟨Z1482,(R (R Z4989 u76 76) u124 124),Z1482,Z1482⟩,⟨Z2348,(R (R Z5845 u106 106) u124 124),Z2348,Z2348⟩,⟨Z3087,(R (R Z6954 u24 24) u88 88),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R u63 Z3266 63),(R (R Z7398 u24 24) u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z787 79),Z4360,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1815 u100 100),(R (R Z5176 u106 106) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2570 113),Z6260,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3500,(R (R Z7545 u24 24) u88 88),(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 Z1110 86),(R (R Z4665 u106 106) u124 124),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2039,(R Z5509 u90 90),Z2039,Z2039⟩,⟨(R (R Z2777 u22 22) u38 38),Z6450,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3699,Z7807,(R u65 Z450 65)⟩,⟨Z1382,(R (R Z4865 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2218,(R Z5734 u106 106),Z2218,Z2218⟩,⟨(R u113 Z2953 113),Z6675,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z671,Z3875,Z671,Z671⟩,⟨Z1513,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1513,Z1513⟩,⟨Z2377,Z5914,Z2377,Z2377⟩,⟨(R u127 Z3153 127),Z7030,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3317,(R (R Z7494 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z940,(R Z4420 u90 90),Z940,Z940⟩,⟨Z1923,Z5254,Z1923,Z1923⟩,⟨(R u113 Z2621 113),Z6324,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3561,(R (R Z7561 u24 24) u88 88),(R u15 Z315 15)⟩,⟨(R Z1176 u88 88),(R Z4732 u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2096,(R Z5539 u90 90),Z2096,Z2096⟩,⟨(R u63 Z2814 63),Z6543,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3741,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1404,(R Z4918 u76 76),Z1404,Z1404⟩,⟨Z2252,(R (R (R (R Z5772 u36 36) u100 100) u106 106) u124 124),Z2252,Z2252⟩,⟨Z2986,(R (R Z6765 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨Z702,(R Z4024 u106 106),Z702,Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5055 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6042,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3198,(R (R Z7093 u24 24) u88 88),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3375,(R (R Z7512 u24 24) u88 88),(R Z167 u36 36)⟩,⟨Z978,Z4496,Z978,Z978⟩,⟨(R u102 Z1967 102),(R Z5418 u90 90),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2670 u36 36),(R (R Z6367 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z364,Z3614,Z7640,Z364⟩,⟨(R (R Z1282 u81 81) u90 90),Z4757,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2139,(R (R Z5571 u90 90) u106 106),Z2139,Z2139⟩,⟨Z2860,Z6584,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z556 79),Z3773,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z4963 u76 76),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2303,(R Z5818 u106 106),Z2303,Z2303⟩,⟨(R u63 Z3025 63),Z6827,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4080 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1655,(R Z5104 u90 90),Z1655,Z1655⟩,⟨Z2498,Z6095,Z2498,Z2498⟩,⟨Z3225,Z7127,Z3225,Z3225⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32257 ok32257)
