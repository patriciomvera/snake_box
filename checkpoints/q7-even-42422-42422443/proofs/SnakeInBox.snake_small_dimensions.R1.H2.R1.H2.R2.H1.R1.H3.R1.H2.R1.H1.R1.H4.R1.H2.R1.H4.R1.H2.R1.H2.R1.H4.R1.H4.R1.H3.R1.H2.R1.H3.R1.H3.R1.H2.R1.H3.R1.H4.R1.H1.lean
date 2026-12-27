import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s34409 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473755) (lf 1062942977795899430) (lf 57349)) (node (lf 352291) (lf 6862999529118679597084) (lf 352291) (lf 352291)) (node (lf 129757137707210) (lf 1117015867520909402) (lf 129757137707210) (lf 129757137707210)) (node (lf 2105585) (lf 81367618715656) (lf 2105585) (lf 2105585))) (node (node (lf 13624500363) (lf 1080953530431176720) (lf 1062947375842721842) (lf 13624500363)) (node (lf 92484965266054652776169490) (lf 105558753935404) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 103367511432038939215151126) (lf 972882532268441612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956283609) (lf 1099008059235991560) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14161207443) (lf 123157785894970) (lf 9002984000946279481426) (lf 14161207443)) (node (lf 66524816023605) (lf 112162266316852) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832853149) (lf 129749620613156) (lf 14832853149) (lf 14832853149)) (node (lf 8658034801) (lf 9002983962463372509196) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663780156267462668) (lf 136354475827320) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1153027620231151776) (lf 1008919579114192960) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16712081637) (lf 909832140706365500) (lf 16712081637) (lf 16712081637)) (node (lf 3408175) (lf 93461307244580) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597575) (lf 3285391) (lf 120952453726246) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 918839887569354780) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978770998050958) (lf 12818104328) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528306159701) (lf 129749620129800) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 112710479093893) (lf 98966985670700) (lf 972888576092618808) (lf 112710479093893)) (node (lf 8929061901273685835922) (lf 136353133035564) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106603593) (lf 860290892853379092) (lf 48934106603593) (lf 48934106603593)) (node (lf 16846332125) (lf 76971182948364) (lf 16846332125) (lf 16846332125))) (node (node (lf 12147990677) (lf 1080969474624847936) (lf 12147990677) (lf 12147990677)) (node (lf 102816351084699) (lf 9150422830154240180278) (lf 102816351084699) (lf 102816351084699)) (node (lf 1013431976714764448) (lf 122610311200806) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3285391) (lf 801722100888158228) (lf 3285391) (lf 3285391))) (node (node (lf 8117288054694580748428) (lf 918833289694183440) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127007486189767) (lf 1117004871196672072) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906726091) (lf 1062958370959122502) (lf 15906726091) (lf 15906726091)) (node (lf 3326265) (lf 990885382684229668) (lf 3326265) (lf 3326265)))) (node (node (node (lf 172037) (lf 3449251) (lf 1062942977796014122) (lf 172037)) (node (lf 59926403964941) (lf 123155771981852) (lf 59926403964941) (lf 59926403964941)) (node (lf 12470512453668972421138) (lf 122609640030216) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16443547829) (lf 111055640920072) (lf 16443547829) (lf 16443547829))) (node (node (lf 9731956871) (lf 136352529055788) (lf 891816085681651772) (lf 9731956871)) (node (lf 64325255864357) (lf 900815588623450158) (lf 64325255864357) (lf 64325255864357)) (node (lf 1117015867454570696) (lf 990873288258060308) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1153058959936815292) (lf 7305676342096147333132) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 14563860629) (lf 113263389204558) (lf 14563860629) (lf 14563860629)) (node (lf 35738221977629) (lf 1080987068085960758) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990887) (lf 122606955659306) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 801722102901522452) (lf 3490065) (lf 3490065))) (node (node (lf 1319067) (lf 918844284810625040) (lf 1319067) (lf 1319067)) (node (lf 48933703852103) (lf 1080977173957705806) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726093) (lf 129755190755408) (lf 15906726093) (lf 15906726093)) (node (lf 3195205) (lf 120952453529636) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205138888510980100) (lf 819744752043212816) (lf 8707854088174666743850) (lf 9740205138888510980100)) (node (lf 131403384971407) (lf 123157382332460) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704933397) (lf 765688908842614796) (lf 5704933397) (lf 5704933397)) (node (lf 9150697582724241866934) (lf 972886377069330440) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035389081661512712200) (lf 864791194952532022) (lf 1062958370958999622) (lf 10035389081661512712200)) (node (lf 134153036538004) (lf 7379517383576880857140) (lf 134153036538004) (lf 134153036538004)) (node (lf 8191345281055680184474) (lf 122608163455012) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 846753701128798220) (lf 2105591) (lf 2105591))) (node (node (lf 14698127515) (lf 117660831105108) (lf 14698127515) (lf 14698127515)) (node (lf 532543) (lf 1008926175781404730) (lf 532543) (lf 532543)) (node (lf 1941733) (lf 1062954527366152242) (lf 1941733) (lf 1941733)) (node (lf 3178789) (lf 9002902902068126203924) (lf 3178789) (lf 3178789))) (node (node (lf 2214830097) (lf 1008926172962832400) (lf 2214830097) (lf 2214830097)) (node (lf 129206509478091) (lf 8855401038958056620110) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911055) (lf 1062968266563772504) (lf 16040911055) (lf 16040911055)) (node (lf 3211601) (lf 120952453726244) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 90119) (lf 3244381) (lf 108856349229094) (lf 90119)) (node (lf 10773132750418740527108) (lf 1008905283046899740) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1062970472097464460) (lf 105015306608690) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7718199347) (lf 945837291111350280) (lf 7718199347) (lf 7718199347))) (node (node (lf 24740957888523) (lf 819744752848519196) (lf 891816085010481208) (lf 24740957888523)) (node (lf 102816619602099) (lf 112163608395820) (lf 102816619602099) (lf 102816619602099)) (node (lf 119311441748119) (lf 1062926485121916940) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 666609714423037964) (lf 2056315) (lf 2056315))) (node (node (lf 7748434236364146507923) (lf 900825489529700416) (lf 9003002018643323879512) (lf 7748434236364146507923)) (node (lf 1531963) (lf 1008919578308886580) (lf 1531963) (lf 1531963)) (node (lf 14832738461) (lf 134155384815652) (lf 14832738461) (lf 14832738461)) (node (lf 2105585) (lf 765693303332306964) (lf 2105585) (lf 2105585))) (node (node (lf 121506572230805) (lf 1008892088101863440) (lf 121506572230805) (lf 121506572230805)) (node (lf 5704851461) (lf 1116998268757901376) (lf 5704851461) (lf 5704851461)) (node (lf 1876169) (lf 945860937725395004) (lf 1876169) (lf 1876169)) (node (lf 3162419) (lf 108856349081636) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1335443) (lf 3457393) (lf 1062968266563715110) (lf 1335443)) (node (lf 129205167055019) (lf 9150449837458353291292) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535523123217) (lf 6375800840) (lf 44535523123217) (lf 44535523123217)) (node (lf 13724918087124272316500) (lf 118753161691144) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 918820095555379338) (lf 109962102112300) (lf 129749620490296) (lf 918820095555379338)) (node (lf 31339638579221) (lf 131948912214060) (lf 31339638579221) (lf 31339638579221)) (node (lf 1549287205854937160) (lf 1004411578487455764) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16846135485) (lf 1062926485121433612) (lf 16846135485) (lf 16846135485))) (node (node (lf 1237015) (lf 112163609141320) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 1008911881861595190) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876645) (lf 134148203995174) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 945837291111497748) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615890572) (lf 8855247882485865283600) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127008023109831) (lf 9150512912042392404040) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 1004418179181199434) (lf 16846250187) (lf 16846250187)) (node (lf 3473723) (lf 846774590507466788) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1105927) (lf 3187075) (lf 7969840210036866383914) (lf 1105927)) (node (lf 59927477723149) (lf 1008926173768138780) (lf 59927477723149) (lf 59927477723149)) (node (lf 1089990970954113218) (lf 122610311200776) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147447) (lf 120952453529608) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 123156980588590) (lf 1098981670956695612) (lf 13892706443)) (node (lf 64325524299797) (lf 1008919577906233390) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398212635) (lf 1099000914557960212) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153055660864929980) (lf 8117333081340843999244) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 118757994446996) (lf 117661435977814) (lf 118757994446996) (lf 118757994446996)) (node (lf 106115557187765) (lf 864793388674187322) (lf 106115557187765) (lf 106115557187765)) (node (lf 1925315) (lf 1062954526829281322) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 846758097833099284) (lf 3277077) (lf 3277077))) (node (node (lf 1826977) (lf 927853683088670736) (lf 1826977) (lf 1826977)) (node (lf 5436416009) (lf 131955086458964) (lf 5436416009) (lf 5436416009)) (node (lf 1080994218402152652) (lf 134155384815696) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3342661) (lf 909830483788398628) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1138699) (lf 900809545336029200) (lf 97861904039986) (lf 1138699)) (node (lf 1974447) (lf 900819985864507436) (lf 1974447) (lf 1974447)) (node (lf 51133264076821) (lf 122604942196748) (lf 51133264076821) (lf 51133264076821)) (node (lf 70926621122617) (lf 115454224498696) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1204243) (lf 123158390030390) (lf 972892974139195472) (lf 1204243)) (node (lf 31339772698647) (lf 7084387492795500675124) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 122609103093796) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 9002857861673805905932) (lf 2056439) (lf 2056439))) (node (node (lf 14698111115) (lf 131952334995540) (lf 14698111115) (lf 14698111115)) (node (lf 1581247) (lf 7600959383852160712768) (lf 1581247) (lf 1581247)) (node (lf 7449927719) (lf 108858027065400) (lf 7449927719) (lf 7449927719)) (node (lf 3309861) (lf 990873288056635412) (lf 3309861) (lf 3309861))) (node (node (lf 10805813393) (lf 810733698323677212) (lf 10805813393) (lf 10805813393)) (node (lf 129207314800843) (lf 1117015866715603022) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 1099008066416705644) (lf 1974385) (lf 1974385)) (node (lf 3227987) (lf 990907372917112868) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 129749620293670) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 1008906382558543900) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 100949364644900102929465358) (lf 120959097626716) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 93461307228168) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887652990688889487364) (lf 112163273539612) (lf 1062952873400696888) (lf 9887652990688889487364)) (node (lf 133603213615283) (lf 123158724673580) (lf 133603213615283) (lf 133603213615283)) (node (lf 118211661586583) (lf 122605478903828) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056411) (lf 8707529812508821061644) (lf 2056411) (lf 2056411))) (node (node (lf 46732801187861) (lf 112163273834560) (lf 46732801187861) (lf 46732801187861)) (node (lf 94902964506261946789871642) (lf 1080962874132299828) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778327) (lf 12818251814) (lf 778327) (lf 778327)) (node (lf 17249018081) (lf 891794094777729044) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506840682645) (lf 927820693310373904) (lf 121506840682645) (lf 121506840682645)) (node (lf 1459221260487163908) (lf 1080987068757049408) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1117024664420122824) (lf 1062954528037240892) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3359031) (lf 134148203528228) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 3178869) (lf 801734197529428010) (lf 872488965)) (node (lf 1053937981793255562) (lf 927853683893977116) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1513254010252492816) (lf 122608834625544) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 13724904574675183108148) (lf 972870983906312200) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1140973579) (lf 113260637044780) (lf 1062964968028782648) (lf 1140973579)) (node (lf 64325524299827) (lf 136354475212844) (lf 64325524299827) (lf 64325524299827)) (node (lf 15101272279) (lf 105013293219860) (lf 15101272279) (lf 15101272279)) (node (lf 17248919773) (lf 846753699786440716) (lf 17248919773) (lf 17248919773))) (node (node (lf 1237127) (lf 963880284506996808) (lf 1237127) (lf 1237127)) (node (lf 1548349) (lf 9150485880549023481910) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 105014769418282) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 6936741465019331723284) (lf 3293449) (lf 3293449))) (node (node (lf 778273) (lf 9150404794865009737744) (lf 778273) (lf 778273)) (node (lf 7896134315035445444742) (lf 1008923977697640520) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 1099000918181838922) (lf 1941613) (lf 1941613)) (node (lf 3375425) (lf 972875381952888868) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 8707755008982864412714) (lf 4765048839)) (node (lf 11068532865973856010252) (lf 95663149137964) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8929206034056095482002) (lf 134155384815624) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 103359462211592) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842263877932630150) (lf 864790095440904244) (lf 8707836083671761879100) (lf 7600842263877932630150)) (node (lf 134702859460787) (lf 1080959575597416494) (lf 134702859460787) (lf 134702859460787)) (node (lf 138003542139091) (lf 93464864047140) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056863) (lf 801717704855011340) (lf 1056863) (lf 1056863))) (node (node (lf 1269787) (lf 131955086876784) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 900822185693216826) (lf 12685107381) (lf 12685107381)) (node (lf 8929278100447367282850) (lf 105015306289202) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 972858889278521364) (lf 3391773) (lf 3391773))) (node (node (lf 1826971) (lf 1117004867438575632) (lf 1826971) (lf 1826971)) (node (lf 14497161414) (lf 123159933714522) (lf 14497161414) (lf 14497161414)) (node (lf 7584211023) (lf 990907373118521426) (lf 7584211023) (lf 7584211023)) (node (lf 3342663) (lf 1098981670956531748) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9597722763) (lf 927831143100301328) (lf 1098976173398360114) (lf 9597722763)) (node (lf 1974465) (lf 864793387331960876) (lf 1974465) (lf 1974465)) (node (lf 7852499029) (lf 909804096918732812) (lf 7852499029) (lf 7852499029)) (node (lf 113643749955258445950812216) (lf 134148203872264) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5570207763) (lf 900822190994817082) (lf 990910671452045392) (lf 5570207763)) (node (lf 135801968418967) (lf 918839889179967540) (lf 135801968418967) (lf 135801968418967)) (node (lf 191321265094684) (lf 115461539381284) (lf 191321265094684) (lf 191321265094684)) (node (lf 2023663) (lf 972854491232206860) (lf 2023663) (lf 2023663))) (node (node (lf 33537050976269) (lf 1117010368419266646) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581121) (lf 8855337980866691924032) (lf 1581121) (lf 1581121)) (node (lf 1892551) (lf 115461539381304) (lf 1892551) (lf 1892551)) (node (lf 3309863) (lf 8117513229723985657876) (lf 3309863) (lf 3309863))) (node (node (lf 1581217) (lf 900805692213264412) (lf 1581217) (lf 1581217)) (node (lf 8043708269824413548682) (lf 1080983764853276756) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577380161132323242064) (lf 76969572139016) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3424599) (lf 1062968266563715108) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1098981670956531750) (lf 1597573)) (node (lf 10847144912192639614982) (lf 918836589034422300) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405532717199) (lf 81370235961352) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315699) (lf 108856349065224) (lf 16846315699) (lf 16846315699))) (node (node (lf 112710479093899) (lf 123156242333724) (lf 990900775847247928) (lf 112710479093899)) (node (lf 6863008549520194945170) (lf 117661435084844) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571222) (lf 860285395295158292) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250203) (lf 801717702841630732) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537312403) (lf 963877535526600768) (lf 10537312403) (lf 10537312403)) (node (lf 103916399648923) (lf 1117015864970772532) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827031) (lf 115461539381286) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 990873288056274964) (lf 3162371) (lf 3162371))) (node (node (lf 121506572181645) (lf 1008901983706660880) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736550504854519879) (lf 963882483865796680) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 7315742763) (lf 1004418178912763974) (lf 7315742763) (lf 7315742763)) (node (lf 3178809) (lf 891806189405683748) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1409392645) (lf 3342709) (lf 891806189405798442) (lf 1409392645)) (node (lf 24741897609229) (lf 123158993797148) (lf 24741897609229) (lf 24741897609229)) (node (lf 47834460741651) (lf 6375997448) (lf 47834460741651) (lf 47834460741651)) (node (lf 16443662517) (lf 972875381952888840) (lf 16443662517) (lf 16443662517))) (node (node (lf 3154239499) (lf 15033720876) (lf 1098997064119550008) (lf 3154239499)) (node (lf 33538930286629) (lf 1008906383766503470) (lf 33538930286629) (lf 33538930286629)) (node (lf 136904298930377) (lf 945837291984273428) (lf 136904298930377) (lf 136904298930377)) (node (lf 16443613373) (lf 1098955282677284876) (lf 16443613373) (lf 16443613373))) (node (node (lf 14429642899) (lf 123158725681224) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504365) (lf 123157516812342) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990885) (lf 846770194809847850) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 9002776801278559600660) (lf 3375377) (lf 3375377))) (node (node (lf 188431) (lf 918839886764048400) (lf 188431) (lf 188431)) (node (lf 1646665) (lf 9150666034429723279432) (lf 1646665) (lf 1646665)) (node (lf 1639371844329750572) (lf 118753631862864) (lf 1639371844329750572) (lf 1639371844329750572)) (node (lf 3506497) (lf 103358120001572) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40133315338247) (lf 3539327) (lf 1062942977796210730) (lf 40133315338247)) (node (lf 11142328850567594819598) (lf 864790088797028396) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6241820755) (lf 76972189581324) (lf 6241820755) (lf 6241820755)) (node (lf 16577880247) (lf 1062952873400696840) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035172900632860393480) (lf 123157383241780) (lf 909835981749305414) (lf 10035172900632860393480)) (node (lf 134153036538034) (lf 1080987067549089838) (lf 134153036538034) (lf 134153036538034)) (node (lf 138003407855819) (lf 12818251812) (lf 138003407855819) (lf 138003407855819)) (node (lf 974943) (lf 76971183112204) (lf 974943) (lf 974943))) (node (node (lf 6107389979) (lf 123159127375907) (lf 6107389979) (lf 6107389979)) (node (lf 12953559197) (lf 981886979388637242) (lf 12953559197) (lf 12953559197)) (node (lf 7315693605) (lf 1004413779524010034) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 846758099175309332) (lf 3522845) (lf 3522845))) (node (node (lf 1564815) (lf 981863889644453904) (lf 1564815) (lf 1564815)) (node (lf 1486246156383641610) (lf 1117024662674407536) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16175194343) (lf 1098993770618060882) (lf 16175194343) (lf 16175194343)) (node (lf 3342667) (lf 1098987168514752548) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11476787339) (lf 981874338628845584) (lf 7969885250431186681906) (lf 11476787339)) (node (lf 1466419) (lf 123157785034796) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 122604942393356) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130805) (lf 1062968266563715080) (lf 16712130805) (lf 16712130805))) (node (node (lf 10403094675) (lf 927843788759089210) (lf 1098999263142838352) (lf 10403094675)) (node (lf 135252682399894) (lf 7600959377255090946100) (lf 135252682399894) (lf 135252682399894)) (node (lf 15101305051) (lf 120959097602084) (lf 15101305051) (lf 15101305051)) (node (lf 1958079) (lf 7969939272735994298380) (lf 1958079) (lf 1958079))) (node (node (lf 85835946946058649289785356) (lf 131956428636195) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705601568) (lf 981896881838440512) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1974503) (lf 129757338239032) (lf 1974503) (lf 1974503)) (node (lf 3375405) (lf 9002983966861419020308) (lf 3375405) (lf 3375405))) (node (node (lf 15101075617) (lf 918829991964557340) (lf 15101075617) (lf 15101075617)) (node (lf 130306960629963) (lf 1008926177660452950) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175194349) (lf 1062926485121237000) (lf 16175194349) (lf 16175194349)) (node (lf 3277145) (lf 1099008059235991588) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 90117) (lf 3490139) (lf 97860293378086) (lf 90117)) (node (lf 417827) (lf 7084360458003596869660) (lf 417827) (lf 417827)) (node (lf 120960038027404) (lf 9150666044325327929434) (lf 120960038027404) (lf 120960038027404)) (node (lf 1990771) (lf 846758097832804360) (lf 1990771) (lf 1990771))) (node (node (lf 7453250302387237781643) (lf 1116982327450206224) (lf 1098976173398556722) (lf 7453250302387237781643)) (node (lf 92487031319406406334308386) (lf 123158187737132) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 103367511432038939215052822) (lf 990896930777956364) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712114393) (lf 666609713080860684) (lf 16712114393) (lf 16712114393))) (node (node (lf 12013756563) (lf 123158390063162) (lf 9003002015344788996178) (lf 12013756563)) (node (lf 1405158271937331252) (lf 123158993993780) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 15101305037) (lf 129757338239012) (lf 15101305037) (lf 15101305037)) (node (lf 8658034753) (lf 8707854071681992327180) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736230924) (lf 1117024659922944112) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630403) (lf 981890277923520576) (lf 1630403) (lf 1630403)) (node (lf 1974501) (lf 1004413780195098684) (lf 1974501) (lf 1974501)) (node (lf 3440943) (lf 97859890626596) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1204363) (lf 3375473) (lf 129749620490278) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 864776895999770652) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1071978770998018190) (lf 105014769303560) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528306045013) (lf 134148203511816) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 702640716170477700) (lf 100066497314860) (lf 990902974870536248) (lf 702640716170477700)) (node (lf 1482805) (lf 123159127375916) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 846758100181942292) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846332093) (lf 945832893064970252) (lf 16846332093) (lf 16846332093))) (node (node (lf 12147925125) (lf 1080971125838446656) (lf 12147925125) (lf 12147925125)) (node (lf 138001260109995) (lf 7379562420672666271798) (lf 138001260109995) (lf 138001260109995)) (node (lf 9445746397716005191840) (lf 129755190755366) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293443) (lf 81367618863124) (lf 3293443) (lf 3293443))) (node (node (lf 8117414157133615939732) (lf 7600869285471334072336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 113812943986823) (lf 927851480038883400) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906726059) (lf 1099000917913403462) (lf 15906726059) (lf 15906726059)) (node (lf 3359035) (lf 1062942977795899428) (lf 3359035) (lf 3359035)))) (node (node (node (lf 303109) (lf 3473785) (lf 1098971775351849002) (lf 303109)) (node (lf 33538124849165) (lf 1080949679992766492) (lf 33538124849165) (lf 33538124849165)) (node (lf 133605361377491) (lf 118753631862792) (lf 133605361377491) (lf 133605361377491)) (node (lf 1117027414004498612) (lf 5369167880) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 11745239183) (lf 112161864310830) (lf 945859281344397372) (lf 11745239183)) (node (lf 64325255864341) (lf 112161863663662) (lf 64325255864341) (lf 64325255864341)) (node (lf 1794139) (lf 1062954525352886292) (lf 1794139) (lf 1794139)) (node (lf 1153058959936684220) (lf 765688907835981836) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 14563942549) (lf 113263389466702) (lf 14563942549) (lf 14563942549)) (node (lf 35738221912093) (lf 1117015865104990262) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892547) (lf 945860936517435434) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 7748434233061047418900) (lf 3522833) (lf 3522833))) (node (node (lf 1319063) (lf 900799095949033488) (lf 1319063) (lf 1319063)) (node (lf 44535120453641) (lf 117661435084884) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177957) (lf 129749620613200) (lf 16175177957) (lf 16175177957)) (node (lf 3227973) (lf 129749620293668) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1188989884648439812) (lf 837759150552727568) (lf 9003074050948594499626) (lf 1188989884648439812)) (node (lf 1071961176664260750) (lf 1080962874132037676) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158293) (lf 1004396184787566604) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 1062958370958917640) (lf 2039929) (lf 2039929))) (node (node (lf 9731956877) (lf 900827140072210486) (lf 1098987168514834502) (lf 9731956877)) (node (lf 1499191) (lf 918834391621746740) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 122608834625572) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 7748479264659274694668) (lf 2105583) (lf 2105583))) (node (node (lf 12550627475) (lf 15033073699) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 1080987068354396218) (lf 516155) (lf 516155)) (node (lf 2007269) (lf 1098983324385181746) (lf 2007269) (lf 2007269)) (node (lf 3195173) (lf 7969903248337021779988) (lf 3195173) (lf 3195173))) (node (node (lf 4362346525) (lf 8855419019271705673744) (lf 4362346525) (lf 4362346525)) (node (lf 113813212455051) (lf 1008926177123582030) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911023) (lf 1062970471157170268) (lf 16040911023) (lf 16040911023)) (node (lf 3244369) (lf 129749620490276) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 155655) (lf 3277149) (lf 5369167910) (lf 155655)) (node (lf 10773348927599370608674) (lf 7084369465202851627036) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 129757137707148) (lf 12818571320) (lf 129757137707148) (lf 129757137707148)) (node (lf 16577896691) (lf 1062930883167813640) (lf 16577896691) (lf 16577896691))) (node (node (lf 24740152582149) (lf 837759151358033948) (lf 909830483788398648) (lf 24740152582149)) (node (lf 100617462112403) (lf 927851479636181036) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804250415303) (lf 1062972117002059788) (lf 135804250415303) (lf 135804250415303)) (node (lf 8255135803) (lf 666609716033650700) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 900827140743299136) (lf 9003074076237361938520) (lf 1220629)) (node (lf 33539064487979) (lf 8855364995867386429492) (lf 33539064487979) (lf 33539064487979)) (node (lf 1008927827197264028) (lf 105014769303590) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2105569) (lf 801722100888141844) (lf 2105569) (lf 2105569))) (node (node (lf 103914386186381) (lf 864770297587662864) (lf 103914386186381) (lf 103914386186381)) (node (lf 178127595274312) (lf 1008923977160769600) (lf 178127595274312) (lf 178127595274312)) (node (lf 2040049) (lf 1004418178241675324) (lf 2040049) (lf 2040049)) (node (lf 3227955) (lf 5369020452) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1597587) (lf 3482023) (lf 1062970465587003430) (lf 1597587)) (node (lf 129204361715851) (lf 918844285615931420) (lf 129204361715851) (lf 129204361715851)) (node (lf 62127843434513) (lf 105015977410568) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724918087124272316468) (lf 93462246801416) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 918820095354028164) (lf 109964249595948) (lf 134148203872312) (lf 918820095354028164)) (node (lf 64325255864371) (lf 123159664312364) (lf 64325255864371) (lf 64325255864371)) (node (lf 1549304248486510676) (lf 909832138022010900) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 17248985325) (lf 1098955282677268492) (lf 17248985325) (lf 17248985325))) (node (node (lf 5838659603) (lf 112163609403464) (lf 5838659603) (lf 5838659603)) (node (lf 9224227824150620029082) (lf 9150449851752004452406) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942181) (lf 134155384815654) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 1062930883167961108) (lf 3178761) (lf 3178761))) (node (node (lf 270363) (lf 7084369458605781860368) (lf 270363) (lf 270363)) (node (lf 118211393151111) (lf 981894675970031688) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250155) (lf 990902975072010314) (lf 16846250155) (lf 16846250155)) (node (lf 3506491) (lf 891810587452260388) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 8707709972986590625834) (lf 1543577607)) (node (lf 11068316684945203691532) (lf 1080987066341130268) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 981902380672499858) (lf 129749620613128) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986798679) (lf 129749620293640) (lf 7986798679) (lf 7986798679))) (node (node (lf 11745222791) (lf 123158389964846) (lf 7969939299124273365052) (lf 11745222791)) (node (lf 64324987297813) (lf 963865983540953134) (lf 64324987297813) (lf 64324987297813)) (node (lf 104575551798932480008470554) (lf 12818104356) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056891) (lf 8707628891700623392780) (lf 1056891) (lf 1056891))) (node (node (lf 14496743572) (lf 119860459233370) (lf 14496743572) (lf 14496743572)) (node (lf 106115557187741) (lf 8043645209526441345082) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925283) (lf 1062972119015325738) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 909808493555810324) (lf 3293461) (lf 3293461))) (node (node (lf 1269911) (lf 112159850397712) (lf 1269911) (lf 1269911)) (node (lf 5973286921) (lf 136353133035604) (lf 5973286921) (lf 5973286921)) (node (lf 1957999) (lf 972892974609006674) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 103359462211620) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2885787659) (lf 900827137522073616) (lf 972875381952938034) (lf 2885787659)) (node (lf 16174817455) (lf 112162400288812) (lf 16174817455) (lf 16174817455)) (node (lf 7852466261) (lf 860290892316508172) (lf 7852466261) (lf 7852466261)) (node (lf 66528305946681) (lf 118753162035208) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1543675923) (lf 1080963977066709046) (lf 990907372917112912) (lf 1543675923)) (node (lf 30239992635415) (lf 837768492375031860) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398294557) (lf 12818448420) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056431) (lf 891789697402585100) (lf 2056431) (lf 2056431))) (node (node (lf 14698373275) (lf 136352529055828) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 900825484228100160) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 111063492804664) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 1062930883168305172) (lf 3326245) (lf 3326245))) (node (node (lf 12953329821) (lf 819740897712635932) (lf 12953329821) (lf 12953329821)) (node (lf 120410416439435) (lf 981902372551442516) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129856946257) (lf 666609712007053320) (lf 62129856946257) (lf 62129856946257)) (node (lf 3277139) (lf 1062964968028782628) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 134148203675686) (lf 1138821)) (node (lf 30239724199943) (lf 9150404801462079504412) (lf 30239724199943) (lf 30239724199943)) (node (lf 100949364644900102929432590) (lf 105012755791880) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880275) (lf 97859890610184) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887652997285959254020) (lf 927831143905607708) (lf 1098981670956531768) (lf 9887652997285959254020)) (node (lf 133602810945683) (lf 1117002666804314156) (lf 133602810945683) (lf 133602810945683)) (node (lf 135804116066455) (lf 105013292875796) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056379) (lf 9002677717688710758412) (lf 2056379) (lf 2056379))) (node (node (lf 10182836931262867980292) (lf 927847087293972544) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 94905178124558541550665754) (lf 1008923976355463220) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 105015977410598) (lf 778319) (lf 778319)) (node (lf 17249018049) (lf 81369229459476) (lf 17249018049) (lf 17249018049))) (node (node (lf 103914654638221) (lf 123154966347792) (lf 103914654638221) (lf 103914654638221)) (node (lf 178127595274244) (lf 1117015865776078912) (lf 178127595274244) (lf 178127595274244)) (node (lf 1925227) (lf 1099000917242314812) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 801734195516096548) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409359877) (lf 3228021) (lf 8707664936990316838954) (lf 1409359877)) (node (lf 1053944578863022218) (lf 112160655704092) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728595) (lf 111063492804616) (lf 1728595) (lf 1728595)) (node (lf 13724918087123332661300) (lf 1062942977795899400) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 1140973575) (lf 10939433004) (lf 1098993765584617528) (lf 1140973575)) (node (lf 29140480991253) (lf 810743596075876398) (lf 29140480991253) (lf 29140480991253)) (node (lf 136903762043081) (lf 81370236452884) (lf 136903762043081) (lf 136903762043081)) (node (lf 17248919741) (lf 76971182964748) (lf 17248919741) (lf 17248919741))) (node (node (lf 1499287) (lf 981894680869027912) (lf 1499287) (lf 1499287)) (node (lf 35738222026805) (lf 112162400534582) (lf 35738222026805) (lf 35738222026805)) (node (lf 13060808272824844976162) (lf 93464864161834) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3326217) (lf 765693305882492948) (lf 3326217) (lf 3326217))) (node (node (lf 221207) (lf 7379535378184181071888) (lf 221207) (lf 221207)) (node (lf 8486430125394151096454) (lf 1008926176720928840) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129722662957) (lf 115461539381328) (lf 62129722662957) (lf 62129722662957)) (node (lf 3408193) (lf 990889780730806308) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 945849385739747370) (lf 13355835527)) (node (lf 1433647) (lf 123156979630124) (lf 1433647) (lf 1433647)) (node (lf 51133264076883) (lf 860268902083624972) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130775) (lf 945859281344233480) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187857) (lf 900827139937992756) (lf 9002983988851651575868) (lf 1187857)) (node (lf 134702322573461) (lf 1116988373153251374) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510733439131) (lf 122606955348004) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007727) (lf 7969795157547918180364) (lf 1007727) (lf 1007727))) (node (node (lf 1946378251) (lf 131955087138928) (lf 1946378251) (lf 1946378251)) (node (lf 12685107357) (lf 112162668970042) (lf 12685107357) (lf 12685107357)) (node (lf 1876069) (lf 122607492333618) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 990873288056438804) (lf 3440925) (lf 3440925))) (node (node (lf 1237135) (lf 7896134284241535614992) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 1117012568046501978) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 1062964973599031378) (lf 7584210991) (lf 7584210991)) (node (lf 3162443) (lf 108857020432420) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10403029131) (lf 89619862028304) (lf 846774591849726002) (lf 10403029131)) (node (lf 1974417) (lf 900822184887795756) (lf 1974417) (lf 1974417)) (node (lf 6241820693) (lf 1004413776973873164) (lf 6241820693) (lf 6241820693)) (node (lf 13872496543863466033208) (lf 972892974139195400) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3422740499) (lf 900827140340645946) (lf 1062968266563715152) (lf 3422740499)) (node (lf 104465887019158) (lf 864790090139303988) (lf 104465887019158) (lf 104465887019158)) (node (lf 1567303803656110108) (lf 115455096930340) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2023647) (lf 990868890010124300) (lf 2023647) (lf 2023647))) (node (node (lf 51129237020685) (lf 123159933378650) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806208975238779568160) (lf 9150485886046581620800) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911047) (lf 122609640030264) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 9002956945263654748180) (lf 3326247) (lf 3326247))) (node (node (lf 1843361) (lf 112160655376412) (lf 1843361) (lf 1843361)) (node (lf 8634004080183119200394) (lf 131956428636244) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657395039200723024) (lf 846753699786227720) (lf 1657395039200723024) (lf 1657395039200723024)) (node (lf 3490135) (lf 1098997064119549988) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 108857020432422) (lf 1138823)) (node (lf 1400875) (lf 1008908581581832220) (lf 1400875) (lf 1400875)) (node (lf 131405532684431) (lf 12818087944) (lf 131405532684431) (lf 131405532684431)) (node (lf 16309182643) (lf 5369004040) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720901) (lf 123158389817372) (lf 1062958370958917688) (lf 86321394720901)) (node (lf 8929061901273753084066) (lf 119860458373164) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798002144061472918) (lf 1004400583371014164) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846250171) (lf 76969572335628) (lf 16846250171) (lf 16846250171))) (node (node (lf 12147925139) (lf 981890282822516800) (lf 12147925139) (lf 12147925139)) (node (lf 138001394393267) (lf 918836590779252790) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827023) (lf 122609640030246) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 1062930883167944724) (lf 3187075) (lf 3187075))) (node (node (lf 121508719730837) (lf 6715425569931664982032) (lf 121508719730837) (lf 121508719730837)) (node (lf 12027664488512367419398) (lf 981896882375311432) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 7181262891) (lf 972886377539240006) (lf 7181262891) (lf 7181262891)) (node (lf 3211577) (lf 93463857414180) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 93463857528874) (lf 2483134469)) (node (lf 59926403964965) (lf 1080976071224852508) (lf 59926403964965) (lf 59926403964965)) (node (lf 12470512453668972429395) (lf 14965932040) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16712114405) (lf 1098976173398310920) (lf 16712114405) (lf 16712114405))) (node (node (lf 3154239495) (lf 15033983020) (lf 1062970465587003448) (lf 3154239495)) (node (lf 33538930286613) (lf 1008908582789791790) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101272265) (lf 1004418175557320724) (lf 15101272265) (lf 15101272265)) (node (lf 16443482301) (lf 6567806579146423091212) (lf 16443482301) (lf 16443482301))) (node (node (lf 12282159239) (lf 1080973872671359048) (lf 12282159239) (lf 12282159239)) (node (lf 33539064504349) (lf 1080963973643927606) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876163) (lf 909820589593149482) (lf 1876163) (lf 1876163)) (node (lf 3408145) (lf 801722101290909716) (lf 3408145) (lf 3408145))) (node (node (lf 778263) (lf 8043645186436697161744) (lf 778263) (lf 778263)) (node (lf 5436416071) (lf 113263388557390) (lf 5436416071) (lf 5436416071)) (node (lf 1639370194860933164) (lf 122610042732624) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3522881) (lf 108856349229092) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40133315338245) (lf 734172510832263184) (lf 1098971775352045610) (lf 40133315338245)) (node (lf 11745452175) (lf 900818886352863276) (lf 11745452175) (lf 11745452175)) (node (lf 64327672045651) (lf 122604942032908) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 1098981670956531720) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035389073414974177288) (lf 123158390014004) (lf 945864778902536262) (lf 10035389073414974177288)) (node (lf 1098981675319574676) (lf 1117015864568119342) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 120410684874907) (lf 14965735460) (lf 120410684874907) (lf 120410684874907)) (node (lf 909407) (lf 972854491232010252) (lf 909407) (lf 909407))) (node (node (lf 10537361555) (lf 123159128072270) (lf 10537361555) (lf 10537361555)) (node (lf 12685058205) (lf 123157785247802) (lf 12685058205) (lf 12685058205)) (node (lf 958565) (lf 105015306485810) (lf 958565) (lf 958565)) (node (lf 3359007) (lf 7969840197942238478356) (lf 3359007) (lf 3359007))) (node (node (lf 1826959) (lf 123154966675472) (lf 1826959) (lf 1826959)) (node (lf 1486246157188947978) (lf 981897974504915022) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16175194319) (lf 1099000918718709842) (lf 16175194319) (lf 16175194319)) (node (lf 3359055) (lf 972888576092618788) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13624270987) (lf 123154966274064) (lf 9002902918560800620594) (lf 13624270987)) (node (lf 32439284441139) (lf 1080966172666970156) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106587207) (lf 945860934504169484) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554777) (lf 1098997064119549960) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12013707411) (lf 102265520816186) (lf 1099008059235991632) (lf 12013707411)) (node (lf 35737953558581) (lf 1008916279773954100) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709890977949) (lf 120952655151140) (lf 123709890977949) (lf 123709890977949)) (node (lf 1827007) (lf 9002956940865608237068) (lf 1827007) (lf 1827007))) (node (node (lf 85837127537679366701088780) (lf 131956429054064) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705568800) (lf 123158994092096) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16711999689) (lf 134153237332024) (lf 16711999689) (lf 16711999689)) (node (lf 3391789) (lf 8707854076080038838292) (lf 3391789) (lf 3391789))) (node (node (lf 1335331) (lf 783712102706954268) (lf 1335331) (lf 1335331)) (node (lf 121509793849485) (lf 1080987070233444438) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974511) (lf 1098955282677071880) (lf 1974511) (lf 1974511)) (node (lf 3359067) (lf 801734195516096550) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3178845) (lf 1098976173398310950) (lf 155653)) (node (lf 1400995) (lf 7379508363183486566428) (lf 1400995) (lf 1400995)) (node (lf 129756131049612) (lf 1117024664016584816) (lf 129756131049612) (lf 129756131049612)) (node (lf 7852679251) (lf 891794094777597960) (lf 7852679251) (lf 7852679251))) (node (node (lf 1155085) (lf 89620667007004) (lf 9002956961756329164850) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 1080969471201902636) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748167) (lf 990868890211549196) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249018073) (lf 6272559594774731063308) (lf 17249018073) (lf 17249018073))) (node (node (lf 14161240211) (lf 1080966176089964602) (lf 9003074072938827055186) (lf 14161240211)) (node (lf 1405189058262908980) (lf 1080976072835465268) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 123709890863261) (lf 134153237332004) (lf 123709890863261) (lf 123709890863261)) (node (lf 8657969217) (lf 9003074034455920082956) (lf 8657969217) (lf 8657969217))) (node (node (lf 86322065875085) (lf 918820095554453520) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663171) (lf 123158187900992) (lf 1663171) (lf 1663171)) (node (lf 16711983305) (lf 105015977574460) (lf 16711983305) (lf 16711983305)) (node (lf 3457327) (lf 3758407716) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335435) (lf 3408241) (lf 134148203872294) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 1008911880116764700) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8781650092016033906830) (lf 105015306240008) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306044981) (lf 3758407688) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 7526974222789667537028) (lf 102265520603180) (lf 115454224498744) (lf 7526974222789667537028)) (node (lf 33538930286643) (lf 119852807913516) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526426882121) (lf 1004406080929234964) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846266589) (lf 972854491231846412) (lf 16846266589) (lf 16846266589))) (node (node (lf 99516339626117) (lf 1116998271643877440) (lf 99516339626117) (lf 99516339626117)) (node (lf 138001260109979) (lf 918839889314185270) (lf 138001260109979) (lf 138001260109979)) (node (lf 1153045214564941984) (lf 129749620613158) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3318163) (lf 846758097832951828) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615939724) (lf 810727103401459728) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127008023060679) (lf 7896134315027861192776) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 111057050402890) (lf 16040943819) (lf 16040943819)) (node (lf 3391803) (lf 1098971775351734308) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 846770193803214890) (lf 10000375941)) (node (lf 59927477723173) (lf 1116978477548601372) (lf 59927477723173) (lf 59927477723173)) (node (lf 120410953375891) (lf 122610042732552) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023543) (lf 115454224302088) (lf 2023543) (lf 2023543))) (node (node (lf 13892722831) (lf 112163273687086) (lf 972880879511273532) (lf 13892722831)) (node (lf 33538661720085) (lf 123158993944622) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133398278219) (lf 1062930883168428052) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058959399813308) (lf 7748398199865981878284) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 10738647188) (lf 13691543636) (lf 10738647188) (lf 10738647188)) (node (lf 33538661785629) (lf 7379562422871689527354) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892515) (lf 990896932791222314) (lf 1892515) (lf 1892515)) (node (lf 3178773) (lf 7969795161945964691476) (lf 3178773) (lf 3178773))) (node (node (lf 1319055) (lf 1008916277358034960) (lf 1319055) (lf 1319055)) (node (lf 48933166964745) (lf 119860458373204) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177933) (lf 134153237332048) (lf 16175177933) (lf 16175177933)) (node (lf 3260741) (lf 134148203675684) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1188989885118226438) (lf 864780748316999696) (lf 846774590507515954) (lf 1188989885118226438)) (node (lf 1581231) (lf 837769590141796396) (lf 1581231) (lf 1581231)) (node (lf 6241853525) (lf 860285394758287372) (lf 6241853525) (lf 6241853525)) (node (lf 66528440393817) (lf 1098987168514752520) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10805715085) (lf 112163273752630) (lf 972888576092667978) (lf 10805715085)) (node (lf 31339772796967) (lf 819754093865517108) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 111063492804644) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 7969840193544191967244) (lf 2105567) (lf 2105567))) (node (node (lf 14698111123) (lf 15033720916) (lf 14698111123) (lf 14698111123)) (node (lf 516151) (lf 1117015865373425722) (lf 516151) (lf 516151)) (node (lf 16443613413) (lf 1099000916571226162) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 9002920916466635718676) (lf 3227941) (lf 3227941))) (node (node (lf 4362346513) (lf 1080987065535823888) (lf 4362346513) (lf 4362346513)) (node (lf 129207314784459) (lf 8855419053356566134862) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040714415) (lf 1062970465587028060) (lf 16040714415) (lf 16040714415)) (node (lf 3342673) (lf 134148203872292) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 155659) (lf 3342685) (lf 118753161838630) (lf 155659)) (node (lf 10773348923200854310916) (lf 918834390011133980) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1695823) (lf 115461539487826) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 1098959680723648520) (lf 16846332147) (lf 16846332147))) (node (node (lf 24740957921293) (lf 864780749122306076) (lf 103359462211640) (lf 24740957921293)) (node (lf 133602945179827) (lf 109956800512044) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311441649815) (lf 105013292859412) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056435) (lf 7748299120674179547148) (lf 2056435) (lf 2056435))) (node (node (lf 29139004465171) (lf 112163071459363) (lf 29139004465171) (lf 29139004465171)) (node (lf 32439015923739) (lf 981883680853753908) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 93464864047142) (lf 1826911) (lf 1826911)) (node (lf 2105537) (lf 81367618846740) (lf 2105537) (lf 2105537))) (node (node (lf 121506572230797) (lf 900799095143497744) (lf 121506572230797) (lf 121506572230797)) (node (lf 178126521434116) (lf 1008926176184057920) (lf 178126521434116) (lf 178126521434116)) (node (lf 1974473) (lf 990896933999181884) (lf 1974473) (lf 1974473)) (node (lf 3309875) (lf 118753161691172) (lf 3309875) (lf 3309875)))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 801734195918815274) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 1008916278163341340) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843385361) (lf 108864469516296) (lf 62127843385361) (lf 62127843385361)) (node (lf 13724918087124272185396) (lf 846770192460890120) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 918820095555379332) (lf 13691543596) (lf 972892974139195448) (lf 918820095555379332)) (node (lf 33538661834789) (lf 123159932780588) (lf 33538661834789) (lf 33538661834789)) (node (lf 123709622509769) (lf 909808494965243924) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248985309) (lf 765688905285812236) (lf 17248985309) (lf 17248985309))) (node (node (lf 5838921751) (lf 927851487487967304) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150619963546) (lf 918844287360761910) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876647) (lf 860285396771553322) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 1098959680723795988) (lf 3211529) (lf 3211529))) (node (node (lf 270359) (lf 7379517363785671557136) (lf 270359) (lf 270359)) (node (lf 127007486173319) (lf 123158724771912) (lf 127007486173319) (lf 127007486173319)) (node (lf 15772246187) (lf 1062960569982378058) (lf 15772246187) (lf 15772246187)) (node (lf 3277117) (lf 909824986230177828) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 9002857878166480322602) (lf 2617319431)) (node (lf 11068532865973856059428) (lf 1117015863360159772) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1089988771729391762) (lf 134153237331976) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986667575) (lf 134148203675656) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 819754099167117364) (lf 8707809062073997606972) (lf 13892706439)) (node (lf 93091568025198314593337364) (lf 981880382318870574) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608357357961242) (lf 14965588004) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056887) (lf 9002776796880513089548) (lf 1056887) (lf 1056887))) (node (node (lf 14496825494) (lf 15034056867) (lf 14496825494) (lf 14496825494)) (node (lf 12953559227) (lf 1008911882130030650) (lf 12953559227) (lf 12953559227)) (node (lf 1990851) (lf 1098983323848310826) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 81369229623316) (lf 3326229) (lf 3326229))) (node (node (lf 1269903) (lf 123158993698832) (lf 1269903) (lf 1269903)) (node (lf 48933703852041) (lf 981902380201885782) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584211051) (lf 1004421478253002834) (lf 7584211051) (lf 7584211051)) (node (lf 3211591) (lf 972880879511109668) (lf 3211591) (lf 3211591)))) (node (node (node (lf 5033271307) (lf 112161125957648) (lf 990889780730855474) (lf 5033271307)) (node (lf 16174669969) (lf 123157516566572) (lf 16174669969) (lf 16174669969)) (node (lf 5973385237) (lf 891817738975625228) (lf 5973385237) (lf 5973385237)) (node (lf 13872528070710259515480) (lf 120952453726216) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1812111379) (lf 1116992774085738550) (lf 1062964968028782672) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 1008908583192444980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 191321265094740) (lf 6375997476) (lf 191321265094740) (lf 191321265094740)) (node (lf 2056415) (lf 8707754992490189996044) (lf 2056415) (lf 2056415))) (node (node (lf 8043618171440365453450) (lf 123159664943190) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564855) (lf 8043681241621995257920) (lf 1564855) (lf 1564855)) (node (lf 1958119) (lf 12818448440) (lf 1958119) (lf 1958119)) (node (lf 3162407) (lf 1098959680724140052) (lf 3162407) (lf 3162407))) (node (node (lf 15100813469) (lf 837755296490553372) (lf 15100813469) (lf 15100813469)) (node (lf 129206509461643) (lf 123159664312404) (lf 129206509461643) (lf 129206509461643)) (node (lf 1657395039200723052) (lf 76968229961736) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3539285) (lf 1098993765584617508) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 103359462211622) (lf 1204357)) (node (lf 10846928735012479320070) (lf 7084387479601361141788) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 131405532717255) (lf 76972189384712) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 3758391304) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720907) (lf 981874339434151964) (lf 108857020432440) (lf 86321394720907)) (node (lf 133603213631667) (lf 113263388508204) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061571270) (lf 860280997248581652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315739) (lf 76968364376076) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981059645083369476) (lf 927848738507571264) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 94905178124558541550600218) (lf 1008926175378751540) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843423) (lf 108864469516326) (lf 1843423) (lf 1843423)) (node (lf 17248952545) (lf 945837291111481364) (lf 17248952545) (lf 17248952545))) (node (node (lf 121506840682637) (lf 1116971880478507024) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 927853686846767176) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 108864469598278) (lf 8255283307) (lf 8255283307)) (node (lf 3506487) (lf 93462246801444) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483101701) (lf 3277173) (lf 9002812842170206535722) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 963882480913006620) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033618231379) (lf 111057050353672) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114419) (lf 97860293378056) (lf 16712114419) (lf 16712114419))) (node (node (lf 3154255887) (lf 117658683621420) (lf 990910671452045368) (lf 3154255887)) (node (lf 64324987412517) (lf 1008905284254859310) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564384969) (lf 122605479264276) (lf 14564384969) (lf 14564384969)) (node (lf 17248788669) (lf 972854491231862796) (lf 17248788669) (lf 17248788669))) (node (node (lf 1761431) (lf 981894683016511560) (lf 1761431) (lf 1761431)) (node (lf 35738222026797) (lf 123158994010166) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892581) (lf 122606955462698) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 8117333085738890510356) (lf 3293453) (lf 3293453))) (node (node (lf 221199) (lf 1008908580776525840) (lf 221199) (lf 221199)) (node (lf 8486466154191170060422) (lf 1080987069293920328) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1639371844329750628) (lf 115455096930384) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3440961) (lf 1062947375842476068) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355901063) (lf 3473791) (lf 972870983906623530) (lf 13355901063)) (node (lf 25841409253391) (lf 819754091852234796) (lf 25841409253391) (lf 25841409253391)) (node (lf 5973385299) (lf 666609717040283660) (lf 5973385299) (lf 5973385299)) (node (lf 16712130743) (lf 972880879511109640) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143082815497) (lf 112162266964020) (lf 8707854098070271393852) (lf 18143082815497)) (node (lf 134702859460757) (lf 1008923975952810030) (lf 134702859460757) (lf 134702859460757)) (node (lf 138003542139083) (lf 105015306240036) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007711) (lf 9002812825677532119052) (lf 1007711) (lf 1007711))) (node (node (lf 3959660571) (lf 136353133387896) (lf 3959660571) (lf 3959660571)) (node (lf 106115557138589) (lf 123158994042938) (lf 106115557138589) (lf 106115557138589)) (node (lf 7852630117) (lf 860290894866645042) (lf 7852630117) (lf 7852630117)) (node (lf 3473693) (lf 1062930883168108564) (lf 3473693) (lf 3473693))) (node (node (lf 1564823) (lf 8043708236831480463376) (lf 1564823) (lf 1564823)) (node (lf 1486246157188972619) (lf 131956429389936) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 7449731119) (lf 1062964968028889170) (lf 7449731119) (lf 7449731119)) (node (lf 3195211) (lf 972886377069330468) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11476770955) (lf 107212048072720) (lf 9002857882564526833714) (lf 11476770955)) (node (lf 16174817425) (lf 112162668757036) (lf 16174817425) (lf 16174817425)) (node (lf 64327672045589) (lf 105012756348940) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259286072) (lf 990907372917112840) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 5570453523) (lf 112162669617210) (lf 1098997064119550032) (lf 5570453523)) (node (lf 135252682399922) (lf 1008911881727377460) (lf 135252682399922) (lf 135252682399922)) (node (lf 191321265045532) (lf 122609640030244) (lf 191321265045532) (lf 191321265045532)) (node (lf 2023615) (lf 1062926485121794060) (lf 2023615) (lf 2023615))) (node (node (lf 51131384569877) (lf 123159933640794) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705601592) (lf 112163071623232) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781959) (lf 120959097602104) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 8117540251321749930004) (lf 3162411) (lf 3162411))) (node (node (lf 12953329809) (lf 123155771654172) (lf 12953329809) (lf 12953329809)) (node (lf 8634058123378647646346) (lf 136354475212884) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657395039200706640) (lf 76971182751752) (lf 1657395039200706640) (lf 1657395039200706640)) (node (lf 3178841) (lf 1062970465587003428) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 115454224498726) (lf 1204359)) (node (lf 32438747504683) (lf 8855274910680699322396) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998051014) (lf 6375637000) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9224480056519836713138) (lf 115454224138248) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112709673787525) (lf 1080953531236483100) (lf 1098987168514752568) (lf 112709673787525)) (node (lf 8929043885775664726162) (lf 15034056748) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 105013293023252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 846753699786424332) (lf 16846119099) (lf 16846119099))) (node (node (lf 99516339626131) (lf 123158188548160) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916399583387) (lf 837769591886659638) (lf 103916399583387) (lf 103916399583387)) (node (lf 141302345474265) (lf 118760074313766) (lf 141302345474265) (lf 141302345474265)) (node (lf 3195139) (lf 1098959680723779604) (lf 3195139) (lf 3195139))) (node (node (lf 121508719730829) (lf 7084360451406527102992) (lf 121508719730829) (lf 121508719730829)) (node (lf 12027736546106405347334) (lf 123158994157640) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16040960235) (lf 1004421477447696454) (lf 16040960235) (lf 16040960235)) (node (lf 3277113) (lf 945849385739436068) (lf 3277113) (lf 3277113)))) (node (node (node (lf 106501) (lf 3375481) (lf 972870983906426922) (lf 106501)) (node (lf 33538124898317) (lf 1117004868243882012) (lf 33538124898317) (lf 33538124898317)) (node (lf 12470404365078758055954) (lf 115461539381256) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16712114357) (lf 103358120001544) (lf 16712114357) (lf 16712114357))) (node (node (lf 5301985295) (lf 131952334995500) (lf 1098999263142838328) (lf 5301985295)) (node (lf 64325524332597) (lf 864786791604420654) (lf 64325524332597) (lf 64325524332597)) (node (lf 16711950553) (lf 972882532805312532) (lf 16711950553) (lf 16711950553)) (node (lf 15906611389) (lf 765688906225369100) (lf 15906611389) (lf 15906611389))) (node (node (lf 14429642887) (lf 1080973874818842696) (lf 14429642887) (lf 14429642887)) (node (lf 33539064438813) (lf 1116992771199762486) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876131) (lf 105014769614890) (lf 1876131) (lf 1876131)) (node (lf 3440913) (lf 6936777493816350752788) (lf 3440913) (lf 3440913))) (node (node (lf 778255) (lf 1008911879311458320) (lf 778255) (lf 778255)) (node (lf 5973286983) (lf 963883583645859918) (lf 5973286983) (lf 5973286983)) (node (lf 1639371844329701420) (lf 120952655151184) (lf 1639371844329701420) (lf 1639371844329701420)) (node (lf 3547567) (lf 5369167908) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188959098322862084) (lf 89619861700624) (lf 8707809052178392956970) (lf 1188959098322862084)) (node (lf 16040452267) (lf 112162266054700) (lf 16040452267) (lf 16040452267)) (node (lf 51132995624981) (lf 105012756004876) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781943) (lf 108857020432392) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035389081661512728588) (lf 1080962877555081268) (lf 972886377069412422) (lf 10035389081661512728588)) (node (lf 134152566751380) (lf 6863008549512073887796) (lf 134152566751380) (lf 134152566751380)) (node (lf 138003407790235) (lf 105015977410596) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138689183988937637950) (lf 1062926485121597452) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361547) (lf 123159128334414) (lf 10537361547) (lf 10537361547)) (node (lf 864795044787683484) (lf 1080966172667183162) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 7852564517) (lf 97862910869554) (lf 7852564517) (lf 7852564517)) (node (lf 3440927) (lf 9002857866071852417044) (lf 3440927) (lf 3440927))) (node (node (lf 8191210140627507527822) (lf 1080943082922999824) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328519692063694858) (lf 123159127425102) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040943823) (lf 990910678095855704) (lf 16040943823) (lf 16040943823)) (node (lf 3440975) (lf 115454224498724) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11476885643) (lf 123156242235408) (lf 909824986633027634) (lf 11476885643)) (node (lf 63225610018867) (lf 900825483422728236) (lf 63225610018867) (lf 63225610018867)) (node (lf 103367511432038939215151174) (lf 945832893937762316) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130777) (lf 1062970465587003400) (lf 16712130777) (lf 16712130777))) (node (node (lf 14161191059) (lf 963872585778118714) (lf 8117540285406610391122) (lf 14161191059)) (node (lf 66524279136309) (lf 8855337974269622157364) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853197) (lf 122610311200804) (lf 14832853197) (lf 14832853197)) (node (lf 9445859000902036996286) (lf 8117540246923703418892) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127663781805736280084) (lf 131956429316208) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559201) (lf 1080976073640771648) (lf 12953559201) (lf 12953559201)) (node (lf 2040039) (lf 134155384815672) (lf 2040039) (lf 2040039)) (node (lf 3457325) (lf 9003001981259928535060) (lf 3457325) (lf 3457325))) (node (node (lf 303139) (lf 1008901984511967260) (lf 303139) (lf 303139)) (node (lf 130305886871693) (lf 1117015867252473942) (lf 130305886871693) (lf 130305886871693)) (node (lf 17248952557) (lf 81366276538376) (lf 17248952557) (lf 17248952557)) (node (lf 3391835) (lf 93462246801446) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286725) (lf 3195229) (lf 103358120001574) (lf 286725)) (node (lf 1466531) (lf 918833290499489820) (lf 1466531) (lf 1466531)) (node (lf 1062970472097464460) (lf 12818571300) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7852679219) (lf 81369229328392) (lf 7852679219) (lf 7852679219))) (node (node (lf 24740152582155) (lf 810737553593761820) (lf 8707836078174203740210) (lf 24740152582155)) (node (lf 92487031319405306755432466) (lf 1116998268757737516) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804250415315) (lf 1062954524816015372) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153058410315284696) (lf 6567707499954620760076) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14161436819) (lf 1116994973108994106) (lf 8707854113463434182744) (lf 14161436819)) (node (lf 1405189058732695604) (lf 1117004869854494772) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 15101304989) (lf 134148203995172) (lf 15101304989) (lf 15101304989)) (node (lf 2105593) (lf 81366410887188) (lf 2105593) (lf 2105593))) (node (node (lf 103914386186389) (lf 702640712344371216) (lf 103914386186389) (lf 103914386186389)) (node (lf 1728707) (lf 1080969471202066496) (lf 1728707) (lf 1728707)) (node (lf 2040037) (lf 103360469008444) (lf 2040037) (lf 2040037)) (node (lf 3506479) (lf 103358119854116) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597579) (lf 3441009) (lf 1098993765584617510) (lf 1597579)) (node (lf 102816082649227) (lf 8855301932278463594524) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843434569) (lf 12818251784) (lf 62127843434569) (lf 62127843434569)) (node (lf 66528305913909) (lf 5369020424) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 918813498284261508) (lf 105564055535660) (lf 118753162035256) (lf 918813498284261508)) (node (lf 31339638579237) (lf 15033073708) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526426865737) (lf 891817739512496148) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846266557) (lf 990868890009763852) (lf 16846266557) (lf 16846266557))) (node (node (lf 810733704834072708) (lf 1116999922857476160) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7010609527555859234970) (lf 864791189650931766) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564909216) (lf 134153237332006) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326211) (lf 81369229475860) (lf 3326211) (lf 3326211))) (node (node (lf 8117414155484147122316) (lf 1008905282241593360) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 118210990497927) (lf 1008919579651063880) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943787) (lf 122609103142986) (lf 16040943787) (lf 16040943787)) (node (lf 3440955) (lf 97860293378084) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9933258885) (lf 3539321) (lf 7748479281151949111338) (lf 9933258885)) (node (lf 59926403915789) (lf 1008923974744850460) (lf 59926403915789) (lf 59926403915789)) (node (lf 133605092909203) (lf 120952655151112) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147479) (lf 118753161838600) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 95668451049518) (lf 1062952873400860732) (lf 11745222795)) (node (lf 64325524299813) (lf 927837186387722286) (lf 64325524299813) (lf 64325524299813)) (node (lf 67626206978123) (lf 1098983322371915796) (lf 67626206978123) (lf 67626206978123)) (node (lf 1126034063100707004) (lf 7969759128750899150860) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 118757994446996) (lf 13691805780) (lf 118757994446996) (lf 118757994446996)) (node (lf 11658630518499585720364) (lf 918839889582620730) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1990891) (lf 990885382885965866) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 9002812830075578630164) (lf 3195157) (lf 3195157))) (node (node (lf 1564833) (lf 9150485859658302554128) (lf 1564833) (lf 1564833)) (node (lf 5973352521) (lf 15034056788) (lf 5973352521) (lf 5973352521)) (node (lf 15906676941) (lf 134148203995216) (lf 15906676941) (lf 15906676941)) (node (lf 3293509) (lf 891816085010481188) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1188989885118226436) (lf 878307490117713936) (lf 891810587452309554) (lf 1188989885118226436)) (node (lf 1433745) (lf 864791188308672556) (lf 1433745) (lf 1433745)) (node (lf 64327672078421) (lf 105012756152332) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528440393785) (lf 111056043720712) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 87970662170764) (lf 123157517459510) (lf 1098989367538090058) (lf 87970662170764)) (node (lf 31339772796951) (lf 1008906384169156660) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956382669815962) (lf 111057050353700) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 8707709956493916209164) (lf 2105535) (lf 2105535))) (node (node (lf 12550627467) (lf 15033983060) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 918844288031850560) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 122608163455032) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 945837291111841812) (lf 3260709) (lf 3260709))) (node (node (lf 1319069) (lf 1117015862554853392) (lf 1319069) (lf 1319069)) (node (lf 120410282221707) (lf 1080987069696573518) (lf 120410282221707) (lf 120410282221707)) (node (lf 8855513644349823500462) (lf 1098999268176199772) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162451) (lf 972892974139195428) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 9518673074317735018500) (lf 3318163) (lf 120952453529638) (lf 9518673074317735018500)) (node (lf 10773348927598900822020) (lf 819740899725983772) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535523139655) (lf 118760074371160) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662547) (lf 2550431752) (lf 16443662547) (lf 16443662547))) (node (node (lf 24740957888517) (lf 112161126055964) (lf 972880879511109688) (lf 24740957888517)) (node (lf 102816485367955) (lf 981894675969933356) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804116164807) (lf 81370236092436) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056427) (lf 7969660049559096819724) (lf 2056427) (lf 2056427))) (node (node (lf 46731190509573) (lf 112163072270400) (lf 46731190509573) (lf 46731190509573)) (node (lf 67623924949035) (lf 123157382594612) (lf 67623924949035) (lf 67623924949035)) (node (lf 778331) (lf 105015306240038) (lf 778331) (lf 778331)) (node (lf 17249018097) (lf 846758097832935444) (lf 17249018097) (lf 17249018097))) (node (node (lf 88521223348365) (lf 112159850070032) (lf 88521223348365) (lf 88521223348365)) (node (lf 178127595175940) (lf 8855419045659984740416) (lf 178127595175940) (lf 178127595175940)) (node (lf 2040009) (lf 990895278490615868) (lf 2040009) (lf 2040009)) (node (lf 3424565) (lf 129749620146212) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1089541) (lf 3539313) (lf 6936777505910978658346) (lf 1089541)) (node (lf 1053944579064422562) (lf 9150485866255372320796) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1513271052884099144) (lf 108858027065352) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 112434528969722038816768052) (lf 93463857414152) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1171471) (lf 13691805740) (lf 990907372917112888) (lf 1171471)) (node (lf 33538661834773) (lf 131956428636204) (lf 33538661834773) (lf 33538661834773)) (node (lf 136904298930391) (lf 1004413777510744084) (lf 136904298930391) (lf 136904298930391)) (node (lf 17248985277) (lf 76969572352012) (lf 17248985277) (lf 17248985277))) (node (node (lf 1237139) (lf 109964249694280) (lf 1237139) (lf 1237139)) (node (lf 9224227823600260169882) (lf 1008916279908171830) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942183) (lf 801734198536060970) (lf 942183) (lf 942183)) (node (lf 3260681) (lf 765693304271880212) (lf 3260681) (lf 3260681))) (node (node (lf 270351) (lf 1008906381753237520) (lf 270351) (lf 270351)) (node (lf 8486466157489772093634) (lf 1080973869248577608) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9224444023324234301610) (lf 1062972121162809418) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3350935) (lf 97861903990820) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 891806190077001770) (lf 4764803079)) (node (lf 11068532865973856059404) (lf 810743593928343596) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1089990970752647314) (lf 134148203995144) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130803) (lf 891816085010481160) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892968591) (lf 837768497676632116) (lf 9002956967253887303740) (lf 13892968591)) (node (lf 103915996995733) (lf 123156979941422) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510733439179) (lf 105014769303588) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056879) (lf 801717703244398604) (lf 1056879) (lf 1056879))) (node (node (lf 14496825492) (lf 15034056899) (lf 14496825492) (lf 14496825492)) (node (lf 103916399665309) (lf 8855301948771138011194) (lf 103916399665309) (lf 103916399665309)) (node (lf 1990819) (lf 1099000916034355242) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 945837291111645204) (lf 3375389) (lf 3375389))) (node (node (lf 1564827) (lf 1080976070419546128) (lf 1564827) (lf 1564827)) (node (lf 14564270279) (lf 123159665279062) (lf 14564270279) (lf 14564270279)) (node (lf 7584211047) (lf 990907379560972370) (lf 7584211047) (lf 7584211047)) (node (lf 3293511) (lf 1062952873400696868) (lf 3293511) (lf 3293511)))) (node (node (node (lf 5033517067) (lf 112163273441296) (lf 1062947375842525234) (lf 5033517067)) (node (lf 1581201) (lf 1116992771199516716) (lf 1581201) (lf 1581201)) (node (lf 64327403610133) (lf 909832137485139980) (lf 64327403610133) (lf 64327403610133)) (node (lf 13872528070710259515448) (lf 129749620490248) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3422724115) (lf 864793393975787578) (lf 1098993765584617552) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 7379562419573154644020) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567303803656110108) (lf 14965932068) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2056383) (lf 945832893065330700) (lf 2056383) (lf 2056383))) (node (node (lf 1286173) (lf 123159665205334) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 1008916280579260480) (lf 1564847) (lf 1564847)) (node (lf 2023655) (lf 6375997496) (lf 2023655) (lf 2023655)) (node (lf 3211559) (lf 7969939277134040809492) (lf 3211559) (lf 3211559))) (node (node (lf 1319057) (lf 864776894657429532) (lf 1319057) (lf 1319057)) (node (lf 8634058124478226456770) (lf 123159932780628) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1657386792662171728) (lf 765688905285599240) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3408215) (lf 990910671452045348) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 1062952873400696870) (lf 1335429)) (node (lf 10847144907794593103878) (lf 7379535384781250838556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113813078204559) (lf 105013292728328) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 103358119837704) (lf 16846315731) (lf 16846315731))) (node (node (lf 112709673787531) (lf 123155771580444) (lf 972886377069330488) (lf 112709673787531)) (node (lf 133603213598867) (lf 13690896428) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191327264458147414166) (lf 765693306889125908) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315707) (lf 765688905285795852) (lf 16846315707) (lf 16846315707))) (node (node (lf 83418980840616371454885892) (lf 105564055699520) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916399648939) (lf 1080987067951743028) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 12818448422) (lf 1827035) (lf 1827035)) (node (lf 17248821441) (lf 972858889278357524) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914386137229) (lf 783705505637187600) (lf 103914386137229) (lf 103914386137229)) (node (lf 47834058006599) (lf 112163608494152) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742795) (lf 108858027147334) (lf 7315742795) (lf 7315742795)) (node (lf 3522871) (lf 846770192460890148) (lf 3522871) (lf 3522871)))) (node (node (node (lf 73733) (lf 3309941) (lf 846770192461004842) (lf 73733)) (node (lf 33538124898341) (lf 981896879422521372) (lf 33538124898341) (lf 33538124898341)) (node (lf 63227757764691) (lf 12818448392) (lf 63227757764691) (lf 63227757764691)) (node (lf 136905641320629) (lf 97861903990792) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5301739535) (lf 119857706909740) (lf 1062968266563715128) (lf 5301739535)) (node (lf 64324987412501) (lf 819750795330633774) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711885015) (lf 945860935041040404) (lf 16711885015) (lf 16711885015)) (node (lf 16443613405) (lf 1062926485121449996) (lf 16443613405) (lf 16443613405))) (node (node (lf 12282159251) (lf 123158725419080) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026781) (lf 1008919578443104310) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925349) (lf 860290894329774122) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 8707628896098669903892) (lf 3326221) (lf 3326221))) (node (node (lf 778267) (lf 7379562399781945344016) (lf 778267) (lf 778267)) (node (lf 8486466157489704943750) (lf 1117015866312949832) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429734148749317144620) (lf 122609640030288) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3473729) (lf 1098976173398310948) (lf 3473729) (lf 3473729)))) (node (node (node (lf 108861718642823) (lf 3506559) (lf 990885382684540970) (lf 108861718642823)) (node (lf 11142328850567594852366) (lf 837768490630152236) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327403610195) (lf 105012755988492) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880279) (lf 990895278289027080) (lf 16577880279) (lf 16577880279))) (node (node (lf 44531361882121) (lf 98966985932852) (lf 9003074060844199149628) (lf 44531361882121)) (node (lf 103366241173652) (lf 1008926174976098350) (lf 103366241173652) (lf 103366241173652)) (node (lf 121510733373595) (lf 122607492284452) (lf 121510733373595) (lf 121510733373595)) (node (lf 974959) (lf 846753699786588172) (lf 974959) (lf 974959))) (node (node (lf 6107144219) (lf 136353133650040) (lf 6107144219) (lf 6107144219)) (node (lf 12953559221) (lf 1008919578711539770) (lf 12953559221) (lf 12953559221)) (node (lf 893029) (lf 1004406082942500914) (lf 893029) (lf 893029)) (node (lf 3490077) (lf 1098959680723943444) (lf 3490077) (lf 3490077))) (node (node (lf 1826967) (lf 1008919575892967440) (lf 1826967) (lf 1826967)) (node (lf 1486237360290619402) (lf 136354475901048) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16175194347) (lf 1062972121699680338) (lf 16175194347) (lf 16175194347)) (node (lf 3244363) (lf 1062958370958917668) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13624254603) (lf 963859940119330832) (lf 891810588123512882) (lf 13624254603)) (node (lf 131954281660560) (lf 102260219002924) (lf 131954281660560) (lf 131954281660560)) (node (lf 7852433429) (lf 76972189941772) (lf 7852433429) (lf 7852433429)) (node (lf 13872528070710125068344) (lf 1098993765584617480) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 10134659219) (lf 112163273785402) (lf 1062970465587003472) (lf 10134659219)) (node (lf 1107989974220161174) (lf 918844287226544180) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709890977997) (lf 118760074313764) (lf 123709890977997) (lf 123709890977997)) (node (lf 1958111) (lf 1098955282677628940) (lf 1958111) (lf 1958111))) (node (node (lf 51131384569869) (lf 1117012565295038554) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 963882483328925760) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16712081639) (lf 129755190755384) (lf 16712081639) (lf 16712081639)) (node (lf 3244331) (lf 8707836061681529323540) (lf 3244331) (lf 3244331))) (node (node (lf 15100813457) (lf 1080949679992438812) (lf 15100813457) (lf 15100813457)) (node (lf 8634058124478159274122) (lf 1117024657037197396) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194349) (lf 972854491231649800) (lf 16175194349) (lf 16175194349)) (node (lf 3211609) (lf 1098999263142838308) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 118753162035238) (lf 1335431)) (node (lf 32438747488267) (lf 7379562406379015110684) (lf 32438747488267) (lf 32438747488267)) (node (lf 999912930287337614) (lf 14965571592) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2007157) (lf 118753161674760) (lf 2007157) (lf 2007157))) (node (node (lf 112710479126669) (lf 1116982328255512604) (lf 111056043720760) (lf 112710479126669)) (node (lf 8929061900174174208146) (lf 131955086458924) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777753) (lf 122605479067668) (lf 1777753) (lf 1777753)) (node (lf 16846332141) (lf 891789696731217932) (lf 16846332141) (lf 16846332141))) (node (node (lf 10537312389) (lf 123158390112320) (lf 10537312389) (lf 10537312389)) (node (lf 138001394393259) (lf 8043618185729653817398) (lf 138001394393259) (lf 138001394393259)) (node (lf 1153045214564942040) (lf 120959097602086) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3219847) (lf 765693303332323348) (lf 3219847) (lf 3219847))) (node (node (lf 6936696433977169445004) (lf 7379508356586416799760) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118211393167559) (lf 1080976074177642568) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846266603) (lf 990900776048754758) (lf 16846266603) (lf 16846266603)) (node (lf 3309881) (lf 972870983906312228) (lf 3309881) (lf 3309881)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 990885382684344362) (lf 2483200005)) (node (lf 59927477723179) (lf 1008919576698273820) (lf 59927477723179) (lf 59927477723179)) (node (lf 12470512453668838203410) (lf 115455096930312) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 136905641205941) (lf 108856349229064) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731956875) (lf 136350381572140) (lf 1099008059235991608) (lf 9731956875)) (node (lf 31339638464533) (lf 1008911881324724270) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711885001) (lf 990896931314827284) (lf 16711885001) (lf 16711885001)) (node (lf 1153058959936815324) (lf 6936741460621285212172) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 14429905047) (lf 1117002671837872200) (lf 14429905047) (lf 14429905047)) (node (lf 35738221977645) (lf 1008926175512969270) (lf 35738221977645) (lf 35738221977645)) (node (lf 1925351) (lf 93464864358442) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 7305712375291212873748) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614215221262) (lf 9150449830861283524624) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 4899528713) (lf 123159128408142) (lf 4899528713) (lf 4899528713)) (node (lf 16175177963) (lf 122610311200848) (lf 16175177963) (lf 16175177963)) (node (lf 3178821) (lf 118753161838628) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205138888510980100) (lf 810737552788455440) (lf 8707836073776157229098) (lf 9740205138888510980100)) (node (lf 16040452239) (lf 98961684070444) (lf 16040452239) (lf 16040452239)) (node (lf 7852433491) (lf 860280996711710732) (lf 7852433491) (lf 7852433491)) (node (lf 16577650871) (lf 945864778902454280) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035389081661512728584) (lf 837769597188259894) (lf 990900775847329862) (lf 10035389081661512728584)) (node (lf 1098981675319574676) (lf 7084369478396991160372) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9224371956933029675210) (lf 103360468844580) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 1098955282677432332) (lf 2105595) (lf 2105595))) (node (node (lf 12550643867) (lf 1080977171206242382) (lf 12550643867) (lf 12550643867)) (node (lf 1564735) (lf 1008923976758116410) (lf 1564735) (lf 1564735)) (node (lf 827429) (lf 990896933328093234) (lf 827429) (lf 827429)) (node (lf 3490079) (lf 891794095449096212) (lf 3490079) (lf 3490079))) (node (node (lf 1318945) (lf 1008923973939544080) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 1008923978100293710) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943791) (lf 990910671653404760) (lf 16040943791) (lf 16040943791)) (node (lf 3490127) (lf 118753162035236) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13624369291) (lf 123158389719056) (lf 972875381953134642) (lf 13624369291)) (node (lf 32439284424723) (lf 112163071459372) (lf 32439284424723) (lf 32439284424723)) (node (lf 103366625961301253300994070) (lf 1004418175020449804) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17249018101) (lf 1098999263142838280) (lf 17249018101) (lf 17249018101))) (node (node (lf 12013723795) (lf 981886984287633466) (lf 8707836095766389784658) (lf 12013723795)) (node (lf 66524816023607) (lf 927853685504589876) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733389981) (lf 129755190755364) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105473) (lf 8707836057283482812428) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663781805736280076) (lf 136354475565176) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17248559293) (lf 1117004870659801152) (lf 17248559293) (lf 17248559293)) (node (lf 1892553) (lf 1004411581171810364) (lf 1892553) (lf 1892553)) (node (lf 3359023) (lf 9003074038853966594068) (lf 3359023) (lf 3359023))) (node (node (lf 319523) (lf 6715425576528734748700) (lf 319523) (lf 319523)) (node (lf 130306960629901) (lf 1080987070501879898) (lf 130306960629901) (lf 130306960629901)) (node (lf 1974509) (lf 801722100888010760) (lf 1974509) (lf 1974509)) (node (lf 3440987) (lf 846770192460890150) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p34409 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcba194c36b06510c9e1b58326846708141194299840e0a6214ec207053911461c3845088970e1c22543b587060ed224ec5190939126e28c849a8933146424c42f386da0bca17bc36d05ed0a8610382a08537081c14d429f840e0a7a11ac20504690ede1c183b687670e0c1d943af87060eba1d8c38307610fce1c283f287eb0e141fa444f870e113a24ac5190929125e28c849687030da41c045238a2a148a917c5db2249139e28b84e689c7145c27144e18a2e1382272c51709c9148628a85208a3f145428f45258a2a1492904c4b5241147de1c391f6a3bf08148ef5179840e45e28adc36d22b548b60da81788fe720443f9479390821e4a915c62f24530e44813c7c7106d3ca67949026a44f096c03c8230a44b1d2c41b52238196031c016522186da195409982f6a43f11ac22f84771edd487634885010d8511361c3844c9e53117c23b8f28a41304d4904417d83c60cdc0aa817c8eb31ef43ac521b82fa09240bd521982b21a2c21a84cca42f07bc0a252158d260ca2909c08d231a05ea908c4a31715176628c85150981175e2ec85d70aa1483e1b6813305e520fe420883ea41b3df42309102a4171b8437486be8e9b010408a874d0721113630d844ca413146432d83a50935409e7968461204d1136083844c8997055c21a84caa40f0e142d68550a40b01148a352038a2a12ec0f9870b0a450cae1b5832aa40307040e58144a3ff07240eb8144a3fb47d40f381cb034547ee07e844ea3f311642328fe6a3ef145c28c8448850b080c14251f583ce05128f9c38701fa11328f8c693065547be8f78f1508b23c628f7c47308c23fa28bec70922f947b63868380a3d70e1c2264731901e1cc28f4c1ef0299479e1c183cf0ae20eca89dc36903e20d5c1c0477fa2761dfa8f2c0b504b10cb61b5832ca3c70dac349832ca3c3057c0d251df8b5a020411951dd8bc6177c2a845278e2a149a8edc9c114560234544477584821dd28ecc9e7011a29328ebc135093147561b5860d0c220cba8e9c03d239547460e081cb028d473e1b5860d0c220ca28e6c20100de088a8e5c55707251dd62ab8599040201ac01e82230eea0e4a3e3c80f0f8d47260e081cb029945368a681148e97203c3a54e7f8c0217ec37e474d8f921ebc3a64e759cea117c73f51c7822205f28e2c6ef0dd6098a8e1c3690e2e07e41c051c18e2e14928dfc70d0d8946f641588290be546ee2e98367016a095a8dcc557071d46de06b89cc812301ac04851b58aaa16ea110c5590b3208040359161044244e43b051b3a3221c1c37e51b18706146c28c83b6a35f1c5c8d7478990921e228d7c51503f2149a8d6c1ef23570314073414f8aae156c87d414b8296070c0a751a9820e1142176c36505d9469e01b838f00bf017c8d2c72d0f81468e01b838ea34301dc1f8519f82c205741f8519d8f62466e428877ea333071c0ec80e68ea321343a8519783e2465609a814ca32744ec3ed51918d1e1a342a840ad8b4a179a054c0a9002602b28c7c07707e546360da80dca3171a4428086c48843146c0678420a31301dc1fa51878ac216842e45185808a03dc0165183826607c40a651818d160564189517f86d61a6c8bec5d70df945ee28b836b0d3a1bf28bcc61b020e0a720d4c60b0aa2194432141a7834e07040d451638a66458c2dd5177841a45d603091738ec61cb6425872ca2e30b1c1228210a2df01140cb8126a2db013c031516b8d261bf28b4c7090d7d459e40d8764812300c406b8090a2cb1c6c3df516390322124409516183fa00ec1238210a2bf028c0c2818f03b945763e1881b9076206a8acc2c70c611dd68ac87748e4b1f1c392876904191c8639088350c61456e32f813f05ed1f4e3e9915990921efa8abd0a70792391a8aac7d310921d828a9c55b008211dc1c945fd8bfa17dc37e51518c321a7414f411788c603c408b514f8aba0b2c108514d8ece1d264108748a29719e433f86fca2931a44271514780ea028a8a2c5150a4d450633e85bd8d0a1bf22dcc385228114a62de85290b71450e2cb85baa28316b404083f2800f001c002914081ef03e407b81dc8843179421046c98a36179421246c78d8e1b7c3645121840e0b4c89051418c0e0a1289fc13302891dce28d84208e531ca43b947cf8ee2203c3e7513d8dba17cc427913b90a2208a3e5c8490fa51c6e38d87caa27321243ba47d58046049a38fc71f0fa91fae09a81dc8f431ca43d047cd8e421faa38fc71f0f991f5e3eb883b0fd144de2dd91358fa6212440c476f90961dba899c0fb024d1db6424876ca2631db442487988eef1e2c41d8776a25f03f4093473f90561cfa896c139027a00b2895c13b026e00b2894c131025e00b2893c69102c2138a892c51707be10821bcc36106f12d2619c8b48a247119422c90aca24303ec308829ca23f070c0e581a4a23b079c88bc133029944560e281cd0349444e2388459216508360fe820ca21f445488b9112a0e7443c83982a505723eba839d073054e3f2a88bd1171fa20a9c83a5115a22a0af415282b91f6d446e4a59119886a252288bc2ab05823ea2889d113222b445415882c71f4d44567e282ad20e1444e7dc9065056a424a888c427177d443e8348fbd055a4232886c045024d37ae22a84651ee100e601c8deb006200d47414deb807237f401d8dea807300cc01c803f1bd9) (ReplayFast.packedGroup 6 0x57c196532782c20f9427253258ac61542991c23304c54b3e11885dd259d4c8660289e708562fa298fc5e5019e108a813d0270c514b9609692e4a63b0cd498dc21d24a14c6621080cf0bca4c5e8ef8262a62b0a8c976910ea6270c549878378a6230c54987c7a50f654c3603a9306a61709dc984c1eb06b247b2983c5a304611de62e98335043a093c3bc877d23361edc11181af245546768ce8222a5530d4c9545305856a410a981c21d066a093c3bc877d23361edc11186cf06f14c060af91f093630bec4d852ff8c22190a97ec1e523761c148cd87b104ad4bee0ab84eb238d4956971816b24aa0cb297cc1cd244e0cb297bc68b25d14bc6978816505314bd60268218a5e345e4978829aa5e716ac1195151853e454430d84e2a5e3186427152ef84f646023cbc12d0f2d4bb607d8298a5d704fc24d484f826a126a3cbc51106c6193413d82ed0f2e213a974c21d23764b6c18a52e7843a46ea972c64d05d94b8e1f3816909c94b861ef92dea50b02343a147dda50a1f7296fc6df0dc6139496ec1cd0ee54b6e3d28780a5b3011405152d7826a213296ac15709994b4e0e684e48e6f1cdc3e4528b83da4a2a94fc36b253d4b460fb927ea59f16b43b952cd8aea0ed2920c69124814b2e38a915ea59312ec8d752c78e16457a962c5370a8e190a92ac231045a16b492a52c384764112960c21b06594afe2b18642a57b1c2c93c52bb8a06149295cc1ed0a0a4a2a95bc37902fe4ad63ab87b8a56749bc1c852b1826a1272957c6150cc14ab60ad815d00594aae30791f2a553057c8f152a78dc21ba436252a58e6e207a951c70b0d261b12950c6570df910462ea8410a53f1a5c195929d8c2a1bf294dc5d5044547860f591e0a53300f404952978d360cb294ac69109f21b12949c155066e05fa948c0b501b94a3e3788262a51b45248bc91f0a5171c5429252898b4608ba3f5c5190fd5493608f924ca50f087418a52858fe2120a941c4b123294a0691587b7105217ba93fc70b0a49491e3859246a4fb0584920514f8f6e20a48a74b198a06480a583cb07163249ee385850324f307cc292527787a6104293ac08d24d9496e382925aa4e71c2c281923aa4e3083c937c76b0f9149b605a821d01ba46ec935d19b0e7149a60e98144a4cf44ac17c52658d3a139a931c39724c319340968482a4bf0114052525d86f2486406e42978d2e058c14b832ea4b748cc92cc82f0be1495e3fd874ea4ab05ac2725253848e3b0a928c1590d160c52927cec7048e417a42cc17f10b20372926c1190059492e09982f8a49348641bc524783da141c292524582c21392921c1cd01cd49061ef84e4a47f15641239161247b459c2dd523b83ee149291cc3df084148de1ef923582d61a7427245f5873e108c378849a8bdf17d436785eea467078c915c70506f148663a087b8a427055c0bf51e5803608ca8e0c077015545f62e88397082545de3658378905f1eec417515f83e612ec8a25159886a13328a7c5d10be5216639f875490af1f343e2485583a605323a1c0dd0be21d0c41748538bb6108a428c55b245521361cf849a81bf02dc06f43138f460c4a425c1070c360a7a126c77b04992126008801d024d21060f09212907701148af4835806a45da265c50f099520ae2ae91589023143c90c480f8d1e45f2401c36723c91ef628a91c08443091c1104091848202421bdc03f229d0a061018280841307f4104425786c20dea111c36704ad08061008222844b080411242ef86ca0bba10cc1ff0431085e0ff8216842b07fc10a425986ce0962107c1fd041d082e0fe820a842307f4108428784060a1a141c20305050dde1b0837686eb0d841ba437386c20dca208c51308211eee3de87ba8f2f1ef43cb47438f7a1d0a0dfc811037d1d5e40887568fbf20443ef47af9022200a3a0c8110e81003e3d7800e8ed71ebc3b547378f5e1cda399c7af0e651c8e40787228e6b203c39a4829905620a23c2c82b0f091df6415877c8f1f21043c747f190821fc23fec84d0ff91e9642687a48ef721343bd481390a2204a393c8510e4d1fee42887fa8fb721443ed47a390a21e8a3c8c8510f21208641088349017208440547f990421fe23d6c8210f591e76410879c901320ec40447e390761f8a3fbc84b0fed1f8642587e08f37212c3cd4533909214ca38cc8490e311f9e42487e68dbb215436e484f90b21b7240bc8530db9205642b86dc9027213c36e4533902614ca3afc8170a651d7640a8532837f1d7c0df475b8eba06fa393c75b037d003e393800e8e471c8c007471d8e3a003a38cc719001d48c620583f4a2e307f42aa917086230d8c188431386c60c4a18ac3630629133628784cc88fb144423e44818a22120223fc51108fd120e28884828827144c2094deb88da37aa913c205244d48561b59214a293145c8a445278a2a149a8f6c36923d9475e28c91d6a40f081490351f186d647c28fdc38723f547362cd91cca38b032c8e2519f870a467a8d0c385234146a630d91a8a3130e148c451618ab245828a8c20722a146061b19180a31f0e148c751278a02449a131c36f04c5109628d8424845b08141164231840a08c2117c205045d137e28b84de87ef0e141fb43f1870a0fc21f7c38507dd107e28d841e883b146c20e44238a36108a17ac36d05e90be61b682f888930e1c224432f86d6)) (q (ReplayFast.packedGroup 6 0xa1208bc36b06da4de4415874518ae33c408b82351a0a0b4c30882d1191a0a842308015004610fc67580a30126034c9d68c1a887f10fc0e381cf0d6e068a21fcc8d19ba4da46678cff0b3208fc020874a846b20ac9bc8cf10c0a1d1462b81170546117c21f938d046a323221fd37919e2117c30285470a72313466786fb19fe20cc40e83ff07fa33e4672806f0b36131421f87d707b520ce9bc8cf108be1814151800510661c8639087c4906733c422f8392903b17fc2e4474ba76a1d2a37dc547189a333c2cc937919e2117c30282a30df632341678cdd047e18c4419881b23691bee9bc8cf108be181415182359b8a20dc3184117a6f20dac1b6836f05324bb414d80150046151c3088235199e045c6788c8d08c21bbc1b586fb0dce0dbc1b4835d033a449c67c86bf184233942628b59159a0874552474b903a16ea08bcd0519e2323423080410c06337416486ef0dce1b04361863107fe20dc055874b02de045a60bc76d042d1d162ad882b26f20dac1b68d050c220a8414d82d301d233c464684610082155c295809303fe0dac1b6861105360a8c62b8cff2746333c08a87450fce10fc2618c2119ca01bc38c804d183520ae2af93791056010c60b8c2718f6314c0788461187a20ac60b8c2718a64de46e98c7a984f32746134dd380864eaa61ecc3d26bd350e00a8023014d16de2cc85b6993b010c9bc8c9d08c211cc23b8dd91b9e30f435d86b7041e36246e98765048a206c2dd85930b3231346a14c9d80863274165820f0ed237163e391529963006c0534c9d808649c461ec36b06da0a8c15f829b0c2235ea613cc9d184e328415c8ca11b8a330c122836f06d24da413b8c950bd216649c14c27a6f20dac1b68c270c220b4414d4c27996e010c663939b08be49c260bc82b26f2309c65b93b126f232dc1b5836d0c220a6c1688ca1275e034c0498459197e1adc6618245182e013441a83c91961309e0498c2701a6010c9bc82bf041e1da439893a72772118461e53b980860afc93853b78ed24ed63e38392a76700546b8c0230155309e41580d326f232740498d71184e1184026805f079235b29d5c2cb27554ec6663845f275f034c0498c1719624eb602683c900bd4eae107846301e245329d3c04d00b937161b783690bfe09da691c6050c6120ae1b6836b25da0a8c021882b1a2f345c41c4c4d86d60dbc691482b86da0dac97682a30086083c3b487c70e620b3c9c6860322424eac9d38dc5189a20ac6154dc5879237144158d84a74f0db48909379274e0f246d9cdb308be37129d5c36d22424de40498391274e4ea60268062a74f30f422f8c4ca74b117c6b84c2187fa30829d1c36b06de168c69153a1848e083268fd1670b6d207e2db8d1f103d000e1858002a73f00dc01e8c1298df317c68e8c6e8e3f1c7c1ec539d8c1e47aa9cdc2c105963272937c20f24de0e3a9ccc3bf079236529cbc043006e306a9cac6830b214e4e160820e80bf00dc02f83909a2b00dc68a53918e6245b29c7c5350a7e17229c6c36b06da4e2e07d82a0a71300dc8b653878b42463a9c2c47708e634149c0c6b719f14d8668a8390a5674acc1074d278f8e0e42691c0750469324e649820c9a3f1dac1064d1d86d60dbc68cc5ad010208d268ac7c90e66018a689c59b07b1332e38c8761041d28de2628a36992745cc0314c5da2e60832610c5a12311024e66580430abe317468f8d231926024c151938108ca11642388d1d1a32349c16a860f1a264dac9b08d1504221da43e3838f077e30829c0cccb0086157c04982a324e349c41c94d178ed6083a62ecccb01260a8c62e8d170abe010c10887690f8e4e029c1c5b7103e1dac1055381871e0f24610537f899e4622691c10b26ed342e037859b07b53176665936118ba344c685823b0d7a348a9bec767104218aa9bdc10b028931766659369251231729bcc36b06da1dde083861b0541000e001800504021ddc14353619996091411b9360a6ef07540e38144a6d30dac1b79370a6c3348c685928986d60dbc9445225822a48943174d11832e0d72687c6110535024e6878cca80d701ac0494d0fa6c2343c9b482a71a214dd630792bea6e70664886537180ea08b29b7c03f26bd4db61b7836904ed4da6021855f041e1d843c48d1126c2343c1b4936326d2349c3418563160e190c301860f1a3203d414282ff15e6116468f86bb0d6e344c691824514b14da62af8043041e1da43e39363184234449b483c91a2d4dae24291f2a6d3010c2af8391268e117c024804f1a3234549b3c485079e4d962b883b4a6c707540e3814ca6c30dac1b6829b053245e4976861101d234646498d2708c60b2c01f855d26bf4534107535d90421d9a62ecd23048e31729adc60f23f54d66382925d83ca49729abcbb5174e10ac4e2529d8c324a729aacf4d21560b2c7de42938526042430782dca6a707cc09a85230dc2126a9a8c647094a19b29a7c1cb09cd104605e8410a69b04d40a3534b80f601c42025349813e07a40d25347806a1574160934580c64d0e8b9820ea683013401b8063234a0e3299fc16b0d3a138a99ec0bf018200b295dc70b2575486690c82568f7b07e43de533b83da148a99cc1f722894cde326812d05dd4cd63d28816a667157c1c85331a65600b28c2c075040a4612997c13f09394cb63238670a657041408081dca653) (ReplayFast.packedGroup 6 0x1a740b5832c9063156c41888370f121f1c003839098a70d448f84c4d8e1245aa61ed32b23d5309e0e09242984b1c4491d4c1b80a2085a1bdc24706f5304e11c8e32980f301c15a82b71bf9301e6ff82cb1c252d662b883b29657151c1194b25862e477a590c31704652c7634884de963713145e24adf8b46172256ec65b0aa129962d083f293ff16b41fa49eb86a60a7a37dc2b51e810f66036859707b1199e34986c08a6304d424b452f8dd21b841afc6410d810a1e32f932e843f01b42cb913707b1080607a82ad050e0d7c108411585a64bfa006c0451ae2049a005cc6500160a9c633400b801631ac35d8c8305aa157c0218093001a31bc08a8c7b0c1e08042328c8126d6319c63682e50ad6014410782190ede1d8a100c36b06da2b94575827f043d045622c80f5043d003664186ef039e0f4c272935b18f6116408a400b8cce010c2af82110ec244e43c4820118de1f2c3b6809318ce0b9400582850a6214bc3018609043231ec00486fa8017024c006800b01ea086463d852d0c1e1bee8fd84c307b50806049830b0df60802141c60f0503133c8fd420185060a04298800d040120ce2af8043041d20ae38183770ad219c21afc7890ec10c361af8005022e024c021855f061a319462982b301de20ac633421f81260dac1b6836f15ca2bac10f8ab290570b9410787610eda1e24142852f04320134609430d90560c3464c847308ee357c35d8d62861b20ac2af804310660c34239847108b211946638cb7197a158c30786830c860a8c35c874b19850c3641588330662024c1b5836d06d227fc230846d08ee2b746f38dcf1bba158c30786830c860d6c35c8d751bc60b9411d8a6514ce27ac537830d03c61c0c95b4add833a1aec1b5836905ba0d724ffccbf0d7627fc663846b197a117c65b855f0086024c1078add0ec214b42b3856b0f96329c1e78485075e0ed4206801d0896130c2678cab00de0f7256ec55f0086024c0ff8607056a117c1078cb70ec214cc2c9859b061e32aa566c1e3256d20ce9b48c9508e611dc6a286bb1a9920ae9b48833192a4da44158d2c9067157c0218833159a32646b182cb041e1da46938c250792356a566c83313fe2a9241cc3fd0bfe461a10fc21f10712a962af804324e127fe15a82b3198d20e62af804303fe084c66548338f421ae46618d611057157c02182b3041e03bc8a647d78abe010c10647a184761e2e2af80430e4a0e4a394d3b704210d7e002811706be31ac39493691a6d1ca665087291b22010c2af8d5505661d2e107876510361d1611d85ba8e533284021855f1aaa03bc159820f0ec21da43e38c2b274634dc04981ff009a1c640378d810b421ca41c883c91b091ca623084731b120c3c6c6435f800a045c0e381cf06be31940cf82ad05ae024c3a586fb85ca319a334c0ef0225199e11b824518be4a24643435f800a045c1af462b85ca0c121afc2d706d60d7c3158c99055a2bac18586668c570dac1b482c515d62bcc19a8a5e86bf0d7c64c84771ac611cc6af82c50abe010c1078765103618ac11b86b71ac216ee2cc85ba8c574da4696435f81260dac1b68369055a18ac333847708e619a4172835e8cd31bec2af80430cd235dc1228597247a084237dd3a31a9a1adc6a246699a6234746b54667a6d23252315c2ad06d608dc1858a568ad31eec4234005822e001466c430f87f64dfa12ac70304ad04562628b0c800b315c002811519aa024c172836b06da0da412a8cdd0ad20b5c16c830f0c7a33c45908b2b08b20cdc67c8199142515a6152809305ca0dac1b6836906bf2b7456f833514a90c3e66e8cd506d60db416b82d90c7a2c84394830b2746333a12ac25505460c3c16a863d0df50c3e151811519aa024c1728d050ab6181c31588390f420c1212ac25519e20dac1b4830f19f206741ae430f88e63234022874484ab117c22c8d050d7633e208accd501260b9408a8255054a0aac1548cdd1a0a323439486bb19e2116467c42558cc61bec08a8cff0aae335404982e5180e1e2c682860708e219a43338cf90332306c9cb804d26d2333c2cc825500c60f24675425581260b940ff872b0e5e1db43c485330f3a08541428569060603cc141809304aa0d7c1b6830d061e087440a89eb03c606fa3c5ccff0e5233c430480f508b20a1467c878b1036155c35d8cdd26d2333c2cc823f0b751d2e1b5836d06d22b7456f833713fd1ca602286ef0dce1ca436282d50e8b065c89747298c1e03f422780450332049c16a8cdd09fa0dac1b68369141a2c9419b8b1a8df7335404982e506d60db4646846108ee11cc6788d0519f2183c35d8cdd05ae2b74321830b0a6e31346674115822a4e14646411599aa011408a8d0508be11c46788cf9033244bc35e82d8822b024c172811519e211649c04115808a4e8c66781d50dde0dac0ec81cf06da0e1c07e860f089e1adc35c8cf909ca33742328077061633dc46f936b00ae00b2002ccd501260b9462b80050aae156c67f8d052746333c08a830b0d72337208ac36b06da2c72002ccd518ae0454646800506d60da415182a51a223372002c6fb000a002c6758c1b07924d8237dcc8d01260b9437d809305ca181c1428789106218c237dcd0506d60db41b48ae5164e2c7416a812119ba0cdc507411599aa03bc02082a9022a1d243e28392887f1ca43e442358a5e))) (q (q (ReplayFast.packedGroup 6 0x5166039807103b9515e08183190531515602983b2a7fb191c1cb93fd0905514e2d38230a8a309ec972544f80fa0772a1bd129286e00b2a26c12123f9512e0c280aaa893004400d80aa852f00ac01482970bad511e00d83b28f1f169c11742cd82aa189c08882cd0f1e05e2a22c6eb0dc61b041ff86c2a88718e430e544186824beaa1fc8ab11521542a1ec13323d150ee0a2811b02464cf2a1cc6fb180e0f0c79f543782360512a1ac4430c39295e2a085470bcd0bde08a82f693db27b44f4833714ad27b61a0833313d950be0af942ea7c7059c118475ba7c61d6aa16d42d05ed50ce2e286bea86315242f3542f8dd60d3c9949429033d50b60e5832ea857081c17a54298b4e3582a13c6eb0dc60d6c36048178ffa205aa12c56d0b21508e2ce85c8a84302f48be51b58bc246d2209c4290825507e09a84b723d1507624c8495027a0ecaa0dc38707061252a0cc207070e186c2a848c1917e23042a848bb917222ec2a853c185fe4f02146c28d05e9505e345815909991b3655884a5155519de21480b7082519ce33b86cd0ce5505627e84e4a80b126ca028494a82701e41185411a3d6139aa07c4e703961272209c12d072e1934209540d8a024912643c50f190d502e011801d01a150260cd86faa80f07e495d53d5825a1202743ce831d260ad47434c8786ca321a37dc6fb1fca3c4c15b8fae980f301c9ea47dd869a0d5c14f44138fba104aa02c139089d500e1448c52a80301849ffc72d0e393f6627284df02ca47aa79fcf3f1fb10bbe3c982eea7fb06e42095343a68601729fdc04307254fa69f48e6ea7f3109c5c053f7873e179a9fac10303b94fce062807300ee49c49e8841ea7e31db460d413f827e0be29f7c83f0cd9305e60b8760a7db26a4585c42916154fae03a8e2ea0a7117c82953e580864f929f4c3bf21c1306e2b58c1a932310b42138990a7cf390c1df9094a09f413c1df8e2e996f040c65b53e58e4a4eba603cc071c1a0acc71d4183862e0b720c0c1810356060a1afc6eb0dc60d7a4d5c2cb13554f8e3c99396935711dc394499d93560bf44ce53e197ee2e1c17f8b3aa7bf38541e48fbc9fb33f6478882b71f554f7627e86bea7b74f6c1e383cb1c354f6e70f83c91fbd4f660b5832ea7af469403353d5980e388a9e9d3d306ed4f369e68e1aa7a715a433a53d180aa12341da4cb786320a7a3c7c78f0ea52a1e0088cb694df3f941558fae94cf299c53782fb150d4f2e9e58e14a79f388c1df8fd8a79b0efc7e9405f809e017a9e5c3bf1f754f2618e823294cf0bf41808a66a78f03ec14e53c5833a02a29e1c02301454f063248674a77f0fec8c753bd907e209a9ddc075014d00360cc800ca75703fc14e53a1865a4ca40b380aa98bb00d462e514f885a453a9c1c559270508063048200987b31b461e52318b4a48c2005c1170015495634e9254a6bf11ac9d54c4d8ada4d7a394c55f0e5100ee01d93a086f70dac62641fd83fa0dea9dbc03d07254ed62ab9142a2fb109c8be44cb89d6132a9d7c55f275d4ec609d82f8a6a70d0c919532789624d4a27fc4ff264d490627e9240a50707cc941527d89fe49f2429c0c510a544ee386913aa24f145c89353af80860e3a9d6c15f065d4eae2ad83cb07214e9e07b8126a7470f8c064841ea5d7197c975539b8ada15bc37e462b854e18aa9cbc64905d94d5e9b09356a71b058427141ed83da14829c2c2bf0586388a9c0c5430a7616429bfc055076139861e483bb1cc14de60e581c303414d869b08429085a2f9a9b0c9d7084e27929afc59d0ac215429a2c57307654cbe02981dca56f27342148bbea56727342168bd4a5374a6c7a282ad1e2d4a6e16282af1f6141ee0f480c103b908867178df51cde088470d46fb8df60acc16590828df71bec7b64f3f9e7e0ad41598f609e7f3cfc165907a98bb317402e5293a53a0a7a938c51b018a0772921c51117f947de56d80b513cd0b3613d82cca37b16b404085090a020fd28dac5dd0aa146a627b83df25c2467629281c1038a13948b5c6eb0ee5453605b842b0ba2104a89bc1f90e2e148a897c07f09ae0fd2394c0430e51379e03a82329bc71b8c37586be9bbb1a4c14483510656072c1794dd983d60e026ebc1e32525374e16582b719ad373e0cb92049b8b12fc3214daf806645b26c8c3530d8536360cb92d88e8f1cb43a34d89807e03c49af4d818f8635de40d85b49aeb117c6cc4d71821647fa6b5c76d0e55358e02192b29ac301d41184d579ac20a9c15c8d569ac3359c1568d529637116458d4d5f806a01349a24d558a2e146c03b83f698c7318c6618c729a9b013468acd152345352e6d784c51bad3516302862e906b013441a4d37848e08e46a54d31881e0e72696c5a304651cde39b838e9a4f03ec14f4d1d8a2a145c682c4eb17a133e601d821099ef184407d82d3053d33c62af820a873b01442b5839c99cb146428b844b23ee00742a091b099bb1fc43ad4ccb8a8e1142661c5170a3632fe04085ad07ed32f6308829e996f006c0514cab8a32145c6334ca7862e0d72650c0bd2535327625487f70f81175605e85d5233932665ef842b13bd325638285d103ca10ac646cc8104ad321e345933525dd320e02691a6990346f43db4c7b8e6645b2637c5190a2e31aa636c60f23ed31ae07e844a98cf0e1c8d44c658e16317e283933a906f) (ReplayFast.packedGroup 6 0x4bc09a912927f20ee41e782070a9e4fd48f58e0b27421d3402194708e9b47bc70e8dfd01e2155c3a65471a87651163b487c7275d50ee2ac820e9c17231c8f794312876382c2398e7ca87700d403354318e661f249d7542f8de2130424e942f09fa136c200542fa3f605b42a39444a7eb0b5c35d82dca61f4c3c51253f39c5608ec70a53a18aae00dc8d1945f0f92013c026876b041e3e227e7c04f009a406a5a2c3371205285e50b8a1f14fa0cf45a2431386262b66133835b08fe509c0f48fcf0242524c0e9813327e90c4e139826704de11fc37586e30de22b6431e86870d821afc2b6858f06620d4427481ef097a492c18991ab14e750c4a3e8a72862707bca58812f02820b741508a5716f61be451c81e3062605545aa4c818e0a3204919504fa09e4fa411d93cc95b309cc13393f3286251f456c8a72a61f2d3419e8a829baf12d48ca4ad9a85e099c13993f303de295c137847f0dd61b8c04293a12962072c097813528761b1419891eb09c62b645bd4d05a8e2289256ccdd714722b64682930f2465375e56c8a3903c648cc95a8dd6a87752c409a812f0396295c37591eb0a16139c2d293bea85f099c13993f30dc6457ca314a7383de039ca5b943a942f285c1a1833714e5285e4f88335142d4e861a886eb28524e849fc812324014fce139826708fe1bac37193f30d7e190431c91ad28f252b48da53f384ce11fc9f9942f03de0314139826f0dd61b8c27491ad010a142ca5d80ab0046516c0398077026a107c2738395086647ac31c86c106622deca67849f0296042c51c81810ea21ecc91994cca99f28e4a66870524662b343da81550fe22d7ca578b64a99b30145b187032997055456654bba85e048c0a2814b0266127c9fa833116f628e45eb8b352973078ca48547f828a052c09a84c0a85f17741a8942f06be514c01393e2a85f1bac3718351106e142c36253f38bc2177406286e303ee149427c91ad2506457c8c4944928fd0c4e04280e527e60c4c0558279008a0b72189cacd02fe1b2c382874f06262d8a9fcc35106594fd637586e30d820b5c31c93f49a0b52e468294ba9baf375c0bf92db82ae2d823d4c7a90f0a328256ccbff16c62abc56c93f925b64c727e7d42f05a64c02773cee7209608e47e754c9866e0d0c53a549f8e06527c12b4b47867a2d1aa5ac6f90dee29ee995844a943b191c9e949f794f627dc19a8a1ca95b005c01280aaa7f32b645b18be7155e08746504f7188be3dc248bcb6f27f22e42463c8c7122d52ae2af8c82a8871bac3789442a83f1c1412b4b1f8abe4f9247dc15702aa2c7a412c7050be111fe23f827304ce09bc2ce85b10dd61b8c3789479296a49cc2e381ef11f615b42f380c527c646ac04283fd07fe025c04e841f072a52ac31e941f0d0e1b0c24f833115062afc5948b4d17160874096864d104952ae2ce856d0bce51941d1891d286d4f8e1a893e3288a081c8da544586a20a449f1482589061fbc3bd824e88ff11fc1ad88250a125132412c27308fe0d6c2ce85c90c820484170447fa95609cc133859d28f252d40f7847f0b1e15b42f380c5235a0ff41ff8097013a107c1e793f707464724a1b92410a9e11244bf896d12ca22644b984a309d610d487e447f8de21674133827328f252d447d81ef295616c437c86eb0dc6172c2b694650bce18f4a0f80c5235a1a1ca22808507fa127c1988351083e0e549e883b5028a49c400f810b059e0544626861d086611fc38294c10bda078c412877b295911fe5a08a4b17f6078c0bc812d0ea61fc423f54bda97a286c19a89f4a98f1c142f654c58c7a1a1aa61c3df083d530638285ed297f20bc9154a7b86860cdc53d54bd86860cdc53c48fb85f250ac47d94b6a9772a9c5ad8bef263a2b3aa5cca1b149227d498e89fca25708dc9f248fb812e027489548c7916625a4463877911f5523e0b681dca7c748549f191f0a6631be437b86f1225a4cc40ee84990ae604142f3948f005952de0e181d301cd52d613994b38b3a52a2a58c14528b6048c05554af8c8e11f2a56c9f5143627f410e824ea95709cc2ce9273295315842e454a787060f429fad3f5054152966028be9084e2edaa51c4b122894fde2b993f6a9430a742a691288107072c0e980832251527e2b4867280a3014410c44fb89f64912a30ca5728c2190a996c569265952761628f6ca9373d2483282b31f7152669fa802ca5af12d496b5497820e113aa4ac4f90d7d26fe1df8e4c93634f34160899da1c60efc738499b933626744df499b93620c0417f899a936326c45835493824247d2a48c64905fe4f4aa47c0cd225a52361d58056a917078c1a093d2a913005c01280a4a90f0e8c02b548583860be2a41c5992705503e37586f1281d52068558f4d059242329fac6f90dee03fc9fa547f876a107aa3ec5450a96179aa3cc38328f151ee308829ca8f30e14a189477818a107aa3ac70317214f4e38193d2a8e7030402b48359fe2157c41a50dd9c3e39e42ac93e4906b39e47f88835205139867308e6b077e4372a38cb8528df13ac5c6546d8ac65092a35c573075d518629a9460a8d3007c00d80112256015a598c3011661519e07d910ca8cb1584a1254638df21bac37b86e327365094a30c5370bcd517e2ab91a6a8bb4ad40bc53318df21bdc3788057093a0e1c99854318a8650c2a2dc6f90dee)) (q (ReplayFast.packedGroup 6 0x12141da9555803a47aaaa8c50f0a22117c30295512395554e2b08c4aaaa3215c21d554f8e360e6aaa6c07100ee1dcaaa5c5130a1e165c1ea47e58e661f92aa3c06d07ad34a60b984ee887b143c28880f1087920163e588049a0f013c1cd4c4f9a0e313caa38d28aa93144c9d787e3086110be289842e888318242205547809a55161e495438abe345297ac55f0792320a030c609050900c601880608eb71db497a4067896e019a076c42b161103ae07680eb01de1d6aaa0c78f1a321dcaa9fc6350c7646d2a9ec36d0caa1bf24ffc08113fd14860f985208b030d6c36345778b0215dc2a8553b802e009405355398cb6126a979c31f25e554de94e829aaa6b185c30986fc9fd3117c7f4553388e211dc78c442fa75e10bc3f1c7e30f8554c6306860b0df94cb60f28703265a095aa97c693065d4a160f09284aa5b15842c8446f88ce11bc0c0552b8ea21ecc1b946518ca2193c2a855298b46379a1aac71306a9549e2e8842b0be14ef69de93fca15b42b422f90b8aa4b0e7c42681d30845548e32a924a8b0b4c6413b457b8af616128c6d18d02f116162c29190aa431c1c35f551f873e4c7a36bc6d70be5352601283f48f2f08e46a440678ca6126a032c2fb0f2d0006033800100c913cea6884f2aa3b16841fb551b875e51aca8cc5750df9545e9cd8590a13b47440d049bf937e4272a8ac4a5104d544e38884bd0a45544608f811906de488c0ee815d24994fb69f6950f133e109c4d1550f885a10ac57c53eda7da2bf2a86c457215d542e02983b0aa13174c9fe550783ca0de29fec7010be5209e2e887010be6209c41687f127f9486690c80dcaa0b0794a4f55038a8a14f42c842938a9a0a4a9fec7df27f949260f2924901b10a4e2a78293005953dea7b841c9693183c2244a818a82164253bca811692297c1998a7696930cfc19a8aea95032a045a48af28a0b15a41ba41ed8a0a07b2a80d24901c153fe45488ab005953f62159358a9f7174433b54a1840e04bc09994a0a9f30ebca7bc3b500a61dca989c5a907dd0d561aa8dd883570cd410e87050ba606ac11181af036a4c4a0d5c78123361e943d88315035648aa208cca108221f7c3c354f58af2160c8c854f383e612f4a78c71122894966382925906e936262af84611b1153be04f883aa9db15b49ca54e78706539a9fcc69327f151d63809474a8cb17dca32535f806e4d7a01dc55900750a3632c828ca81b1a44a0654eb8cbe04fa27fc69909fd4c061a99300a2eb45d45db54e985ae1ae416e54e78ae61542a72c2412075538e1238f94a9c33b6481d82391f793b9ea5a8ee6a2eb45d45d654cba4a6532c77a82391fc547061fd91c0a96b5374a5a54df8b4a0fbaa64ca7f299227caa6ec249047e091474b54b5a96a3a7411d8ebea96b091ca5a54db80fa0c84081816c9063156c41854d98ada179aa6bd21f08da11547b954d5a3be100a888d11117a9534e27694d190121f0aa38c07f09b605b2762cec528e208f4751845f1d553b1612182371d8a117c766504584724112937c55f008649ba9ebcb75068628ca78acf1527ae3c7278ac45f08ee3c52a67c04100863c4aa66c55b008211dc9148632906320c431854b180ee0ff4055447f88fe52c2a62d4c52979532e9299058905f20bca0f54c7947e0cdc5ab548fa91e507aa62cf9504823a6a929d4c50476494aa62cea104823e6aa5ecfc31dba08e482054b5848209247cb46f7a96a1bda23fc47f1f3e090475254bb8482091c7cd54b58482091c70854b1a0be3bfc11c8ff0a61f52f4987482f905e531aa4cd48f2455525e2388392a91f20bc4124d1380de344a542c9f7150951e67728fcd04724122a38cfa508be3e7273bc47108b239daa31c1f506ae47b2a22d129242d50be22a8feca85301340278f88a84f3d5c22f8f4ea7ef51146784851806e2142248c49109cd4f8e23b846121654046808823b1ff938269f18e0908be38329f1c47708c239da9ebc4611fd9493e303863087b71efc3e583daa2eb128c5d84c5d809a3172895d2b10981437619b94caa19b0cdca484def83c65302609c35102d929ce1a18acc8def37bc11d8dec86271bdc18994b723d125fe6fc8c131c411d36026897e88ff08ec92743138dee0c4c37186f129890c4e069847f062649cc37b8097013a09bc133827301c60394a3c86eb0dc61d3436286bf05aa052a4bfc03522ea083a3a6d429010a13f41fd874d28fa20d6894814c8e9b177420f90dd077216249fb83a327c652d499893f50e9a20d4539896512da128c4bf4a738aae29ca82ec45508d639da539ca73118f468c01b93d6906b231c88282d5106a11547f5905d219a157c89548359fe2417c41a93a1846e4342882d3a108aa11ac88253a1a216117c87f5331840e526286ec56d0b2214f49988e1d876a01540a64a739c62387c11d90dc8e9b177499891b5296a510a37bc47f06261bac371826704e61d3431e94270d821afc1a884fd14e607bc37c86f7012e038c04e94791c3a046c0a0948e9c3b051416e82072251382ea5b849c95b3186ca4b474d84e6099c3a68a73a35a29ca3a6c26f15b207bc139826708fe0c4c93980d30df21bdc042809701c60274a1494790e9a046c0a081dd1c1616241e79473286e152ca3e93e3083e0f7c0b64e0b89825094a31942f0a7a0eac016474d85461bac0a2920128fe) (q (ReplayFast.packedGroup 6 0x2f8c2888bf9027e07f40e9953909361bc432b841d10a730d42a8480d827e20341e8413f8a26143c288813f174a30a45fc8be3184a121420e94770bb627845ff842d10a5309609f8ba50a26143c6148be312e614445fc897503fa1434638848b101a0ea45d98c250ee6076406289e1085a2ffc8c88ce69a77162c6004cb988be11dc65c4c258a1e2e94614813f0a222fe42898be318e220345d985db17fe10b44f08c25189e0c4c58a8627096e3002638c41d083e1bc462ac1d3093930a609f8c7118aa30a41e78d07883a107c37581cd09cd30a6638813f1a76107409f8c711a7632241c38ba503fa13f46148d069a770f3c62a4d078a2233cc6444c5598e204fc5d28d071a760e1c0fe8d69191213f462a8c29929a30a26b4c13f281a31c45d28d071a76176c2f08511090a4f445d883b517f600742168bcf13be13f420181ef062644340a24d3b8a221dcc20e81cd090a49045e74d0798e204fc6838773039a349634884e69a0f31c409f8ba51a0e07f42ed84b72849341e642851119e713f45e74cc1926e21f4216897a9913107420f86eb25a5321626f84e10dd64b7263ec16b24c931c62898ba5184a04fc6278c7109fa2efa638c513281a14445ef849f036248d425b8be90c4e2c2489d8b81298e524462cd4eb166d311e2878bee984b2e942878bef174a144c5ee81fd027e2e946128c47083a0e0c4b28c10988f176c37586f103fa04fc5d28c25188e25945d6896717e646d42168443178e276ca0784e70c3a03141d581c102d24cc404e91aa988f144c2878bdd12ca2fbc4b3839f1822503c614c443236930965d28c158a222fb25d2d4f309762e925e6c35707012e962588ba509f2143c2888bbd8a062f325d2c4b10a1e14445d28c5917992e9609f8ba525be46725d2c4b103fa144c2888ba51779304620e8773090a0ea40e683eb09cd2f86a07841c8d2b272c2168bc887d71a5434c8550827f2f8425881fd070a2f8409f83eb189e30546088513027e2efc2878bd1129a2f841f5838503fa313c2428443178e46d42388423190a03148db8c46982b144c5df850f17a225346088485088a110c5e38c1508ee11c40228cc098232f1c22f84711ba12f8609f8511179e0fac95e49d38a2614445de413f98fa0f7c288813f0a262f7c25d85130a2204fc63e83df07d6274c5ef81fd174b143464449d38a22144c5ef84b9184a2e944e9842d0b162f8209fcc7d07d607f4286813f095a12bc644413f827e31f41ef83e507d607f462785130a1a256c5f4868517ba31c46088c2908be3742614c385185131c62898c7d07be2f742388c4e985313642218c70827f12d40fe838518fa0f9428983df0962256c3f083eb189e2f743138b0922762e046798513174e256c3f0813f166e0bfc6b483c3185133ce24f85130362121499f91272496531ca488b3699cf1c2437e4c89a5761c2c34881c72866545a63ecc590962316425a850f18fa144c5f183eb070a07f45d98c8917fe50942c8842d0ae22784656c0c50845322628789730b8a1c24a7a86be98fb12dc62cc50f0a2249ec5fc43eb8a1e14441f58c5918fa140c5fc4c7d8a26144427b83df17bd31661f5850f0a22315427c8bcc98ab14445e74c3f8ae20eba617d4250b2217b62b8842287d712c41f58c4f0a1e12d45d98bef0792117c2f6850f17660f242878bb3077630ba606c6f1082a1272429c4b5176516f62588bee87d712c462c83eb189e07f462a84fd09aa133c1c2850d191211dc22f8cb9181a253461f8199008a029425a80d30b7a1c244294c3f98fa0e144a687e1195a30fc1cf8e0a987f2e741e48c3e995b46dc61f4c8989fa2f1a62cc4fd18b131c69cd85508b7b0e143f0912d093a15c420a85bd0b21214e2ed850d27361bf432b848b0aa2214c43e4c5598aa0f941f48c598a2613e45df4c4b8792312a62ac5130a1e12c45f18c3587c22f4260ec0fd09fa112a60cc80b09dd30568da841d084601dc066802c95bb16842a84857807a0c3c3e9838e87bb144c287806f0b360f72406c5130a1e14445fc839f17c51f8e38593388fc3195c56e47c1875e310c2f6c485187d13c6278880d0aa71dac01d442f80ee011405343d5854649ba187c5130a1e551a0fecc4f2aa614e429b85611a0e1efc3e487e30f961dac1ea8c4b183a552c0219551186a30fc267830f23f630540fe8c1887ab13a43e087e10f7e1f2c3b685370aa6144c01b885707aa552c21880d7085e3164679830f19cd10be06987bf0f96552c2a9803710ae14e429b93e524de08ec16585ed18fa10bc62a45ed8bda32b41878cb88bdb0f5c03b80751a7510be1408c7087af066496c43d58a6e1b6c289850f037a1b44aab9549085e035c64485ed07ae0f54411800900de14b48cd8223042e3492683c5532346312c60e804323711f8e3e2880b0fc6311c2388dac8fc71efc38d85390aa6144c288803710ae1f8c235847108ee377c6e88cc126d6341c6cf47e38aa61f14405850f2ab21f8c2768de48fc700dc3e2880b0f921dac3df87cb2a9636b43f18cfb198236ac06980d722e232146c780771b1955663e2880b1b5a33ec165926e9b5b143c276485788be0e4442b9558991337946448dad061e3752aacc50f0a22181421d55578ac234023f1c51308621f8c1c5555387720f241e383bb2aa6310c29c8535183a30bc0219551187e) (ReplayFast.packedGroup 6 0xcaa3e0c1f1070112462878491038a074c06287c115aa21348a284af0a4a140c5e9484d8a1e2784600884d176610b42c58bfe909b194c259884c95ab143c09f84910f822b545d28bb3073e071425a8c2926b64d325d2c7c109222b5409f84a70ac60764286813f0a1e03144f0842d17fe176ca9886630c3e1b640d886d10c8619b442387bb22762e3412b82ff167f53ac59f4ad589220714a5147c189220714a5187c092db095c2b4866e8f8325b42488ad509b22b5c20e83e9070a196c0ec850d027e54c43e04ad78dd2123c42944d983b2074c28686fd09b20e0c1d4813f129a158c1f544d9893a136420e4ad589220734920496d8922073492086f10922074c20d849d027e183c1c3849b096217742f087c1827e25349924491892212d44b687c1092204fc56a848509162b5c3b983df0d06127c5eb917b16aa14340d88691224e1bf451c836906da2dec8668b3495af04fc2ed946d096e124256ac13f08461a0c56b496d896212423e0c4910f8225b43b9841f0962177409f850f12e6158ca73496d870a1f04248813f15aa113c242802912da108a56ac49109622b5256ec5e10752108a56bc13f0bb651b256ac491096e127c09f861f0a1e06c46008ad506d20db45c68b3f05fe527a56ac13f0f82143c4b98135181a108c1d4849109160e1428686fd0b524c923e0c4910f8204fc30786110a1e14342588135181a54c41b6809318122cfc547c2e518151f062488773083e176c1cf813f0a7253b2248c13f09221f043788a8f0c1e475a547c6f1283604fc56a896d8ac646d23e0c491027e14343b984230f820e7c1d48ad50ac604fc4b683850a1e481c2a883e115ae147c99c8c5f0d76310c54780a929692b5e2878c4317652b56287844712e525b61c2813f12da147c56a85650b420fe45d24ad59bc211b422a8cc523f637524b6c13f0a1e25cc5d9896d078e37824b6c3850aca2b723e0d5310c1e2b52248c49110ea108c1d4839f0ee60fa41ef8385027e14344b687c10aa2184c56ac60b03aa12623e0c7c1181e25324b6c3850c1e133c2a8851f129921d62b1813e892304fc2b1813f10ea183c378941b0bba1784248855090eb1bc461a8c2889231bac43a81cb038645144a683df0922107a43ac5db0de221343e091a9188624da3e0c94d12a224a499c842d10d9110e43a887303ea184c37891b508861262309c3eb0dfa1dcc32b83e90aa107f637186e12a4907d62a08545075235a209fcad703ea04fc0fe8c4f0daa06dc28887c1184a36ac69d84211a0e0e1c6e5839f074225b456a83eb0c261dcc37185db17f6163c5fe862716260c4c6cf8bcf09fa48dc3618b5f06624ba455546138a2230943e08dcb073e25b41d08d07070e36ac0fe8c4f0a1a076420d8dd123e6184c6ef8b130c4e46cc9214ddf9ba2309406485110f82372c1cf896d1a0e0e1c1d180fd024600b26e8c7c1184a341c6d58dcb073e113462785110b1e2ff416e86271625372e09f83d10f81341e627813f03ea36ac69d8c251a0e313c09f81f51b5634ec6128c850f8214441cf8cf29b5730943e085111b563744612813f0a22372a6e8cc2503ea04fc0fe8511070e374461287c10a2236aa6e8cbed088625946b44dcb98522fb26d5c39f17d9367e288887d13be0e7c2218d689b3705940164c258a2607d409f8c4f17ba309469dc46b08be11c46e584cf1bbd3096289895d0f8204fc1e8857112b607f42888bdf03ea30942218cb98aa22ec45df4c258a26313c0fe813f03ea1f041e885710a222f7c1d38bdd12b625741f58cb909ce072c0b48165093200b43298be90c4e048c5844bb187ca13f42e084008f8304fc2898bb1174e35242b8851317622e9c2888bdf027e313c3e0941d0ca62fa42898ba717ba129c22f8dca8f8310cc1e383c90f812ec60fa813f03fa30941c38bb1088634ec49b91b51ad20ea42a883e90ee607349208b9c9ad346d420e842307d2074ca9c85509a930f1c1dd8d9a976304fc2888c43176130962888c25176234ee09f8c43878e0f246214ce78396074c8b584e6984b07d409f8c29184a1bc461ac6eb082a4d3c24c4c25826a04fc61481f509321ba44298773027e30a41d481fd093207d41f486e910a6194c1c18591245e25343f04853839a105c27341f5827e2b5c0fa8c3510a607140a641f595ae04fc0fa8c2490a72b5c287813f03ea14445fc851317c630a41d4897312ea07f43b98c350932195c4294c358a1e144409a8bf89853125c24a81d30de2108a612c50f0a222fe437891d6981f07cc2934377a56a0dda5d2cd490aa12b5e09f8616901b0e842f0842283eb04fc0fa86178e16111e0f9914483eb04fc0fe85130a1e14445fc8be3101a2ecc5d283ab0752123c56b81f503b2031406489e1085a2ffc2238015089e143c2868c0f2a6a1c3c60044478a1e25cc2888bf9070e14340168447101e15420fac50f17a2144c2878be315ae1dcc2888bf9174a0ea41d5880d176625cc1c3813f03fa0f841f194190aa2185c223802d03ea34ec607c50f17de14342538c0f0e1254d20fac50f17662ffc21689e1013a099c0fa4ad78a1e14445fc8ba5091e20342898be3027e07f437185db0d0e50920fac50f15ae144c5f186d5184e039c55692cf03ea0cbc5c681ab16c12e96287851317c614445fc8387027e2e9421186f1109d2e9628789730a26))))) (q (q (q (ReplayFast.packedGroup 6 0x19d2614c1e506860234a804c258c8e129433a4c17866e48ca60ac5db0756108a3e0c7130f81304605194ca981b08b40649540981711c49db4c0986d60da46884c018f721f7c21585d1016e49dc05b842b0f721edc3a0882901ba549c04285b1080d2fe613d906497c314649504bd3a53a0a825dec42b29310c460aa8310835f1814078922481c30c6415040db81b606bc07046d78e021ed43db883f10521b5c33a4ba583960caa56bc0b729f92b2619b923302aa4c42217c161281a14048c581a3034a0ff42174a81845a01e4a2749d383c249d24b6c4611ea921d69f19426907b2b6414347fd9222243c016406181ea01823f7c57d0b0e1542005c00b18ad1e4675482371d951b66201951d08151b561248e9a8c272b649ad82d88beb11542358efa8b6f43d422f90e88acf14fc29b85908a1b0814131428b85160bca01dc5591a3e00ea27fca6b14fe0bfc5504491892233f226cc81b0b6d1336341912a89233124248855f0086468c3e4873327523482248cdbf07923122222c55d1a2e348a221c4431e8e117c7a1444388ee118484243a58abe0f2c9f24399982e0832176c4eb25a907f627592fb24ae20420f5c4cd03771ff43f7413f86de178c37e40c5827e49ec09f81bb096203144e941bb8c2e04fa0dbc4f9229104fe062813f0a26143c2888be317be256c4ae81eb036e0e9c1e7813503fa12643058653257e0bb40dd812323a10bb628980c510ea06dc2888bdf03d60e941e7813503fa12644ad895d0fc2143c5f183eb09ce0f945df41fd8a22144c0628bdf027e21d40db81eb074a25744ad850f17c6183c65c41f589fa4b8a0ddc1691b3506de0f585110a2603145ef8ba71886122c24f81b710ea143c5f1813f0c3e1b640d881bb0da21a0c2b88be90b2219b49258271107a2cdc5c0879105fe52449cb8331298e09e442641eb8a2603140f58ba71a92144c062813f036e07d443a851117be12dc321913b17022fa424f850f17c6187c36c81b103761b44336883d0f2207f49e98331298e05ac8f8940304f20bb459b41fd818a144c2888bdf05fe31620fac5130a222f7c307860b256107ae06285130a222f7c25a83d0836f0314289850f17c614040628513177e06dc09f80c50a26143c5f1887512ba256c2888bdf0a1a102c0f58b570d3a0dac5d284ff0aa2196c35c86ab0dfa477492a41eb8a22144c0628bdf12b604fc2878be3174a21d44ae84ff0aa2196c0b086d50a1a1ae40d281c703d62e0435586910b8a1bf45f38aa323ba06ac56441b7818a144c287816f0daa06dc0d881bd010a07f404f8aa313ae07d42d884010732156411d824508862d5c8ef83151a8e34e43d581970e82325c06c8473079213cc8d144438a22144c5ef895d12b60264050912d0a1e2f8c27f850d0d3a4cfc2228bdd08860d4c6c7847319450e66288851317be256c2878be312ba13fc04c80a1225a14341cc869d267e11145ee844319f611cc647444386d6028404c94ef032e488ca0993288733144c551816f0a1e477c67d8cd1047e337c0cb8c8f08e6010427794d1239507d606281fd03ea144c55180a10132143c5f184ff02c225744ad851117be34041fe924509c248d42228b57046600b466891c5043a2b220fec513018a2efa0fac13f018a144c2878be3174a21d44ae895b09fe15440fa83fd281907d60628c4b0ace14442898bdf174e4ebc1d287bf1b421c6c1cc40c590ea124422186e11502506c0fe861312da17d437181f509b22b5c4a6855107d21dcc0628b3fa5662e7256bc70908851366221896d09b204fa547c42d13b52a063098511088604fc4b684d9179d12464b68443027e124426cc6ad25c1124622186130dc614445e78491090a108c0628709256612d45ce44918c2604fc22186e10dbe1b8c2fa896d0a222f3c4a6894f09b212441f483a9264925b6221870b0a1e14445fc8b3f0a1e110c540896d05fe1c345c6496d8c262a04221850f0e1a2e3409f861f0db206c4368896c9503110c38584430dce1b8c36f813f0a1e14348a58c008beb110c38585f5027e183c22186e10a1e14445fc91d70bea143c22186e10dc604fc307851117f22a0424845f58c26110c36f86e3027e183c26c83df0bea138c0e581cd08461b842888bcf09322a061cf86810e12214e29c8a808c271c2c22145f588861ab409f44d9883a214c3b9449198aa108a221c13f0922110c2fa84d90a721834307860b0c2631c41cf8c4719ce214c24c87730bb653b2309c13f09b2183c2fa84430922184c09a8c0c8c271844286953106da024c6048a8f167113662fa84430922184c5de8ad712ca21d48da8c1107d20f7c2a8865b09b22b7256bc13f0ac617d43098bbd08861244286896515ad2ef61c3838507062f8256bd1b503ea35a41f5855107d21dcc0ec8ad70df9184e2218491188d17d622184911829110e28884910886143c56a8bea888712c48a281c3038a17d422192790922143c27c8baa888745140e28add038e110c248813f0a1a10b45de91a9128e25145e485db0ac6184a5ded2790922143c2818bc48887124409f850f0a1a12c48a29339038607140e389d90ac6110a56ac4f924f1124656a84910a1e14445e984f917792f4e93c8ad4974b1834307938c95ab143c288849117f204fc679850f0a222fe43488ad507be2f3a56acfd90c1e3212426c16b0d3a) (ReplayFast.packedGroup 6 0x1b0a448d3ef0ffd21be17f8874902f028c2024815809e50023d4c3b927010bb69ff806284db09b44938ef9129d09d63238817102109b613a870b24f209d4923828713020564345895709d20bb44a988911b36250c13688c5115e0cf410e87a9062909b692382871122209c1368703066e21bc5d288ae85db09d4143894704ea0a1c923889104ea260417689568f5f433c77742ed850e1a2c287836305da1c041c18387210a2054323864911ca2522176c7af11560bb24c0c27512960a1e1c28503208509d64ba894f050e255c2e2815906120e14200840509d2347c284808504ea1c0c5a28acc84eb0e142e284010a1210140138019004209d40514813870a1424200428792fa253c4ba8dd506c6255c1c183870a1e1a2c6f08967127e204c40a86dd10461ebc3c28981222e23a4143896f086a442a88bc50f1baa24fc4ab8de1102a1fcc4b3853121fa25bc48a9380a2170bb468f889b12ba0e1479e840110fe16c4a9350fd886a4f524c0c54d0a7615242a18dbf1222232c43f91bb043a22ea4abc957130141e686d83c91cbd255e83c8956a19f117c77b50798a060e144ab90438806009c00c924724e6028a7adc34d23d938e6370924a9bc30e0c1c386470c923782498c0b7016a24c21edc53107b51f763ee91ec9b4317445de4b45968a226a4b8c46b08aa42ca4b5c36106ce209c46549618e0a17ca298c531093e0e0c4b083d1127125866d08966927f17442e9893192ba36fc4654531893e529c298492f869a1f02298c531125e1284252896a925f24bc25194f3127d14c624f853112de258424f94a71262129ca7989709a7711548674d1f913614244a7496ba9e625aa67dc6550d0d32e67e2904304723b7a298c383070e14c25d2c08d159924d60e886fc925b091c7e648f3848e3b6a471c3bb081e33cc3e983d891573be46f28503223521ae83582b52171207e01a8559103d0f6e1c18e6111560a8c93788ab070a3f6ca5388e310d60f6a469c28905ea0bcc3748ba487b7529c0138549070e3f9c7f783db098a08cc184893490d724ac1c183851fbe3f544358ff1009e103ca2f892d0842366c46948e3854649bc70f486b87063f541c28fdb07fe3f7c752840f01ae24b4a3b886a91a7034c7ad82769157529c469854d00560e141c388ab1fb63f9c65c88e3053a3ec413d893511e613147f78d3b1f9a33ec68f892e99f700ac00c8cfa9a77445c94d4cb9a94e22ac4698fbf21fa529c413802104e209bc83c886a927b065c05148aba94e22ac49c892b0e2a32e2455d4a711a622ac49e8d3b1b7e209c133892d067e21ac87e8ad70856174412392589a77529c8858e391a7641e4a1e886aa0f3034c7b1d18304ed3d6e8d789389a7715340158383053a34ec83c943122d934ee2a6802b053a238c4698385070e0ab4159827b126a449c69d8f631eb63dbc26286bb1ee9449e47188d304f623cc2a6802b053a445e01580192602049a71cce1f1c8e0e1c73994a711a615340158383054e38e414e829f050e0c244988935086a24ba885c0370086387a87ec2fb0602238ca91893ea19b155c8d150858ba617444628dbf12851b7e37486df0d0d41d62628d0a80a315ac02843db870a0e1c7f38fdb1fde387c8fc8f9f098a00dc1c6806f0b360f6a832cf7908c244027bbc6e90d813d1e2008f470809247e13880218042247a79ec927004e142404f86d8924f13f4493491187060e14a3b4021804249cc4884021904e09dc0158021004e00641c287fd0b8a101401080190056009c3fe8f3d1e8f14240514f3d8042006401580270ffa171479e4f45893e535a79ec3850801379609a8de49b370e0c1c28d9a9df313e44934c4f868a471a413c267104d312e6278c4a9c170d643e04de587060e1c2588496926b0e141c388f318fa24d26f0c8e9050e25ba472c28711c9377e25c91369bab2604380897c904f09944134c659fee3ecc1558fc0924f0e141c38b1c92470a2416c482784d2209c488486789763192413c867104e247a48cc12b0872120248ac383070e04d425a8496904f209c485c4bb294d209e6df8915124610ac48581f307061c2c2818523264e544c24f8919104e249a6e8c50303e6544a6e5c4b9198936fe2f28383070a033c2124daba1fa117c8844da1870e129c2508981192e25ba6cfc683257d366e2ed841c8d93033c3644d8f83ce04840d14cbd997a212c08191488307060c17046fba1563f9415c90c88563190c37d42af855e0b1c62542af855e3c741588f0a855f0abc1648fb69ad31ac435286fc9ac73db423090ee9a9301fc1fb41f783ee53c26a3c59d0b3e1bf2392c55f0e4934ee7bc8f17056a3d1269cc2c10572434a690c4fd2291347e7f384611e2d345e307844e9a2301e403d85ae87db03241f64d078c6a18ec2a8472580861c941c846678e1a199a680cd011eee11ac7bf4d0188da11dc88545f58bea3be422f8f0099fb08c411685ab065533ee0cd812699e700f41c74ce7a45218c266fc653093133461fe9386998b1c2c65cc5030a3d0fb61f687729947157c6b14c97826a194c25b8498991f133c56c4c8583e244fa638c5a909aa0fd262fc0810b5a08c262cd535089d315e26a931298ab183c267844e989f0ad416382cb1e79312e62582b3058a41d2625cf5d055a3d1a624c4bf0295311e22e8480988707cc88b4c358946)) (q (ReplayFast.packedGroup 6 0xdc41378527040e081490a850d004a005c42e8863014625ba293c95d238632340698207040a485401280171a3e028c29388a51dce171447a45279a3e22dc66e8c8d12ba2b540ab850f0a1a078405a8207040a48541b385270e4e06fc45f87b10f0e1eac451950706e6460436782e51005149e1038129118604b445a81f30962149a56ac0d3004a005c0518d9a916f3374069895d004a005c051870b1b1e366c56a88b69b37078428680b5040a0234a5a93029b1f1c2c1038205242a2b5447f48bf8a1a02d41b382070e4e06fc3d887872a0e1b3c3818223244222fc48349338e16153c014851f0a4a12e425781c1126647ac8a44d878e164a5268fc50d01a625fa66ec0d3040e081490a88ef0a1a009400b80a3114e25be10e896e991b2fe46468337067a229a646c207040a48545fc894311dd2fe68e1895c977b23bc0aa888c92bb22e44ae8207040a48542868b45843a24024aec95d117129ce286897f84a609da4aec207040a4854480820512ba0cf4103902f1ffe40dc172920f11cd25764bf8207040a48544c0833512ba518c4464981840a081c8178fff206e0b94907888892ff009400b80a312fe22644b7c207040a0cf48178ebf011a21944b7886104f644ec42f497f802e00940518207040a4854286825306e2250c7738ebf04ee171444c808d10d925f646f8609120d25d619982fb17f118261039220840303146c340038c12000c10048bf843a22fa4b7c20705ea0bcc37081c3070125ae445808d10c5259e0f891ec92bb25744b388a5068a222a4b3c339067622124aec8a1119e0cf44434955840e483a033c13500cd230e17988a290cf127c0a6450d90ce230c493895b04d225ec1328267123a21f44aa88b912ba0cc419a850d120125760f285d1040a2b5ca5d8bbc92af54bc1ae495590ce21f443388c3124e254e215895a929f3ebc7de82a91e25252e4328863066e216a4a4c207040a4eb24a3c973113213ac4b2438583ca1c141c249439286221419b88a492870cd41a1888a927f0794a0f4867a4f6219a286c207040a0c9c19481cd0dd6143227bc4f707ed24e6214842d12bd24c60f28da090cf230c13388c310ce54ec134886d124e25044948429125714f42a582050b92243ea6588ac90cf21b446188672912243c1348950921f223c2a780290a7a152c10280170bd21c2c49587010e0a255448784b91bbe07e44a284f90b9222b45e6844f011a11fc093846d08aa3a32495c88f1186249c4a0842b0ba202dc10288ad011a4a14a6e935904ca243a493c0cf0bca1432209c85d082622d20ddc1bb1021104e2a7853d0a96151445888a3082650fa464d1eb2719230e461927b1191247e13985c8922b411477049118d221b0a481c2071205242e2a7853d1b89240e09082d691ef081c79d82b51e1914ee0b5853a91d3081c10283512429232e2ef8262918b0064a22474d8abe0f243a6489b877e00dc172805127221dc243fc32b064e1a062d58d608cf719ec34086fc904f066403b925e904b11cc23090ae8aef487c7a290648a9b39841e583c7077a39722a4c0190d2e1a6c2bb454383c607844de453b840e081434e832e87b7078c0f08864870f1c146464385a29e507a1c1c55b072109b67df90b7047640f2015c21d04f640b2013d3f31c95008632690fc8033209c00c887f04e600844be4019904e00844be802701a6171400c4027904e253a010c26d104e008200cc02700320e147a34021929e0f6c21680d30bd2249c4ba802b070e325c4b7802106e20f6c1c18967086a09dc6df891512b909b61ed882704da231443f426d904e153429d85490a8622ec01083db00560e1c43f893f192e25bc13388cb04da16c44128911105a25743ef942084db099c013854904620f6c1c1904e80430084137889b04da209c43f489b923e209c4be426d923e0084413826f07b610b41364827a9e600aa136c021104e09b444d43db805623a41ed84bd127123a62c7802a918b0e0c1c2842728ee257244dc54d0a7615242a1890310fe232c45d897d13a64c2444d46f78dee25fa3cdc79b0ec5204e37586c28a63195417c43978e9e05e2143c34b1bb109b601580210e26209c01385490d260d341c081c104620cb2015c28712ae153429d85490a860e5c40989270056244479e826d12ce226c4ba8531118a055c0f187030b1a25f449f88e90b6222ec1a194c091d3153429d85490a860e1420288bb010a29ca46dc28905e523160f78f5b004109b6143826d120500ae143826d0056240a457c62706024cb2015c813005614240af83530d26153429d88af1b1e190c71c86c28a63226c27589748057204c4938397050e255c29888f712d6378443f889b12ea24c4462815703c2143c01588e921fa04b466e402b84da0a1c48188170042242c14389570a9a00ac29d8019070e190c09388db060221d2485c28704da377448148f7850e259a40bc1f11eb5204e143894e872f0e5c1399380872f0e5c143894f10264e0414385c5129d0e5e1438397129d1ea61a68276872f4e040138019070a171440b42879bca0e0c1c38287129223dc3d48943121624ac1cb90788f530a1c6cd87a9121624aa47bc947223223da48ac39721b523de1368385070e23dc63e894a91cb0eec1e48e64918b24544b746718c920bfc33848af82be153401583532602363c14e48ab8dd2) (q (ReplayFast.packedGroup 6 0xc5446e88d911aa4ae41ae92bb038254ba18ac41314e6104c0f488e906b60c544a0927b12b50c5601280170146104405e8029003e10a42ea84ad062a247493d87fc862b104405e842903ca0c52256c54f005200942a5890111e212b447a45d58a9e00a400f80250a96005c45c94ff115a12b666292bb0a06171425681c1080e47ac8a483f6862b07a4198850d062a0874365870319421e043d29287263a055444a8899113e13e4499441388220ac405e841304e2257a209c429082609c44bd441384e21c5c8af893a882321b493d887c862b07a4198850d043a17541bc42b1817a254c158927b10d90ac6215927b128107e62dd91351a1502f62868315017a07e412985e928fa07a4198854f00520ac41b48359069a1c3444c8893110a222c28a88c3043a2254208869109f20f4c37e913709be121c8f542b18a1a0ac405e431583f202f40f4850d10b621c443e835906a62274431885d043a06ac20886890d160f4c27d8878856317a44bf41f98a1a094c05e85e928fa009400f80d10e2a0ac4438887d10c621740aa85150a1a174c0f48331043a1044650870b07a61e048cd87a50f62208c18a8c170d961a2434588650be221e41b481f90b6213e426f86fd226e1afc24388be856302f438a88b1120a143405a85d3003e151415883b9076623e445c88ad0a0644dc24f8955264e104a47cc70d003e15141dc83b306d2078428680b504a617a4a3e85d30a9e02344e99291120223e439c87410a2a1f6c416917d27fa23f44838653095e1bf43489404920b143445389d311dd0ac60f0850d016a243c06e8739233646ec15888a7043a23ba158c16f03d20d5c199850d120a087448088f511e21b3c1584905920a22e2487c08d1172229c482d407115922c60f0850d016a07a419887052a0e444445888b9115a140c60042b18a9e081c29e8dcb05611c5605e85e903d2143412987a8817b243c4828715017a14340f483311172240444c808d0a76078494889730e76055c3a8894702fd2416482890f817a21f2482c715017a14344ad88b9113208740f0808d194249ac9484715920a09c438a4905817a07a4286889d12b60d4c48088b9043a104465083d30f0250343d2931d12e522760f483310a1a244c1a988ef114e08742088ca107a61e04a0687a52636246a38ac97b017b02f44409247113a07844af81e90a1a094c45e808d25221ce48cd8ca1043a1ea448240bda48e49ec1028025002e028c4878025002e1c540f4850d040e00a400f82050b621a9c2e286bd0a4a1ef40ef81c1065e22b44a0886d111e1ff447a80bd011a4c0a894c1e9040e5024945512786b207a24a9c95310f9446e0eb81db00ad446602a932ea22f05ac34e933f089a0caa888c08d24b9442e0b5928ca1fb410c0d050cf83ce48040cf50859fa20adc7d45079819a00b2832c0950136371a24ac49525d6195c14e504b9cf20f248794e29a03e0f2471450478a8a15c402b802ca08b01cca254d07a67e4efc63e480f8aa2203c2c845738ae654620ddc1bb0041006600c8d068fdf00643f743eb80320faa3f0c0190fc1410e00c92aca05f0064a7a457b803215ea328c0190ca13d1e00c95109e8b00649334f3d803254fa41ac01910693cc600c9330810700640414ef9803251a275fc019286d398600c91b4989b00646264e3980324cf26f2c0192499378600c91849bbf00648ee45d78032175a6eec019236506a600c81a89bab00648c84dc7803244a26e1c019225900b600c802c8aa300642a84dbf840e483c4704dbd92aa228a6dcc34d11bd36d6093814a9b4b0814a624935839e24d26d0c1e504ad25862e9896091c7155c47142af86620aba612c7011849366e95b8b9c9b2f032c02b4d8f8ac653b260ac0cd182935be25d8c4281c3040c0704d5d8d225052605c55b181534fe09891e8979b1c4c5e6428b826e0a2a68fc07525e50fb62ee83ec996703146594c39818a30e2676c0c51b7933760628d5c991b03146b74c77818a34fa61ec0c519d92fe60628c7695ab03146e14981818a36924b7c0c51b6925760628dc6929703146cb4943818a36e248fc01904a6143491142cd85fa0b32481d1111739239e180948a917f183c61e48b7819a521a45ac1e32881149e38193c08a0f155c2da43338a1a233c10e88a083d3149c923894d0a4e491c1028333040e143445b88b5043a40bc7ff81e90a121714953903705ea0b9447341e98a4e491c45f8527129a027c2938507222a22fc0f480e68a0f149c45b83330a1a153c014853d0a96081428385090a021724227896512060874773904708c2066479849038a4e141c45c48c382b24bda45bc207040a4854293924712010cce2938207040a485492388b506660cd448043338666149c923891c866709bc19948b58a4e491c45c4333916e230c19a8333116a2282461c8c3116e229c19c88b511a122de1038205242a230c47788b5116d230e13888bf8a4e4c2453948b7919e0cfc45248b59206149e45a8207040a4854293888b0a1a221410e8980916b081c10292150a4e2fe44a1888c8d9f00a400b81268a4f149c1038205242a14341298025002e1b3c45a885d1296028c77382770b8a21b245ac95d116a49cc45648b592ba49cca5686cf040e081490a853d0a9622d44778943123e3b9a45ac205296a143429e854b043a0cf448f904a8d9f) (ReplayFast.packedGroup 6 0xa428680b5017a07a41988025002e0d5c474835b014603640798885111608740bf95070f62466c3d18223263a1b4c44a928702a24904447417f83d20d6c381889f29e62262079c0f30a9e14f42a58545117649ec45640f3805207a41ab88e906b6009400b80a301b20c5405e80f305d61ee40bf815102ae23fc92088f485d707a419895070e062404a79890682ff023428681e90662094c3ab8179021625540a588df093e09dc2c59491120d03ce046802903d20d5c474835b004a005c05180d9062a143405a833106ce081c102821d02aa4c0c74b8ebb18c20ac42ac8757037e05fc0bc80f308e64dba06cc3150a1a02d41b38207040a03645de888d11de023410e82b118c23aec75681bf05d604a417988e0862b07940f0888c85d30b9c1758ffc8563143410e81e906621e1c3d5827b84461b4c9434159837e0ba481640d983d222841ab88a680530564103802904e2162c06c8dbf0602483c47640d985c60bf438b402982b209c40ac827b03d20cc4286802910ba229c05a81e506e61ed43dc883f0e82037406c854f0a7a152c2a2858b0b1a230445483cd0a4e36f2014c02903d20d4c2868029248e2d1418a841084f709ec0148159062a0ac41ed81e9040e4a2c894819b0ba90f6e04282051172532c06b8026856317fc0ac427b8052491c43e402982b20c5415180bd03d20cc410380250a960814138835d0a761a4c384952f02a2073413d86bf09d200a442d885d10ca0f6c1b987b90eae313c4394029804a081400b80a3062a104c44282b1110a0a8c0f4815904e20c541ae854b004a02f429d8205040e54bc0e6827b0052005c60881270bab035c6034413854607a40ac8271062a0d7434987090a96009405e853b040a081ca9781cd04f61afc2a7853d0a8a104c04688ad0a0622ea209c1e1054607a40ac8271062a0d7434987090a96009405e853b040a081ca9781cd04f61afc2748151002e028c198817f0ea21ecc1b988a70563104c65c427b8bb61714158424d9d363b7c15a8ece82b307a4539835903d209340ac8315004a005c051834d04f61754452896b0827104c74d427b840e08148388cb9114609ec45245d588220a8c2868207043a228c13d86cf20e23e9c256c2cb1e75110e34893dc849b0b8c0ac8443062a14342a782070a7a152c2a282050c12230420882f505e6087437481cb065e25f20acc44302b202f40f483310a1a153c103853d004a152c2a28205002e12b4171922105ea0bcc4c186e903960cbc4be88c1118609344bb953b24fa028a256c443062a14341038205095a1ea42ea88bd0be223aa3d4c50d0a9e081c29e854b0a8a081447688c10be309ec10e85f105823e4a2eac50d04a609dc25682a303d2009400b8359014609340f483590baa12f4367814a8bab153c29e854b0a8a22ea126c159062a07a4198850d043a17548dd85f10b621e04160824c8e2f23b417d8924895b1c5c28681e904a612b413b47a78ca61a1a38bc50d04a607a413b83590a1a094c13b844303d214f4012854b002e028c2ea85c9069a241c6e889008bab081c10285d505820aac74c87159f2609047da45d5862a17c42ea82390c4b09047fc45d5862a081c3128ed488870564103844306020bf46df8dbd0e2a0b0415582c31e1617544aa91271d320234444471588860bf41808dbf1b7a07a418a850d0be208744aa8db88c4b0c5415482a71e3a175475545f1840e081481a82a71f4917560f48025002e24f2221c5d50c4e110c45945d5862a110c2868253040e41c413b8207241e07a4451827b095b0d344524443862a07a41038025040a005c22190711f8a32e415980a3032e3d5a221c50d062a07a412982770822087401280170826449c0518e9b069a25aa209c315082207a41038025002e08e415a82cb1d9e24f447b4411840e081481693051f2905660f483310a1a0d9c10382051102174c20888830e02104c43c850f0886218417a82f30c8a1ba40e5832f10c61a2c0ac885d266a4a1a221c41310f2220420888830e0214342e981e90662094c3248c870f52218a209c411110614ec43183150a1a081c102920f10c20bf413d9071205a400c7d38625043a317471a4411862a0a8c01480170826104436f814b024e052c0f4854f0052079c0cd91951191104e43c841308221824430831503d20cc436f89490b1e218c43492ef0f4e1fc40f3919510e621dc250802088270a8c01480171b6a104625e887c862b0a8c2a7853d0c86162c0f486b90a1a094c18a827703d21aec012801706b2028c2054315862a54ec495431583d210442868253062a1aec13b82a303d200a400b83590f7a049c6248cc08823162c18ac2a30a9e14f432142b187ea1dca05ec0bd08220c541588413088609c448e444388864b2c4a084291251110e96584430852501c4894443a80e2422209c93912762484964897a862b104415880bd062a24e449d897b1632254218ac315017a104420992b912b610a42c689368827491c4a6431586e20c54151841103d2081c0128205002e0d74051952f0382104c44c92bb111d104e102820706e20a8c0f4835d2a5e0704012854b0a760fdc3848029002e104c4a685c5080e1aec09388b912ca02340888e8688270a8c0f4854f040e00a436792bb0a4a113c35d8945115a110c088808d1d260ad47414315856207a410382050826)))) (q (q (ReplayFast.packedGroup 6 0x176408a857f050a1ae42e0832b0aa218e413f8d5719c20e0453b428583b647fc27486ed0dca0a1436240bd817a2f7211ac45904690a1616a81db00ca13a42b186830c86151c2058d55080108d60ed8c6d08e6119465d8dcd0d0617641dc82348433075c0e4814c83b713a437686e50a32145c28d86bf04325474011844b03b611c422c8dda83b71b9437684e90d7e01942e282191986146c66881db0a2a07245ee8aa7050a02f415842859a8231e411c8cee84330a1417385150a2e146c10c84eb17c60ba4207845905d50ba62388db084330a1417381590a2a146428b82e9148e292421a82eb081e36c46d48c6f04310bae2388ddb19ca368a174c5150a3628fa173c2e71b6e31bc6e4821988ea0862173c45b1b910a160ac8515050a290437686e509d21b0c19880650b8a16c428a85170a362f745f78bf3098e13242e882e9081e0b9c92d8b8485cf145417385150dda1b9427486c3069a2d6c0328aa70b8a2fcc19892e904ca2b3a174c5b10dda1b9427486c30a2a01942e28bf30a362f742e883311bde2e1413789db017a45348c985ee85cf09bc4ed42858dda1b9427481590d860cc403285c50b62145428d828506ae29045ee8bf3170a17446f7428582b236c413f828518e6076c28a81c914822a9c04682b181ce276a142cce905960ad465794671ab109fe28a8b0e82b305648ff421988e233220bfc4a517d9056628a827f0a2e2fbc28d8bdd18de05640cb82190662019427486ed0dca0d4c1ac8b5b170a1a2c0bf86bf0b6217145f981ab12622b3c13389da82ff1ae40bf427f88b205640cb8c6f00ca13a42388ddb0d72102a10cc15904320d6c142421984fe0564198806509d21bb437285150392074428d81a1010a027c4c98aa304320d645418ad7155e171435f8c6d08e632ea142c15903ae14543798c6f06b208645308a831ae60bec17c8a6c84ff145455342198a2a146428b8aab155a10d4553415980ca074427481c9034a1bb437286c507fa068c63785150a2e05646d38db7098a11645f7415982de07442748065269207240d18c6f034a1bb437286c507fa171410c85150a364d849ab823504fe11640ac427f80ca13a40e481d103461bb437281a50d8a4d242e2851b0a2a4d5c04c81e9079e446c6f2423598de373467a855f00860e3c1e787c91b3231ec620421989d2127c10c846502b31b9428a851b17e60564111c42b17b908666d38db719de157c0218465098a13cc1c9417f843205fc6618d371a060904669417f9a96091c0bf42199916316c63f823b098a318a0bfcce9098a33d2032c0650b1a145428d858b02ea145428c84c1187636ec1e5917482eb09cc6cd406582fe4c240ba851517aa2dec3828515153a146c5df85d10a2e2f4428c8bcf0de604846378bc7160610d419f8d8b06a62d54345806524962cd20bac4e903a207240ba81a102fd05d627486ed0dca145428c85170a3646840ba8219195e1afc5e884c5169232ea10cc4730a2a2f1a0bac5170a36468427486ed0dca14640ba86c302fe0d6c111821918ce08d4142827f1b620b2c67442859bb60b2c67a427f898a11745e242358a2e32bc58d8cba843308646648c91056a326a111c515160508666e98d65056634220fdc5470a7217220bac51709d214640e481d10aca1ae42e481a30a7e151c9d9944908a246c427481c903a2068c28b851b234207ec10c8ca91afe36640ba8a368433088c20782188447145428d8bbe843332d427481c903a2068c28a851717a228e426281751b1507ee0e884e90392068c28a8caf1b0605d451c41af802232c20bfc5151472145468e8bc682b3276c99d898682730dac28a870b0d2615ca079c4f9247503be782823920c503662e085c70ca102f62158bf2817718fc31b85508173064c8a3403f858606ba014c55f0086117c6734025892a04e424b4017805207a4198850d017a217c1ab88e906b62194431885b10ba078c0aa80170f561ee48bb9286802f143406c80b9017602f4014885f03d20d6c42d88e910c6055442e821d06ae21940f18025002e028c198820703f608143ab803f01e603bc13f895510c103ce05e81e90052217c42e886d06ae14344748863043a094c10382051f2609dc12385c5206503be0fd80bd03d200a442f885d06b6216c10282070662009400b80a306ae21940f1850d11d2218c10e815501b202ec05c803f011e1c8c3c687710e321d8443680ef02b2083c295828501e652f4172900081e700a405e885f03d20d5c286825301e5056601480bd10be07a41ab885d0a1a23a4431821d04a608147d180f38b8a09da077c2050b62091c7c08da505ca08d410c403f9d2e3aec0bc810b007e03bca7487191d961d84a1d40d9817a00a442f81e906b6216c474886302aa0d5c42e82b10a1a087443281e306ce081c10280d910c203cc7fd8d2f02b103ce2868367040a03cc17481be81e7081468682e51a65036605e802910be07a41ad885b11d2218c0aa835710ba0ac443281e30a1a0d9c103915b05e621dc0948511037d02f6014850d06ce07a41038025040a005c05a80bd11420364468834d06b20ccc4678887014605540f0808d05623aec63081bf1d7a04a417382f31199036606c87050e0623742c58b0681b30dc445081e90662081c10280d9110e0d74a97815103822e9446c84e924fd036692388d8817b) (ReplayFast.packedGroup 6 0x15424a4c6a3056125161198547054125062d482b0927b0acc837493b8b46154249cc31d03b924ce129850d06de1acc2e085c70bb21542495c6a70d660ac2475c8eb07920eec727492996460bf45b94925a05e1b12490c3c9215124760e281d310da051248dd08d079238f2249c0550925244e71583c92075243e513833d169d24260f3819e920f1a342a84905811a287a480c1410286077243fc07510fe08b247fcd250a1523f631e87070d8106560e681c5034506360ca818d03b923e64548f1291ef01d42d691df1a0e0fda47ac6eb1b1e1b0a478c2bf26dd23be0f387ea91db424c1658f489147228c86448eba1820efc72848e98ca2104a470c6ab0ba9237e24683b091bb295c62648d985863f4246ac5f1014d234634985c30ca20c2a467c0fb0059233607280e303b923266ea86be91831744640428f86d60a3c2f8802c917b26b44e382ff136d22ee17e8b289173299c52a8a5905fe2c1a453c8a7132522d6189841291670fac26f48b1857e0b0c7f948a9857e0b0c7f248a7952210a455148a596de0bfc59748a385963d62450c4c90539227e2138a3e913b2bec5848427162d137626e8898910b221444e8eed0472414244ec23b048e3b0244cc5a907ed22561f584e491270dac2a482b09117222c57d488f848a22361218efe91171294589488991120afc1538f4091133d341599068910f0acc15f906a910b3a7c7eb82411f31220e7d08ea704823fd2440c23b1f751b363668a9082c7059c0b1802c90fb1a1c327829c8927124c96648799c72039a43bc1c524d121ce1b6813303b921c641b8ad890db046c091891e90d3312c8428f0e90cf481c2d1840490cb1c2c281852290c7157c9fd4861923e098a030c2ab00c1217e907885da9d6113242dc51910a306140ee483ba556183c2598642901f194c25b86868ffb1ff422c84711ee51ff67b88f7c8f571a4c1a686c28f5301f40ee478d87e60fc42d484e28f0f2bd41a68aec8eeb1564105406580ca44622b9c0650ae51dc6032880e8cf7019433d471980ca54da38bc0651a8d1bf60328c588de701946b446ed80ca4502372c06515011b3e0328bd2827f019409f463f80ca29ea31bc065252518be03295168bfb01947a345f180ca51622ecc0652a69175603295308a770194a8d451b80ca54f228cc065274d145e032907a8a2b01949cd44f380ca39fa1bdc06506f51326032929c898f01946f0449780ca4caa24ac065253d1246032883a882701946ee437780ca452a185c0650bf90bde032917e81ef019407b42b180ca1bf20eec06503b905f60f1833706ee05f213fc1e3068254ac45a423583ce427210cc6510d0d080e7d882e51f19076e21092ce83af019488c83b2839315ac29940658392019417b926e8393075c0e4814d0406076c11a8c30840709fc1dc82190406019401a82f70a2a1464260866323fe076c637830b0aba083c3b38821056218bc1df8d74856318141df8d9884ff080c032849505ee0194651802908ee0bdc41987690e62157c01a8d5f22da346c6378ce5195100a630280288407019417b8413040609fc937420380ca31b417b85150de6076c341912b02b30ee4937406583ae07240a681d703924dec0328663183e0bdc24b81db0d06338c684815908be0efc4284065983e019424885150de6076c671804f1ae2324424b8c6f22560ee467784c71a12158c08a8cd7040603d415885570d6e340a158c03700ca12441588c5b0d6e340ca2f838f01a61efc38c806907ad131e01b82f708be156c1c187c51042348a158c0d7234d09fe1dc827f05623672262c4a31625125e67a8c6f1921125617b8d2b088b157c6af441383ae072443344118afe15421edc5410c850c5601a9333234a0c521e1c247163d0f061e58724862b00d49d442f785ee0f0c6be83151ace0b1c66d431585ee0f0c6be8cdb0596327c15186f30782354c0eb82f925da0c2417b83db1a6a0f046a983c31afa336c1658c9f01f6145c28c8c671ae60a8c03284910d7a4dcc6bc831518d10f6e17b83c31afa336c1658c9f0782354c15181d70de60c5c17c92ec878b008c11943c3a3fe0bdc1e08d5303ae1bcc17c912087830bdc1e082ad19b50f061e082f719b60ad403284910d760bdc6be43c185ee359a18ac45f0ee90c2e62883bf1b450bde1858ccd05ee0c2c1608d2a85ef075c3798563062a1a0c8ff82f707810c5637981d705f2075c0e483c102910c2e032849106160c5435d83c31a120b0c64843c3857e0b04664430b8de6075c17c81ff0546019424883c1061608640ed83c305820ae46b28da31b2603ec976856b0abe1af414e83171bd2180c6a785990476458a1e1c3c1061601942488c6f054633d46848cd7057a03ec976845f19c24dcc18483170d7a316c66987751a050f06032849122421aec6ab8cd7054a33821c0c2e500a10cce01a8444862b0c541998c9f05723292199c2bf058a359a18accdb19220aec670406185ca0182185c2ab054e3422175c2a724dd0ba62b883b685cf157c9dc42b1856231141e18dba85630f141e08c3a80070c2c001428599960fda13fc5190a3630fa11ac3bb077e30ea0edc5190a360f3c61f41d18aba0ad492741598c0a181c67a8cab19ad01960ed81d703920194341814c80cb075c0e4814d03b6158c11a85150a2e05644a380650dda1b940e481d123fe)) (q (ReplayFast.packedGroup 6 0x21a69fb8fc71f2e3e1c6e98fc8855f0abc4344e9d93fe10821d0c3a107c215420cfc1cb033d36c60b08d48950b064c0c581dc94ef1bc462049f7853e295c31b40ff81fe36c2487c9f7121e2a123fec7fd14ed3a5ea3d86111a6f040c07f8d3705353a364a083f49d0f2c7c7ef4e7f9bde4eba61ac70d1869393e52b85d4928316944a04e39899e112a076cb1701da269a719c413125607a2717ce2f18bd38c638386c2968b0db45a24c7198e20ac232fc53f0a6e151c433465d817631821dbc65d0cbe25341f083b69c5f4c7c2dc4bd5939a2efc2158bd49c5b18f43634e1f8846384637886eb0c3a39826f7d165073925f6202897d081513de27b840a9bd31164880489f945a227c5254b5788562d5a6f0ce61084537762b286ab0e2e17226edc3131255067e0e1819e91271c3c449433385820cca500c343222100fe231803e915f128c4574855838a21522fec1e70bf927b650089ec9ba70eec0374a01867e280261dc1d518753746216950891bb17dc46e47458ab21d12338c7030ce1373638093509b97109ca8a4da98d2e36a26e4c13329251eae38687aa81e71c2c0794d9780864cca413c3fb104d0d960988d96864b186419240eb86ca03aa166c33b05992e961a18ba48077091c01d41fd867607f2162c2c5058e3d5a637c46518dd13de27b840499cf3e7c6738fde8b5f09cc00b85ae98df11ac6374dc391524d52084c611021136fe5bd8a3916aa353c5eb4dbda3e6139a6ddc2f305f2081c4a64b31a8563d12494c92905f62cc26dccbd716060c045bd4db78bb212626dac0190d0d36c608181dc9b530a44194417f82fe2fd26d3c3c7077a42526d2c1e91c71368e57a8ae7160e52e450448f991f22dba514ca29176d36762a385ab1b3332c41584d759aea475a2d7c5d70b5d364e6e1848500ad362e53e8a930602296a6c1ca9314fa0bfc5344d7f826a12dc0a64d7da14e425c7df83bb163d196e32d82b08213183c08440ab808a04840554d7985ba0d441504d758dd2196a6b9c095013600b26b8c5d5257d35ae5538a91094e2ac261ac6910561049637586c4823b0474092802c86eb191c38183750ad230d2627c6e9189d35a65538ab109462aaa6b3c123023600b26b2c49f232a1b326acd54d18d1355e99f844d1861280e19e8a02866b0cd41a18a189a97352c4804325864a040c1504a01866a0d0c500400b80160c32014cee91dc600a474e4d55a8f2355476382371d49355611e82431f3d2f465e88bc709d628e26a9d05704723f826a7c70321b9352e6318c269a8f195c52a4d419dee08e482d4d3786d6077269ac4b7097e51aa681cd031c4134ce02285189a5f00d49a141479a56131c0a383b69a57015409a83b699c7338c7c7471f8e3e08ec1228ffe9a07340c7194d23a06e3ee411d90909a3b3474708823f1c2d347611d82451c591e467738791047a090c7d14d1b9dea3f8c12190c6911f3a944478ee49a1b3a841228ee09a13322c0ee4c7b98f620d201fc033007d341e151835c9a0708dc72c4ce18792338267fc3c9078e38c267ad3a120bd33be82c8237218d33a67cd823f1f95339e7c68fd500de3f6a2cdc09d005909f613e805080df166c037471f9f0208fc7c3406f80de103c38f8d3099cb410411b909099c7400411b901699c30134a2f4cdb9c5e08ec70d4ccf8b5608ba3cbc30d199e1e5c67f4ccf8482091c66746078c0e3f9266bc5ab05612236868888d1fe1334e7ef90f3048e3bc2668cdf11c2a091c7254ccd84863b72665c245048e3b5a664cfbd1db2091c85448df80ca237c0ee4cc39c3e091c6fb4cc1a97a330412094e299833a6c11d8ebc91e742dc4798fbe997704d4330431d863e32a41b5857319520c740eb4cb5a926307a658c56f0cc132be0f78c69242d32ae00d8b58995308bc116853f288d329638486c085bf175426482de9943186416c45c38b7e170c6ea8b4491f32edc59794b9145922a647c88a905823db264fc5f11b19326e4a682f499230f247044c8b80fa4f22643c3170536151c6f3448f891e0ac22d7c5af0aa131fe03e823298f701140a548f791ee100263cc09d012e2312639c55b0abe155c7fc49878ac61a8c317432f865e1a5c4c34c6f88da3df2636cf3f180e50e402f4c6982463afa514c8e71459284e18082fb1425282e5148a0305fa282a633c5610d661a9c3174c63808a4112630c6f10dc61a1a62dc6970d361fba62cc9211c9531462b8953894ab0dac15882f714a9313e2d787e09897412c1e583c71cdd31161e583c71c8531063748c40927324e4372431f8b560c7a620c5af129930ee07f88a098631a749ec4c1f8be202aa608c5c70b82253218fc31f045d2f8e2ec91ea97c30f8c3b94bd380ca0ed25dec5d50c8614d43304b7383b21b924afc6a912bd2d3e7ec8448968b25341584b2386260d7258ccfc51f4e0adc7864147896a051a540c065076124f67e1893d1ea9146e383851a804b45e40124a7b88e611dc7fb47fd88e61ff253bc7fd08ee4832539c59f14ab1a5c2a8465b97c2196c2a848bb91762e4a51bc9af05fe26f2149cdc70525289e23b8f00935b35ac03149878d3615424c1c1f10a3125fe1f5943492fb133c65f497b891613024bbc46108ee3bea4b9c49723d525ae749845f1d19257e35a82b092b711cc23b90bc92a711c47a949518ae60eca4a6c65d0cb2) (q (ReplayFast.packedGroup 6 0x312c9ed85298a52459c3ba4d778d9a41ec8ba4ce7880a164c1f088671ad6229c77890f3247e3f7a433d07b1aa22eb2228c03905be0cc4151858303ce071c2c682710c0217fc2fd8273002e17a4228849f205e13cc26094eb0cb6313c245859300ee028c01788f90b524fa49e6904f270516a66c08d8928761564283cd770ec911460f3827301522a1c01c82df054615e42c181c70b1a17fc2fd8017029636347fa8077076610042a6895f189e45d418fd26f19cd00e616f82690af2160c0f381c7038a07042c682710c0217fc2fd82730bd2317c18f8773065210146cd85a902862a7401c8351045e08b465485930a8e008c4338d7922d253ac274941108a22e7428393e9048e36fa433c40504e6005c2f486bb112a1bf45e885071de6091c87b45a986a232a42a68b9c86530d449b842df84d215e42c181e7038e07140e081df0b1a09c430085ff0bf609cc00b832902860b7c2a885a910ce1e4494b90ad093e15e42c18273002e3994260877109164c3c475486784e6005c2a885ff0bf6219c75e8a9c8b5315e42c18273002e071c2fd86010652050c16f855105ae079c0e0858d0b524a5c4b690ad0d9d398e9f49383279925b600a93c28b53079c1398a870af2160c00b81c70bf61804194814305be15442c9849f054609a40e2858d04e217fc2f493710d02317c8a388d305ee1dcc0178d9d12a2121c2d4896d114e360c283938327d125b62f4896d11d63864283824527d138666c082451b130eec1e48e629b030eec1e48e188a0f3f8c7898fdd08c2141a620cf591f963624861496d96de23e448dc343145916a613985e90b52229c8528f4d1b123ef22d4c5a918b24f7c122891a8b532eb46c0896c86530a8c13485790b06079c0e381c50386163413886010bfe17ec13980170652310462f87911ad641ac81682d9099215442d48ca4a05b052c13980170bd2175408a8551241e164c8168d82988317fc2fd82730ee610146cd8ebd1ad63bc48798fdf21ca12462cb923e8653052c08d86010bfe17ec13980171ffa124405480770652100486582d90d9e310492550cb8c0217fc2fd85d50d4216ba684cd9d04b63422860c135193e51fa7edc6f7110a00dc8b687330f924ebc7ed838ea1733674a098938a163028404c8dc6a15b53ac260509d8282424e2f892d8a12303ec31b4bd3876a2f4c00d816c9ccb29a450b8a93292229f272fce6508be39a41dd8e5e9ccb3994738492584e6005c492508b87963932844d24701513a3e62c93df048e3a3a50eca2b15122d9c5d08b9906862872702c3bb1c090c6e658831b09e53546937862508be3a8a68ec01d01a203fa66cccd9055a3542482c905136d340e68e8d0292b704f44ad4e658776399283dd07b2995328665090329d1f0f246f84a27944e3a3a283c5072395256e066948c92a7256c4a98f5699af4da466b8de6a10b110c65f507b87921bda479ce47214e23cc838c3c90f3541ae8478e47216e429c7df83c920c7091458f505f8d260d7282cc4051a8f09a462f4d1984e6005c68c8d47240d141e8ae850692db25b48585057806e010c70a4d23a4de3ef2666d26f1f8108fe666823f1a4536062ab8d81237140de6bc82e0814b17c40524db7a06e422c803908d00de42224b8c9712159314662885510fc236da828ce4d05963802825ccb109e541262ec8448a08b276c4ef84a313cd410682082c10556384a820ce3b054e388a81ad0d308be432a819c2d927160b82816cc4b27064f6a692c3b5187e014c1f08772903f166440f4a758a162f8c69244c5960e1314587479b963e3efa194c273002e0dac52a86e90b5e132419441fd931e2a644f98a9b152e297453a81e103f90c1e183879b041d4006519808d13953b561ff80a89aeb196c6ba868d0d2247ea763ced520d134e669c8ec69fff1a8c5decbbd05613ff642a814b1f9201d40f78c7a9ff7124c2124ff58bb609ccaa692d888f7437c23d90ea9fd73eec2114fdb8ab618927ebc19703d241927eac2051d9500ee2cc803a9f930814022807526d2371c2484fc786fe0c7c15843a7874e015a7ddc57117a53e963e98d129f3b0b3c6534ea39f3a3a8c1208fea845708ac1314fa3856214542f34fa19b3a08ba364c5e50d92033c98b4f9f8a2a15427ccc94d05f13e5ea7583af26fe15d417c4f8795be508c1314f718bca3dc27c0c247220d3b3e17a849305e533d67678cf5048a08ec8244ecf9d9e3fc27b8c0cf04c53dbe94b85509d4f08a47534f518522477a312ceab0c4a3e9211fc23f048a3e527a3c5a70b560dda75fc85d0eed33962359092999b33947e146d58daa3afc6668fc29e8b07341314f4181fe0a82665c32102d91b5675f8ccb0da93cee233950c8c67060c6f3462d8c6614ac3164eed858e4232443c8871ea13b9e12e94529dc740ec854823b1f793b5685582b51f793b3e7cf823f1f993b2e33c84129a7334e47e682bd1fe523b64768fb89d8f3efc84782c721713b0607f829e9d7f3b5c7dc824721213af668687911b36317c3b94ebb9cc2107219bca41170a0cdc5ad492da8ea301244ccf6f08b23dd2447c4d309b6100a26ac40b080a135444c488d911a24b44474ead858e5272451c8a31f953a9e48f88ca9a3727d40aa8a78925b09244964d0d9a36343412382491f95181e3038fae8f2352d43c84ea5a7ee3a7e7ee845f1fc9) (ReplayFast.packedGroup 6 0x9c42c6802f007200ec0e382df06f6050424f860109b2351c6278d9b0ee6108420e922709160bdc5b9437b838e00ec01c802f0b1a09c430085ff0bf609cc00b814d239221542c1857904d204cc61d8ebd19ce13ca16fc145240221dc9bb81351f76108c62841c7807600e4017858d05be0484138858d005e00e401d82df0bfe17ec13981c7093e050426094eb09b20dec1b781d906d6024c75e8c0d19520b3c6cd8d951ab635b444d8c3689b341ec3c8833111f10dee139801706f6305463483b780f21ea21bdc2731b36343413483510dc90b7e30085ff0bf609cc00b8145240244fc43b9377026a3eec2118d9b299636742c1857904d215447d085d50305071e2fd827326c6472442a91951f76153421191db22ea366c778403b807200bc2c682710bfe17ec13980a90076359416f81c728fe047c0a084c1014e53acaa685f11172229c6b642df829644740908197117241aa01dc03904e6350c0548085005e163413886010bfe17ec00b803b038e0dec08f8197028213049dd80a729d6006caa685f11b362d6408b904f05bd0dee017858d28fd0b7e11f907303bf1b3458341c784e600bc01c80a90b1a0eda01dc14b26c646547fe911d0242065c6b888a119ea443c2624039805e163413885ff007200ec0e385090815071e139801728fe04842f48099033231ec6f28401098230540e394eb114e22e48548fbd1c86207c81d403b8b1a00bc01c8d650bf617fc138860104e617a401d81df05be10141bd84c129d622e454893df18b2010c2ac85830af209a41068d190eca136448941df828a480489f887726ee04d445c8fbb0846229c84a8e43077e2a4201dc58d005e00e46b285fb0bfe09c43008273002e17a415181df0816101482c858306f651fc2608a910076141c817895f0b5e196a283c58d098253ac08d85fb0af2160c01c802f0c02141c3b8403b8bfe17ec13980170bd2076401d88a7084630543ba403b98ea33ac6e0803b1a791dd663483e316b11dc626082a30c0217fc2fd8273002e17a436782d90baa15443b885af8b260f8424587748a0f0504139801714aa125424581cd02ce015c634445192264f7ca418c5886f74d8c0a691c9232a23cc0998fbb0a9a360a0efc58d005e00e46b2827104e62a1c2bc81df28fe3fd40a084c1114e0ecc84994eb1ada30dc9cc8d8283bf052c9b1814d23923fd40eb81330a9a360c6be40398bfe1634017803928fe077c20584050336351c3c841df80721634017947f0bfe18040cb81991249071e7e4825b18bd00e601c85fb0bfe16340178271038e102c2028d4720f61e441ae837b0d7615e4a3f88491fb6124c1da848b0299071e01c85fb005e09c43008273002e071c0ef8145240244fc61d85830af21144279c32f06b911462ff879710cd071e017858d038d00e62c6802f00720ede090947e807300e424f858d04e217fc1db84051a8e41ec3c88331098253ac47c43b7807200bc2c685ff04e62a1c0e38579076e1144260947f21823fd41d99399209e0eec616445184e62a1c2ff947f1fea0ecc4758e19209d0fa648e8262876f16340178039010a0a8c13984c128fe04d4849831fa4de00120e3c273240a51fa01cc2a3005e16342ff8273002e052c9b191c9232a048c1348fbb106a31142a6917508fe01dc18f402f876e2a7430085790bf6160c139801703ce09c401c8ae106ba29542c683b707d2050c3498269038e07042ff802f065e13242a885af07c2229c228840b0d76370c53044518c0217fc2fd8d2487d30edc01c81e70b1a09c42ff827307d202a422884f311e50fa61db8271007215e42c1858d0bf609cc00b83e91ad6455c3cd43b78c0215e42fd858304e6005c0f3827100722b841ae8a5504d207142c685ff076e141c0548ce72996366c4bd84228a0f0edc24f86010af217ec2c18273002e079c138803915c20d7452a864504d216342ff802f1aea41ec2838afa9aeb079c138803915c20d7434985830af217ec2ff858d04d21804139801714aa0edc01781c703820cbc26485af1a4b0fec6b8920a945308ec799450794522dba017c143093e079c19881c504e617a462f8ca70ee61004202920f0d762a1c05c8d61076600bc2c988f9287216a40a793e9279a141c10743b783ce09c401c8ae106ba09a42bc8583038e07140e0858d0bfe09cc1db80a919ce41ec5ce4ce784e602a42ff85fb18be1dcc628cd9b189f36e466443b7829618042fd8273002e295434985ff1ae22124622832f099203ec2d7829d221a0edc83d8fda988b317c7fe840495c300e40e388678c0217fc2fd8273002e35c48178ca48d9b2b8417f8aee892b12547b744f394ba2a841808a7e88a31b34a7588b9188a2a221f4cd8b11721534a75924b1a4a253216fc27303bf25b488640398b06079c0e381c503be163413886010bfe17ec13980170bd20a8c16f803908a20fa424f8143205e0d442798867098253ac32d848b0b26108c6cd94cb1cc63992433c351093e0a8c13980170bd2102c20293f50d76323c26094eb0cb6122c2c983e110ce39943bac8a71cc51bf6a658a9c87d3114401c82df054615e42c181e7038e070c0e081df0b1a09c430085ff0bf609cc00b814b02360b3c16a920f065e40bc8b484f30dfa142c54e847f299635dc6cd8c5107d2313a37ec273002e17a422186fd19ce35d46bb847f1cca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x186607d861891b34fdc7de4619a78e186414c4495892a314489d885511b1314624a84bb096a0b8409080a903f647cc08d812322760a8c1dc8017230e158456f8c5119ce2f547528a9699cf08f466a8bd4866b0cd4a644cd5884209da574c46b285d24566a180a925520a821e2c3c5056123b674e8f70892b4b1c581896711da07ec8878d2701f64f1c2b08adf092a478c37081cb05f123b64b3887711b309dc2b08f8682070a7414d810323c5125656f9423271e07ec00b829f092a0734476423d847a236448a4a0393da2ba45018a5892231c2c27c891099a7023452e426184c2504a652c25f04ed288e15e8b0291db3e1c13b48d9848608dc761423d9d423e6c11e8fca85933e2c0288fd2858b2c7c7e242bd858a288c15e88d91e1d0af615e82bb1e390b1647682c51f8a0b2478646fb994a1bec15e82c11f9532a69fc82a0994b1bec7768fbc94e704ec45b4a4594e60cb2511c2bf05720b047ae4a0f941e291417f8a2298f739dc73a4b4b9c9a117c7224869963e21a247dc8fb02ae055417f8b4a98eb03fc14c4c7183b21be43b94c5989462f3a622cfcb1ca24324622901497fb1dcc20f85e107692c2e5fe8afa88bb117423a845b1ecd268e4d1950f1615314640989a99cc21dca4d1c9a3084e26a2627cf131fba118c7f2489588ba43ac2318f6888bb3db4877845d21f1058663581611129229e453911500ad31162ae8d5e987743c487a845b21d13056409842297fb2c5c21689a697c70dac14c4be18f163f2a5edcaa51fbd2e2665f8402970700b44098be096e715d49574b47a6fa082a540d27115011f9601a805c886310c41dd83c9185910c69cc8c36800300043f2843096871a7c355862e967b39ec22f8e72807700ec0164b2daa663c72453c1e9114e08d2593ca2b172e13ac5cd4af381ae231a572c46b1a75123e2ec848e95c70714a784ae18a3a31c2532c037008237f252ac6ab143b393c3214895a3e631ac2a0889493b3121422646f597b627645c1893117e112668eb86f5093125ee03d8a6492d710ac5c04813819241e2108c6e310250746021855d04224d740e846cf81fe1b3a455c6e1115524a68fc8fee924b129c2508bfc92273f9c22f8ff291f30e0c2ad9026832306440c481dc89a315bc379448fa3f6134424788d091e743c423890f491ab375436146198c324ca2451c8a311a923462ec91f2915f22bc46848d59fd23fda457c47108ca37a224cc13509321b8445748d19b5611ac22a9102917b26d44d789e10376277a45dd0eb08be43e2457c6e90de2196a453c1a502ba37920bfc17f22e922960829470914711c422c8fec868f0c241a347cf8f9e0142434c8691f95226e01e8ea09127292c4c4842b147d21c669b829c90df21c43bb486788e23f9240fc8a31d5a3f941648f128f5337948fa479b831e23523cbc2a5057233523bac5bf11a11dc6520808d13b50f162d58323078a1b3a366c3eb09cd002e2c5800a8b5f17ec44944518b5e114418082fb167918064528bb68bd325dc4b545af88a22c9c17e8b888b53046408f8189123e24022c1c58315f50cd619a8b471441164e00d8d2c8b072edc1808b6e8af327340468a388a0f2e1459c82ff17e913ce16f8b0715ea0bfc57344d9934e26f418089e688a32c1c57982ff15c9111e5418ab105fe29b21bdcdd50d810c6e03281dd03ae032401642df91760bec1808b42838f2cb45b382ff174100ee6e38056805f2534925400b86361804017927925964a0c2ff8273001600ec00681c704e2020c83d826a838f00bc9659283001600ec3008447248e21249b29279063600340a081f30bfe17ec1398271010609ac0e38ca706ba483c1b58d09217109ae52e8aa1131e2a6453f88af152d071e6868e1911d5020e5b38b9713822e845cc88af15ed00ee18d8601005e49e40f992cb250617ec139801726ee0514228803b248e13e4054804701064c4c1f7854706f500ee2fd93770c0200bc223928303e605140978be3227e002c61d8d71259648047dd831b093e09cc923803b09b250e45838af115c621bc580403b84d6470c1a68fa080170c6c017860124f207cc96592830bfe09cc00b82a32112071c08d913b09f2112c005902f007613cc65282cf241e13fc83d82de89e744ec16a82d30f22483c27f400b805e180493c84f922764a0c0f98447038e04840a082730bf60c6c84482a3093e4b2c2ff80170bd227fc2bc8269205e53e40058ca506a23e7411786e5241e164c9cf84f309b32d9c5d084d905fe2cb2005c5fb005e4a0c965860124f213e418d89ff04e6005c0f981c70af253e42c190890bfe048415185e90c720b4c2a8920f0b2636749cf800b23b613ce9cc85a9186d00ee660803a89b32d9c4e081e51439071e30085fb26ee44fc0a2812f038e1a842ea837a88a3480443b8fea86f74ddc89f904a863749ec01742f7a0a6416a16fcd83117a3544a6586f7154a4d0406b8e94838f18042fd82e105ba132418d82a08073371c8fa402f805e00e454e403b8bd21144544402f807600e4017858d04e217fc2fd8273038e0bdc26094eb05be41ec66081df9252077a16fc2730bf617fc2c6802f007200ec16f82f704e2071ca3f84c11a8e31441398017182a1dcc03c8de485ef4d8c8e48855232a3eec2a6842322ea366c66942df8b1a0dec856837b0b1a130413985fb0bfe) (ReplayFast.packedGroup 6 0x1bc25d84bd015a159ca0940ad83de01bc25d94b725060a1425e80e7018202fc90b91ab233209cc42995030ace31a46cf80ad28ca54b426892d0815b09cc06984f7154227bc3c6406f83de039c06180c1017e52dc90b919904e601bc102941304c2317c9838c690b561014376856704de12d45818bd7153a2dec180833f179e0dd45e3406f84e646640f791ab01ce030c0568645070e12d406080bf296e485c137857f00de0c4c634854f03d22554658892a80df12d42b081ef2356039c06091e7296e485c06180bf2332309c24f827314aa01bc35e81e910be253c4bd81fb11ea142a4a7c6bd03d2170401788e792d2253a42fc1e9148901be25a83b911ce217c4bd81fb16f62c0c6d58bd100de2f5a42fc49f096a1b646ab835d2292113442f910f129f280c6d148e791ce37046ab844d0db22f444a748e786ba08f437d8a608c8b158433e86850e2e15f426ac5e71c6502b613784d5096a12fc1dc81ef2356039c06094b7242e030c05f919904e6034c0568c690a9e07a44aa947d05aa32c44af84e18f1a102c45640ad83de15fc2c484b5097e0ee48d580e70182479ca5b9217018646646138273015a367c08a8e4f12ae1ab43c8840b153902b60f780e7017e52dc90b91ab184e034c6ba844d09c21e3454e840509fa07bc07380bf235602b41fb832d8a8e349a056c1ef01ce030c05f91ab2332309c24f827301a6142c202832d015a257c322878d1562298454188e713e91e3637b8c73118d1386205878d09c22f444a78bd716f62c0c037c30100dd253e45d8bc689ab09bc1c386850d0607bc8d580e70182479ca5b9217018602fc8cc8c2704e636fc4a78c6928fa1bb426a8a70929f35d407d894f053935d64ab8791221e29821c3c1ef01ce030c06080bf296e485c8d58c2704e61304429950304de31a46df92bf1aea456c4ab910f070d37064ab832691bb1584133857d11ba23a26bdd3a51af52eee5cb8bbb17922f0c6e58bca8c2b18544af4aa38492385a460c9f515062abc4608aa29b7f53aca9184c087b714d41ed4dbda27e480474b89569b6344fc900887112ad36ae3488fd89b53478c1504d9d83d237547184c5d888e3ee48038c5d1c79251603e80ff0642251252ac2730aca46b452a489d80fa0c845958ec0870f227411e83869b2b51bc5124d9384fe2ffa24ec7e1093936263c88aa093e30efc7af47e58fca27c41a08a7c9b074d942a64d81a3e2285a6bec097013a371a3f2c33f068a287a105c20b22e61f926bcc05d1af22a9470d4d799ce2386c15a8e3680bb00dc1c991a500b935de4638c06870f22e41c34d7590a64f1a4a7ca5711412226444894e910b22141de847e9adb08bc29f93d094e32a745ce89ef8dee0efc442433b94e20cec4f741d1856a0742665c95703d12a0657a8a6106862822531c2631ee251aa390c55b0e410a16613919915010416082828494b307ec6ad4a15942a280a142c07f09b60a12196c40509aa317c19649e986da21cc07f89e8949f08ec62e40038b32000a4f4c07d19951a6699f91df04661a6426f438794c627a452c8a4f0ba6078c1c34ca983f62b7c6544d6582e613d2550ca9915422a2454f8dcb15292cb611d8ecc804b4bac012400181ae000253dd26f14f6228c8f98b2c9ab74e3c3308ddc9aa34e3c0fd94230cc224aa4b5c9bd12d62e425f1cae724c22c4a450cbe311411e6e05480450f35336603880d096c7222478982a91f5d2d5e5ab8b62988b0b644244c3585d20f42436c1c503a621b40a44c1580f637825c4c4a3148d261e15e8d27221d170e1b685c2800708dc00149839b024f324b4d31505791e5e3cb8cd886970d2c8f0422b86d230d2063c0c70455199e1a6866684c3169c13044dd80fe1372467c207119d24ee102893a8767005c1398968828f051c1d942938a9e0a4a47ac3eb1b7922f60088d9290b3078442c45c38e12170a45bc6af130d21a637188f4851f081c147485b808a216a001c2ad00051dd61b489828b530dac3ba402992ce00a424a83fd07fe12d425d801704ee0f3c10883650b5225b44348d2d240a112c17087fd057a2c3a434c86104c6011443b45a9a16217f48fe402992ce00a21b7c2a3182900a601484950806168413b84bb0772005c1b788690b520f3c6a88211263e22dc16c8f5107d122de0768c451a46280c45c910b171116a600b8029092a100c2d085a890d300a424a84030b4209dc25d82a310d20f3c98f82bd1ab6443c65f9315064245e48a44869802e16a6099924b05e618546a8436f83ce447c1b781a5116e36c2299c5cd0b9e14ca1b7d1fd223e17f2014c3b9092a12ec25a827707f210842d484e906de005c2b0857f079e170435884fd0aa200bc014825d09920b6488780ed09e6348a014c421093e359415182e10c2636a4434823d017a224c7628029011a22f2434d30f10d135966ad80ed047a13cc46c4d5ba21e1bec8bc8d37017a4c8476286271a763ba22d4c27706de16a486748f391e62f6a05ec0bd13b535462b084109a8f17941d18b829a7b20843164d2da46a1a449718d2c82c3058429c91f29a77413411c8fd0982b0af49e3910e80df428c84c903f00de403a1d1c3a3182934de557899308562a8a5c4cb89047934969378fe09a3349bc7e54d09a0860692675c08d141128561a289ed06722852673c2f903a6098a628cee70561)) (q (ReplayFast.packedGroup 6 0x140f79201227e038c1338d6110fe151c438404980de00140248267065101260f7800500de01d4979913f1dce4da465380e700de0014102809318f238bc0f78145025e480405f936901c6034c133930d1ac231cc2a38d7728220122079c135242d024e037800500ea3b9c10280e303de051463c83cf0125039e3578bbc817f0ee4037800500ea3b9c9b4805d0cfa1a14376869319ad0176139856700b9024e09a8131025e4da403a937f27a2124c04981db11da15048ef91eb267e45ec57087070981024e9b480751ac24b3c29f814680bb099c6b0400580ba01bc0718005096212ec25e826f01260214968927b001a352c151831e80bb01bc0718005096212ec25e826f0126011493d805d0862352a049c2730ace540c429808503de0c3489f920118f232c47dd809303de05140979201227e021418680f3012e46246d8887103be36046db409384e607bc042830d24023eec0a2812f10a644fc6588097012502765998bcb05fe2dd204bd2d10e1640dc18986a10561024e89f8db110e24afc07388ea80bb4b4493d91c128922ff41d8404983de034c31f8b011c123c54794804d1a5d0016037804900ba0114a58814101c602140f780d3013a0a8c08d83130ee6025ca248c1f23ce024c00284310abe357c6118c2d186e374c61940978546099c071808504e6025c82380bf096e12fc32283af08620c7a05fc2a30ac209cc2c883b9096a0f3c18f9473195e153c0f489551962376a04ec0452962021469991331092024c604800518e2479c218926f29561e5c615405d8092158403781ef04e6051489f9201025e0174a74820718f232a202ec1ef028a04d40378049227e09bc042830d0ac2038c139805d295a07ec9c794231baa36c43768a59144501769008097013a31e4a508cca809307bc03780e30526017425b84bf0d0602fc1518141008a021402481510416025c49b8cae82a30124149805d097e15f42c381ef00de038c25b8683017e0a8c33e8085003e0c7c45a404980ba12fc25b8293028201bc02281ef009251240a88c1e809307bc03780e30526017425b84bf0d0602fc1518c7302820214069809705be0124a3981cf187e1be40028c71224a2a9469783fb18d631ea16fc2a318e6034c65793650a9e260c8f982df1a5e0f247e742df8546397c55241cf852601bc071805d097e15f42c381ef096e1a0c05f867d003e22d205fc0451a661dd442480bf02a34d94218405d84de0a4c0a0806f01c602140f780d300ba0ee41e781510ac60454a3981cf05460b540f48c69063e17c20e7c0851a66073c049800512ae2c7ca558d0282a301741dc8293028201bc02280e3010a07bc05f82a302a2082e18f8c1e82a307bc03780e3052601741dc80bf079e025c0a889551df231a20a8c29300de01741dc8141079e12d40f780e3017e046c0228097208e0a8c042827304ce0c7ca398caf0a96153c0f48cb112ca29ec4af83fb28ee179a08bd26f1c3502fe02280851a6644cc1b681cf06d600144ab896924dd0176149814100de011407181ef04e61304429805d0ac6367c16a82d30b22046c2b88add208e01cc04b85f1120610c46c08d8480bb0a4c1398dbf2a06050403780e3010a07bc63982df05460174a398caf012e17c4a2d954d0126001421889031abe30da02ec1ef00de038c1498dbf05be0504022805d2892307c05591e70df2553202ec4c1091612142b8829304e607bc03780e31b7e0b7c08d82a318e6099ca8188530ace042c042849f01a6025c63480490756179c1c382cf022e0a844808309106e05441928d49126a100437f84e900ba082ca528917113e02fc1a181e302f61d4c41f852714d9082e63982f709ba3a7c41982370ec2082c89c91cd1ccd13767e590c70476317202ec27301a6017448b889f154e0d0c05f405d954a017470d4387854607bc13982d906620e1c3f586e706d61bbc0028aa508861afc6d98d7b09d2529448b889f28ea23ec566438785b20cc4085827301a605440e7895f0802137449a86ff017e0e1c45188bb11820bdc11d847121f50e1e6398d7885bf011424f8d332266073c1b5895711cd0a4e137829280bf301c02f8f3e852707bc0a2812f240244fc0378387097e13dc2bf82df05260b5c3088da88527158c0f78145026a4ddc900913f05a20a4ca56832f1646375431c86af1b310a4e0f78145026a04c49bb9201227e025c04e829319620c4c357894885bf0e1c25f849f00de13dc0f7814501c604bc900913f257e36f4a3d91d5261e368c16f949a89ef13dc0f482e1057a31e458144f783de051409a812f26ee44fc071878d05ba081c63c84f70626185481b44f7889a13da3c6c1ef028a04d4900913f1b62255c2a7844d18f22f1c279887489ef1ff45e3438783de01bca3f86830cfa1a140f79377028a04d49008fbb28fe038c2c3857d070e13dc17082bd15f513de0f7947f26ee13dc0f78145026a480489f8afb1b62255c2a7844d18f22dec5978bad05f621d21c3c3870b3707a41bd4387a6ee0e1c27bc2dd040e22d21c3c98303de051409a920101a636c44ab854f089a31e45e38c911c123ca40a793e9149e0bda157c63d0b8e3672073c2af01cd0dd686a8e570aae231a142d03f1f8208ec85d40e7a42a280a061d05b04763f9205fc917113e078ca2e8378815b251c2cd8bd080df07bc13980e70186) (ReplayFast.packedGroup 6 0x1e5a46bc2a70f2d13462b0946509a2164243ecd411fc9195e32b897e8e1f3dc4a858a62827704ec17946198c32444c85e4619a226117c857441383321b1a092d2a7024a104a2d7c00b0a9300149b644e181fa4dca218c1991da90d2e2b2843116850c9e2618ad8804b00942264287864e0a1c0a5407980f21382193d2a903ce0a1c08f836b064e01d4113834b000a162c13b436b800a005c41a432782420464143815f000a005c0cd87c12a460dac19386ff023e079c0028017044e20d2193c15f0c320c9a1b5c70f0a920cac890887c84c31074130841e850f00141b58287002e316c376825d25510a1e3428287000a005c13b867d0b5d232612e94d88127024c80348c59c9a0ad471a48c19182091c1228eb09183405c1218eb6917f220411382890de21baca16427586c609d2297c52f129922d62a88ddf018d22b63898cfa84eb1a2c28782748a37145c28d489f83321c2244ac59f120d22060118013044e2182052c005028605040524879a2a60b0c69e87c490bb158c9ca483d8aba00d49c9483781ae4bd23cbd0051c7601347db954521051e361e593a88eeb094c62f4031809e0efc018474d879233ca384c1430e111cde002811912d91c26002909c8dff001413b46f98cb6039a377c5630d0106a6158867b258a06a2036c06d276a4a9494c437b83d21c1c2be858706f51b9e3708f768d031ab435085d51f3d19be381866e839f01340e74645a072220484d46158a7e14dc96288c88be3145c35f45e794be26945598b0d1622230c57545178d1e1a343f744f78de21be41088ddd02491386979826105611376705827689271574160937d041d01ae03592a50b75119e0e98ffa88bb47ac45744318e12158c34f85bf0bee23847cf4387a2f24cfc978437582ae45621b6c5e504ed0cee167920e86531b5c49f432593ea49ec4f9432385320a6c0118b2a863f25047d14313a5e63142186c03d0e6e4a62184c3bb27ed0b7e7428e9104763a0a149d4bf12c1082e38380d90b8236d20fbc55d168d07be2db8bda83bf49bc7df41d5a24642bc22a90b4824b1b8c09241498ac223a4a964101a3d647cc080814882ff05fc4929174839f00d46494191938e0234517418b90ba21ba0a8cb9f138210ac5ca40f388d6328a060cbaf16d62e8c49889c2817f1c2c28185c711a9027e48d8b6e812b117444a406f93da285419d8a0280bf12244b94005800a025408c812100be0754139809f03d202fc0378d7328e64d8c1e7809a817f027c00280950232048402f86ef0dce01bc9b986c2813f017c04a8005032e466204dc6830159025602f81d5242d01be8cc805f800a07bc0a8809b00be0484079405f800a054404a809b0296017c0f488c480bf00140a8819d0316027c02f8095013607bc13980d310ee47d446287eb0262152c103854f2a064d94a5489730d061ff416e8c73017d017e0a8800500de07a40cb805f029501be0028151012a027c04d81ef00dd017e0028151012a027c04d81ef00be07a4037d0650f52231465a80c110b5017e2c484bf079e05440f78dd7000a025404f809b04e6034c0cb819d227e23146a8835b0a9e081c43b84bb1bae0ee4485806f18e6017a0a8c00503de09cc06982670322048408f8119296e46ac6138879029a054428b91e7040a153c6cf81df2a06191420581cf13de22b20efc1ef296e053400281910242046408f88790a9e367c13991ab04ce51f44aa81e902a2034c1dc858f096a32c449581cf840a13820c8c1ef296e0512079c11901e505460cd8da50321051e37186eb0d8103ce7eb885b22de369204bc45308ce43ba002c00526c6025a055cae91225025e0558147000a07bc0a6812f296e443469f91951b062154263809705aa07a46be863d04e6159ca5487e301e5025e00281ef1a7e46546c1815103ee31843838937000a07bc8ca88d11a7e0534a5b812f221a360c8e48c691afa01dc53a809682a300140f7814d04de04bca5b910d1a7e46546c1813310aa09cca81885318d235f44b9807717fa2eec0e38970828f00140a540ab83de00140a694b70afe052c02288551a6634fc1e88d2b0156051c46740ab800a15fc0f7814d07a234ac42a94b7029634cc2c7858904de34fc05582d503d231a40a3c3132a9902ae0f78005029a52dc42a814b1a6634fc2638133232a472416c8147015635f42a786610fc60544457896482a30c4c4af40aba95a02ac1978b232a99051e0f78005029a52dc8ca814b1a7e31ac8f98c310a9e2c8c6ac40f3a2ea33d454840e78ae60ed205fcc6d11ad02b642992be812f22bc5d6405f80be2c3a049c04d1c7901be9bb89730ff901764c1805d00de0f24820406f937e0ad41dd906680bb26c47634049907a456a002c06f000a012425b84b500b901260f7806f01c600149b480491a660504133930d0d0224e447e800500de099c6b0853f26d2038c02481ef028201d496784c7012612ec1d7947281271304024806f000a4da407181ef0282131c1e79472809303cc137804900de001403a8ee726d2099c34086ec809301bc0028205012631e471781ef017e4da4071804901ce0b8445f8075040a0b5c0f78145025e0b84308913f05420c8c63e82a3026231e4773936901a6099c9868d610a7e198415880970d5a02b41ba8ccd1a4a2dec54e8343141e47bc1228e7d0e9a40aa073c04900de))) (q (q (ReplayFast.packedGroup 6 0xeb414482d3059e244452f4afd8246143408d88131ace01fc5fe448989120772460c8c11d290d2e35c81e906952bbe2ac923d04192bae363905f0d7d267e5a288a091eb0b7c12082471e1112b647a899e85672c6425688e705661e5a256c2b50959267e4cf8aef15fa2b5c57c4ae999720b2c79782391d112b8655e8ad1158e0e144cb498b99ce09da485c32503c607844c545af8b5e242a273c5af09cd119e2d78466954716bc7a041258b5e04921a5c5af069513462d784d0814b16bc05243b78b5e0eda542c5af1ffd06a62d781a88d0316bc34046f98b5e1be2377c5af0ddd0c7e2d7831e862716bc18941498b5e0522073c5af01cd28762d78a1c91bb16bc46e49458b5e251244ec5af1139017e2d7805e94f716bc69944d58b5e135253ac5af18e90f162d783c491a316bc468448f8b5e123a367c5af0d9d29c62d7909094c716bc8244a5f8b5e2f4a0c6c5af03190c6e2d7831a929316bc4a44a5b8b5e3b0252cc5af1f751f3e2d787ce94ab16bc7a34a4f8b5e3a3207fc5af01fd29162d78a84928316bc4a0492b8b5e24aa32dc5af0cb5237e2d788de92bf16bc4af48b78b5e22da480c5af120128be2d78c6692a316bc4a848e18b5e2382477c5af11dd23a62d788e8919b16bc46641d78b5e075a032c5af00c915ce2d78572861716bc185467b8b5e19ea38cc5af0e311bce2d786f28ddb16bc37646e58b5e1b9231fc5af0c7d18de2d786368c5f16bc31745d98b5e17622eac5af0ba914ee2d7853a8a3316bc28c47eb8b5e1faa28ac5af0a2913262d784c8892f16bc24b43778b5e0dda07bc5af01ed0ac62d782b083bb16bc0ee4a298f2234da47bc26111ed27c623989f0944747ac2d78a570bb127de16088e6938716bc4fb80231a39240e4e18baf16a22eac4618ac08fab004c3ea465da9962a222efc5df0cb905d60ba8902942b330c73c4a0f83c2078c502c0051371280e31c86410aa1272658f8fbc884f10b421389c89353370c687888887430e844d449f588d611b447347178b5e19fc33c857d0e2e0062156c2ad19f1098698f8c5f04c127ce2d78d7093e311c447349ed93da3d6221fc55b087d27b670183c91e4a3c3c2af8d4d1c0527ae00291da8fcb1f9452d8aef0686281215dc2bb13d63f4412390d693d7090c1248ff885773aac78282451dd10a9615c82a505763c2a3f6d001152d1d9686883c31f991d663ac87ec8b77157c01e820d0eca206c2dd499b800a266a4d2c485187d268e23b8c6f08e64422390c00502a2303c6cd43838e420e0a4bfc97f079227c24bfce051c0d25ee1e491a292e733bc7f147839ed628a478942ef85de1e0a1b4c78f06d125566f68aa31c41119e62f86e5199e1e3c23382b084b3174c12c42af855e38b2464c04f268d000e2ac800280f701ec40983f2917b0014054489f800a4f1242dc01b117907662d7885a80f3076403c45a78b4e2322384c5af0e111e6e2d7889e8f1b00dc3c6465792aa00ba1bac4eb06e90e8e2d7879a803f007c1d1454f8a9e195a4b2c0051f91131e2d784c691f71c2c47d44678de2119a4a7c5a3244d031e2ef80c6929b01140518851831e16bc42848a783ce229a4a4c5631d950da61b48fc6917b007c45e43a380220e8a4a3c4fd1a5924e61dc89a2926f417459e49358b5e327a32bc5410cad24c62b894f8913337ac44c47cf8ac63f521cec7cf07390ce619c9250924b0064a90491b9f2e4baa47dc691292922d60f481e71a11198647a8a5a87eb0fd460a83ee8b3f162420845498e16457c281870b0b8e3314944859f095e1524317459f8a061c2c2e39247198a4a24002859f0d721a9c63385150cfa1bb449d826b062e1874330825d18bd1986696844b12da100a2cfc5030e164a242d1820510d2052428a85498d2609aa273c5c70c5e1454105426baa525352065c5ff0a9217fc2b0942315be032c48d80cb0cc217fc0028f62819719842ff858f2952167c2a58561230e07ec1e780cb0dfe07c489d913f102e349c90740cb83f63aeca75942315be4e3c132826704c622d467381cd038a074c37082f3089a139c06585250d7a1adc01440cb8196074c0e28bd5227e24746f290930a1609ac5e888fa8cc317fc2c794a90b3e1584a1189250cc2099c25a81fb1aa2356c0144661a71e07ec37f870d056212d433049258bfe249435986ab000a1252492c5ff271e163ca54859f0ac2508c0fd82b10cc224948cb86fe924b17fc2b0942315be246e42a8262922f11949a04913857249ba485c5c71baa196a483c1e721f923ee6a98ef28187030c87d48f5933e023450248ed8f163ef2473c8e7120e3dfc4768e0d0e661f2486648e791ce3de41e58e0c91db242c70693a91e59239e7b689071efe23b448591b90f7e1c6c4738f6511ea0f3c7b08d311e5923d66638f6d11da241c7bf88f51e3a0f0c749823b1e7201d477382451eba347c376926f0016159c7ab88fb1bcd242e0218f1c91eb3db447688f491cf3db44768f1d163e3d5c4838f7f11da3c74937823b11cd10fe1df8c1b087e468a483cf6d11da3c747068f57000a4ebc93787bf05460af415387cb0f2e241c74988371e59241e00586bd1efa23f41fe8f65120e48d418b8f3920ea2b647b94907aa52212c79c90751ee523f60fd8d4313d602a247dc2a7062e1e5a47acb1f1e3923b61e48e0c91cf0af41538f39164a) (ReplayFast.packedGroup 6 0x513221dc60b0aca190c092c63b024a1a7c35c81e9087616fc328830a88771c1c31e81250d3e10ec31a863b095e13ea254c273002e175a092c1250c7618d427884af095113ee00284dc89e318f409286a30e0e10ea277c01100360daa276ccad096112a61ac86350c76001400b84a8895f094c2868dde895709743c744a98bae09da092c1e90c6a18ec3838679000a049435082b11bbe175c26e412583d215f40924009801244f2075c00901d506fe00481be88db0024393446980121b7222ac6af0d460ac20cfc19f0d764de2220cd431a2d10f631c86411cc110ee1bb89f288270d6c17041a183ce48040d043dd8d2636421ecc7070be10e8e4c98a91085a2aba1cdc5ff0ace52a21c9c5c10b8a15c40a4430f8d2629c2186c19708250ab69c785612a5a2254376428394fe0bec5354249a17a3f0415a906c840331bc4d189f11ee9076e0028992818b28040da8ba480e3158c2ea8550801300244a18071079e03140b9c5630ae21a0c07ac00b0b2103a607488f0801330f461c800908da0f2c100407181ea252a004c173196600240628005002e03f49ad804500e2076c0e081c3031e092401683a3001201dc6ae4249950e0022038c009000a005c07e804501ea01c401680531295076e004800503b6072c039894c83b7031430787eb23e505ce0b98c3d0086076c4b742018a2232746cb41db8a221154254850f0a221fd43fc87e70f8a10ec295839083630d5c8df40f598720e6c3e88733077e4e22036c5650d5617042b9855080d7491c424400997f203140358cb3001201b456a81b101ea337410391210caa076c33f89410cfe1a8428a8018836303140358cb301ea337430882d3257d03d65fc806d15aa002406281b101d203d44b78c5503b506c65fc806d15aa0024062806b19661aec10082490aae30f4156876103b61f9c0d8828312dd06c62878511088105ce1e58c3880db002435b80c4801303140368ad500121ae41004009801233b45fc850f02ee06c4277400980da2b5406286b9040233b45fc817708b225bc232894300d632cc062860f26d6252c3a18c3d17f2144c288855f04864ebc18687bf0012553a036cced00d632cc5fc80c500da119422c894312de183c6cf8c3d05aa13c4100406d99da2fe428794d323a501ae5fc803d0a1e05cc56a806b19da11cc27d91ca80d703141c9896f17f205cc56a85570c1e00f42b186a10d5a1aec28a81e9040215440b8824900d601b463b85ad130105ce06286b7018a2fe401e850f19da11cc0b9830f09de202c3e2838d07720d2a1c9cbf9018a118421e87cd0f8a474c56a86b708c210f43f4880917f2143c6948cec861f031428785110cc61a0c4a1846909de12ac3fb880683b726041ec8c3c818b076c062895d15aa2fe4187839308ee32cc0028c39104e323461e89812a96455441e4393861e25740628ad50aaa076c5fc850f187a010c257896f07261efc3e5954b13020fec1ee44af80865542187cced061e36b40d8c80b0f8a06c2187c47112b9087e0cb870883b72574187895d018a2b54257896f03b6250c61e824709da32cc07e821f1302323c71c8cdd090a0ad44a5874327ed087e289821e89db12bc4b781db12860214287851108ee13b426785bd17d5076e61e846b007a15541c987c90ed6021424f86d1130212bc4b79161056a076a257c03d2aa10f762678bc4843f1554123821e861f0f7467640c58d3a25742ad80c5061e11c4676855319661a74062895d0ab60c3c22f88570db625bc25787d30e86252a3e9c48518391d0e1df8c38895f25742ad869d018a0c3c22f896f0db612bc28985ff03f61af435891fb26d6244490e8bbf153a51dc2bc40c5818a2fe236dc69d018a2574368cbf91286156c235830e8d3b12bc4c04553895e0314276895c89f71f140b98c1889db2fe44c0855b08ee0c3a257c0c512ba2fe42d083dd19da0fe42ff94a887bb143c605847129a50c3e18787d3276d0ef61de8bac83b7323c66e41bd895e1c443d340c5800a17fc0ed80850b6225742878839018a3b5463b8ced130211c41ee880509d906c64318c3c818b031436d850f036206f43689247281a2ffc3a189e084d30ff48c341dba61a09a42d88085000a13ec2a980750b46489c0ed83fd2951154e06286db0a2606c40de86d113ae1d0c5f344fba61a001404285b1018a1b6c289850f036206f4368869d0aa60ff421084fb13aa1d0c5f2469d84d24c322a9d247117913eea94869d000a48d427d8ed48737144c288804f077e0e6a278c50f02ee13c21ecc51307b2154c3ec45aba5062dea177c2ef10050da62d586ec845f08bc1b486e50a7e151c0998cba8d2b2c7c70a44b1a63e09da0d7c005035d129625d84b1097a00142528695172d204e2ff84d08b1b079490c44a597862e5c5ba8bcb1792272c2528328875b0eb4a798ace875b204c2c683ac90271bfc1d692c9159d0eb656783ad15a6204c55e8005132e2b0456380b70e06491c4fd842914022942409c81309622b2c1d68ac715822b4c6e5827115a1204e1d6881315a501960328b5890272b1c5608005235e303c55e8ae115a2372c17f8acb12362ada1d6c3ad093e185c56743ad959e0eb40058ad0875b0eb455e940715850eb60028997158210b4569850d06520c0417f81f315662adc0999283292644fc091811b102621cc57e813b1df2)) (q (ReplayFast.packedGroup 6 0x9a48508c832346034c3df871b0f9634c430a909702a24d5c5ac81ed150d19ee83890a68173034c151908f1b9e02e4443467587723efc2af8d4d20191856850840d0842344c30a4641a01a3efc76d8837214d1856986903c8c170f2c07945f1a7ce348a2edc3cf27a1149e4628e148767186429588a282fb483c0058b870b1e2fdc381800513ba2cec9f0817d093e149c42387bb1b4105f6005858f17ee2cec9f0810b170e1c0c8e483b316ba25d45888121148605f4274851f17e50ece1d985db06561a5c34d859e8bb7002c5c380050b1e15fc2c481150b372fdc38189dd07663754361859b09d2125428484fd1552290c2ebcbf102ae2e922eac04314c914de29f853701e916fe472899c8b7b1bb42c8c51501e90b7e47a82df1e3608e479b45678382255a2b2c42d17b115760028bd48aab020434c89fe8aa70b3c9e345358d3e1aac2ea806c8a570b0446b4523998a17fc2b0870b26722b7ca54852b226e148c0e2852f919609da295c70b267217fc261c6b70d7a125222bcf351e3208ec7bd4097812e43ac22b90f8864f002c13b42f198b61bb2102c96d228e21820fcc40504ad03967a682f101ca3d547868245064d039670083c903f23a242618f2f001600144a785a300ea3b9c10294a91e1a15241fe80e50ee649bc15e935711c2167a261cf0d05e208dc193cf4901ca3802178cf0d1c020f2458f41f99c02035c1e48f0d29563c8a0c6c005002e14d429f802e826f002c42e40e583f204dc7978327006e03947aa91b904761f243b5818d19e1039601b855f071e1efc09b8f2f00160c9c58f926f05460acc57486bd0986038ea5981fb11fa24ac65b80e301ca2334178887089873d4c3e583fd1e96342c83a84c315b23d3a09bc00b064e00dc0fc81371eaa158456f86bd04d649bc18b82b2826f46e41e187c91d121dac09b43279e4614ac7a686b9064d14ae74488371e990c9e7868f5500860c9c11d8f2f00ea3b9c68f83c924de0a8c1bb86af13e504de78687d724de08ec09b8f2e864f3c343eb87690f8e46e40fcc3c91e990636786823b11ce157415981f910ea254c0c68c8f1e9507e63d08f0c831b21d419381f8826f0af415982a301730c5c6f38075190e151c0c6829f196e296c00a8137119a02e2289c679128201c2288c03d006e010c6f6450f8a1e0c2c828450f9c2a4e146fe44fb879e2172254c01707b10bce38381250f4d09ee0aa821d04f5095e2878a21095213ec51a8257094628ca12bc4fb146a0bcc2548703000a26140f282570f6a20fc323867485e70bcc2878a2085e712a417f8301141a281c51c851114560bcc0058a3a85e728e40f98005130a0a3409984fb146a12a46e58a310a2627e417c8f71019e1ba417989e90512477c27c8fd88a2710b40f2837105260cc446983348a1f12a43318a3904e228f4964850e8a230bfc6b78a0c8a1f28ec515800504ca26144fc8dd11046466c8dd850f14320874192450f94720d348e144a9895228f2286c1f11afd13ee9418a38895353cc51c449b978e31645eb448b889a53ac8bc436986d21fba21dc95f07b110be6fc8ded048a37ca1f2c42303a6126a1c3cb7b166a0bfc5eb436da4f21302185c2bf13ed0b461f288b2852f1a0c6c785670ddd09fe2ad9496840f12ac31b8023031a03fa0d2d15d0e89068e38f8ce2804b068c13f952304fe1aec35186b90c220b4414e8d0f0d5e00740d291792756337c073834d062e0e1c8908125000a147c01282071bd62a9c4428bac840f008c23f8377246210241034283963e3fba13fc563033d06a64808046834b069416886112a464afa0d2c6b9000a06940d44207864a29fc54d8a5d152e0a0c13f41a985a21abc351820703521844168829d1a1e0c5c1858563052d0c2e30882d1004a1aec1858d0f069a0c5c1c386af02b6081c13b8ddf0c760db4a65927917a90db645c832514fe2a6c52e827f152d0c2e21782d11a1e0d3435d86af0d46081c292830b038a0db435786a308aa19ec542848b084510be30882d1053a008c687834d062e1aec1c380250d5e1a8c10386fd06162cfc13b8421263e547c2f28a4f0cf62dca185c5db0353158c0d441a5804a1aec205419f8c220b44321415f81da4c84180896a804b0b440ad815f12da44341a6800b062e09dc7b88a870d761abc35181a312a2026c28f854d004a067a0d1c2d10c22163c95f419f975a2bec51681111131057e30882d102b625b414f415b8c22081c092815b06b20d6c35786bb06a632f414f802302be002c2c2861507ed034612f80d11949057e0ad83530c220d6c14f815f1a861aec200418d84b608b20afc15b06a633dc308835b0d760a7c00a801d040e241a0adc611031a19040af829f02b633dc0f38909034614246a140d18bb603420afc15f25520634320853703ce489c4398e96831b002c0cf86ad0319067ea26812525fd06360ae918b034a1a84158930904ee067c30881250c8614240d2820702ba350c0c68915054208a4340418d8a12081c29782f1018e063412d80cf07e229da0cfc1250c22190c08a819f2925069630886e3095212bc6ec827682bb1a7c355843b05620c2c2b294230d7207a435b81e7289a13c40ae825f216207648fe415d8d3e1aac21d82b1061613c42f286b9000a079c21786b70aca508c0f381a502ba1b62278c005261510ee21d86b70d72) (q (ReplayFast.packedGroup 6 0x2c5c841a1801a06820eac00d219d06b60068234831300340a541878fe61d0424081b9035a037204bc097187505862f283c4824314ac126862505561c5208fc883047208ec1238ec882331a5c17c400d8242491c0028017001600342c7857f0b12030488e93091baa062408c811f03ce0dac0028327018e375c42a812109de491c00b84c5208a13cc0b0817d02ba52a40ec86db25c622d4635835305320d940ef8f3b08a642ca0b0c4f31ad2058411f80750da905862798d690336065c0c3825d01021dcc0b081d506cb2fcc5ee8c951709062627980b8830f13cc66040c1a61200340a083cf0182053600586fe8183001400b83650bf9020e4d893e680af1d94772400d80ae047c005811903ce001498484f1123e24043f5836b09de4d9400683310336065c1a986c90d02020c20585b102ba0f9c060408383ce015c08c811f001613c448f87eb12020484277800506d60034340819b018e4c24a5484a90105003627880c726ca047c0909247000a0534284800d0d022cfca548d0d1511053627887110d3613dc2fd40578016047c09081e7000a005c0e581cd0312061c821814d00ae026c43486c707260ab21f3c119023e079c00280170fd60774480845d1b8e22bc29c844b02c20f9c2d741d9800a065c09081e7002e076485884948e3f02f437d8b0e8e37079c0028017034207fc04c90b10f510d061a0833f06491ac6295886a8c8314e432043a7827a0e9a0ffc131028907260ff81c88bf7004c35844fb8ae213ea0adc15d02b517de2fb94b28b4f17ec2d346e9839a1ba236ec1cd0db9017e0e9805e803f007400f454f8a72153a388d11f114d1bf623b8878865310b419440bf83d202fa379c9f5144d029602280a48dd307044a246dd8382227202fc1c300bd1b6e4938d468db30aac1618f0a8da3239c3cb82a9056519062a3861119350936126852b0c823aaa29fccd3134111e63ac847888eb11d422d81790366120225cc4b90a4510be29f89410d99090e2178955048e090c72c46b1804601d443046a592e633a412292c28953049425446a1857e0ae44f6469d85860b0478d469b8132079c1b54699847e19ac67a4697a41e196469346818772360a33dc379245624b233acb7d085a26e211ccf0304724182320c2ab1d311856388858706ee08622fcc52b1d8d0ac6021889a81b31c1c06c82b08bb7100c01484048b8715f44a4427b8c1e2d3a124d19b0f4609ea0efc1df049116be2d0881c8b53052c0138e4b048a38f4214c0051b9d109e9a5807f03b905460a88427178210a44e7459b879e26922a5c00526ad06160f4920500ea06140c788cf005a21fc12d80f68a7b10ac5fd44d387c23aea1fcc3f926bd001e33582e5060a1e643cf87890e62001c9d444b1890a31ac269936700a624021ffc2470f150fe63e487330f190d0e2b885da86571ae44b384b0855f152c29e85c882eb548c0ba8812847b008c440829e83ef158407a4175831a00a400286bd03d21adc24a85f90b8500a635e802903d2304492540298a120ffc1fc850309fa17142e385c1000a05f435e81e90d6e259c0ba83b904ee10840fb858f04ba00a40a591c923c625a415784990c2622e4076823c855f31ac1578d37017a09cc6aa85f508d634ea157c23d1ad23a1a0fbc3f9000a1af44b385c504ee10840ba85090b8e17040f486b10d4a1adc379865b01b200a40a583d1186a2dcc62241758d7a259c2e285c70d621a94157862f096e170435e81e90d621a9428a85c70aa2180c2e2862f0cc605241ff83f90a06001435b82770842097438781750df608f454885bf03ee260a157c6bd0b8a07a435886a509cd09ce4498d37068625aa0bec5ff04e605f42d486bd0d6e088e002802882fb1ac435285150b5209cc2b086bd0d6e16c405c852302fa1bc42e5859d055e001476a91c912ce088c2d7859b12e25064195890f19c9088e11185af95062e4c5c2864124224b5c4b5448f8a862892111c82f03ca150c4c4417d800a1bcc139852301721ac435285150b521af40f486b7092a052c4b388550b820fe41ff8c1107a2123c3b985af1ad241145b989710c82088c0be45a98b1e09ca157c5610a12508a139c6b70d7a0abc35886a50a2a158407a86630b5219d42ff8273000a0af41708b0a82eb05d42e286148ceb039485594812999185635886a50a2a158407a86bd03d205d49ab85c111b916a635886a50a2a158407a82af0d7a07a435b85a901b2170405f85c507fe1bcc30a85e51522190446e93568c83423476c82431f79185635e800512ce0c9a2d4c6b10d4a14542b080f50b521bb42fb94228b531ac435285150ac203d415786b718c21e9c468827312e22eb2157c6b10d4a0ee415785610b2111264b38276855f0abc2fb83b90d6e1af4630856104e6508c1fc800512ce12dc22493e719aa30fa224ccd526ad0abe1dc86b10d4a14542b086bd03d21bcc37688e90ca602e42d089311b4d09ce15786bd248e1adc48881bd0a061a9413985ff015207eca5984490dda02e44b887ed079637c2157c6bd2386491c28181e90ac209cc05491db1dae285c2d494a915be4a5c0e6852e84e71a9435e81e904e607ec62686ed0fc509b62be82ae83db1c341a6846683bf14ac63240b99c8e19d43208fbf0abe429c1e4867b201a07b485b826d048a338405c81de83db002c85383c90c82) (ReplayFast.packedGroup 6 0x1a8210bd0951f7a39fc80541c9879e0ee40e4821704fa155c14394cf071e1f2439982eb0d4249ba175ce1b1fa636bc789428784fa085c0e4868302ba0f3c1dc8563022a41cc14386a51a1a318c03a804519fa099c9dd42878aae4fdc13d427d842e07240ae83b9218e244c7f1421783921a0c0ae83b90ac6067c10b908105d63f8a10bc1c90d060f3c2b18217033e0ee42ab827b24de2c7c1518b63054e08ec35d883b20fa1554818427b9c363f4c7c58faf234615ac172875b0f7d085e3418563039215fc00583d307721a8c35786bb000a12ec25a801704f622cc10b82a3143a09946dc4217a4de349458d8fdc83931a0c0ae83cf0772158c854809b212a00dc2ab838f042e1efc3e4909f0ed6165c143908d033e41a47de876d2016072413e8832850f418c7de42178b720ee42ab91a30f86206c81d87451f79026e0ae8e4b042e057404d82870172385434a878b09422a649418a9c850f38542d48cd08137002c0ae84fb1c7e0a1c04d83b91c86389470a86951cfe009c206840f0b723902143c15d1c96085e70a82171be2091c34a83b9050d085e005815d1c96085c70a878b10c60c4401382450f7e13ec71e876d1c7e1aec7128c1b0eea100210bc15d042e02e470a85a91c860f1c34a421782ba392c2b1809b0772085c72486bb1c2a1a541228e3c842f0ee422c84731c8a039441d82a3066d026e005809b0546390c10b8337a4de3852188c5a90f150a1e0ae8df11c96390c10b83c31c29085e1e383bb017205cc71f420188ba22bc07e8200835711dc4bf410d821a163c092410d9482170c080810d16b606ac5878b85182e1ed43c980172a462ce417d945108f22fb20d5c101170a170c0868b5b13b629040aa83370e0a005c31e809d154e1dc45d28ad709d22f740d595210b6203643bc85e5075906ae2e1868903562b241d6821b1ee104362c78aa713b604341d680b50b862eb42168101170a1c145008287148104365d685c313b610b40808b850e0a07944b18253154e0c44587833f24561ed43dc87f10f261d5c143952314821dc459c8c2914020bec01b8059036a06e40588179021604340a5871d093e12dc3b78bed266e129410b4311975a276c0808b85154e170c2168705050e290406284e9013a0d4413642d184360c42080d4f31c1629043e081f10e2653cc132913b125e15f40b781ff020212fc5878bad097e005c23c9523076a0b44976823f00b90b4625f9523047e0514159812f053107fe42481fe8203005c23c816f0662170c2c781010bce0b441de8aa7151e240a1dec01708f2548c1de86a30c6a18ec35d86b90a2a154470e84d30b4a2a1c66c8a7b1351169620385a50a250ef6630871907cd0b4605487ed167e142c5e88ef2820305bc00b86910a2a387408080a90fda2cfc77883bd1dd50406348851509fa082c2eb89250c6a18ec08082d08baf318434386df01b2482a2e1cbf329e62fcc24a8bf70be62e1c38192bd0b86290c00289dd09d213e42eb45f3a80e027223cc4790b1e0bca2e1d24717e506c634881b08b3b0e7c29ec3df1911137600691f489531b2c36985f2889f3afc3fe441387fa02a21eec4a30a790e161cf836a85b7263c5448a7f070a2a5211bc4bb0a4505d6287830b279e0b0c1df8f10824b104c005812502ea07ec0eac00d0e3505d620980170a2e08e40c441258826002c1ee9247024a142428086bd02ea003414381d5057a3084a948d4309ba07ec21082a1089e0b6c2ce871f189e0bdc11b8a5c88270034254850907ba491c09284131b862c0a1eece0b248e0494383800b26ae2cfc28483dd0b090bce38384b700ce325c179880f0c1e18ec2e18e61268a21240a544a58c9615ac241409d813a2e5c9638bc6813b002c5e48bc70bee2dd43828005139610b40f2871503e6491c12b8a970fda1adc9a98a01018a1ee40da84e90eae05e4290810b094a44fc04e4715a9e62f1a35bc5f7178e491c9eb45f78bee09bc4e545f7978e002c5e4842d04ca0eb49238257152e470c4e9834d16a5167640f8c4083d32c3c50484eb1629057604981e9000a15fc2ce8017140605742e080a88b3b07a4049857f0d6e001400b8a030b4217da049c09303d30d2c35c81e90e2d024e005858f000a1ae44b3827702ba005c35b83b90ac61c54626859d04ba184464d91cf00de480c2798fb91c7a024caa147158b1e1aac4f946e1a2620c12156c56128460ab2268c4c309a11956a75924b0dc219541b645078a0e07cc95d809c8e23193c30e46db9322125236cc4852aaa4d9a29ec005208a14f45ef46d197122932364cae520691a6e312824716591a5e819829a8bfb0a8c4c345f78806032a2d7c1e911a90d6600285af0bee0d641a985ff0b0917de38386a70ae617f41da88490d7a16bc2fb814a8bfb1c1c40745f7876a1bb420a85f7150e100a2d7c5db0b5e17e62cd8c97187d176e2b881f68b5f1c1c3d38c3e8a7f15bc0fb44f7896a1132277c6411b89049e07d800d024d125654f927b155d0e861d08de088f31c1c31e880e88a714fc12b441da9c223621f3cec70bf229ba1c9c37d04ed0ace1c982b286d710742ee836b083e074c0e294a90bb624d443b43938da20b0436c436b802e31340fd802904210d963138ba082f710d40bd423f826e15bc2b6845484733134376417b88f205ea053c005014d08d6050803883b3))))) (q (q (q (ReplayFast.packedGroup 6 0x10bc47f8b27173211ec14141098afa057433f86eb0a261f3c202865c80df0014020856310aa002c2a68071167e4d5c61780410afa0574002801700de0f8400c40718082185a037c405083e1c8202bc06f0182010402b858f232e4aac8e4857f04ca05740068005002e158c9028c5f0d9a4aac00683b900e244dc204849b013a2f444948efd1f020a0a038c6bb12cd01be060804100ae460c89091c9000a005c2b1857f065e465c955885502ba07c4006913b23da1c346ea86bb0a3e138c53d840b17a2047c0fe4057818201bc31c800d000a005c020800b0b3e215402b92050a5d015e03780c105a601048e48c53000a005c42a86390b3e002c00680570a5e197c19a4057808201bc31c815d0182048c08d80710b1e0ee402b804110aa001400b859f00160c9c29780c7106a00b40f983a70cbe126a037c0710b1e030400683b9000a005c020856326ea04240ae8115258a47c464d8499023a01bc02b92c709e61b546b4411d801a1cdc886410980824722038c04123920014060800d05aa1abc35185150212005c193835d04ba08a403841098b1e158c0cf80c105aa0326006895680bf192402f40c18082052a040c6d11481017e337856904a9000e83f905521d243cc86280031fbd010602085630192001400b800b09f6020409b8639034d010602080c9000a002c27d81372746057402f840b01824b6202fc005001613ec09b931f0d761122020c0810016032427d8137263e042427882610976158c0028017034e184420683b900be0574341832709de21dc4b394c30d7606c4142811d03d2010449e41b183622c3c5fa82fd167106c68f7926f23de0afc15381b108ad042604084bb0ac603240028017001613ec09b81a72746017c34184ef10ee480420f810903520fec5308aa714da2ac417e811c8213371c084404181ca010432291b91bde17541c687c90e6607240e1900905ce3e220e4cf071e5608ec78f41c383860b9c80841c39b5e383a0d8c4591e85069e269859e8213042401d4195946e2d046008b3682e750a468a4137826e44ec09b800b0d06158c3868265143904de0b9924702e6065409b80810772002c27d815d000a005c341849f0ac6187c0d381b10d4a532c771819704f906c61dc89c909de22e20d3d32112d6057c69b80ed28ea19cc19f850482e7065409b808102ba002c00280c90d06158c30f81a702e6001404085630d0603240ae8137032a069c1dc805f0c864b1430881b10d761a948398a608363102c200896d00ee0fdc886933f111201bc1ae8d18834f190c385860d0c22140c95d85670d89065604084bb026e020402f815d001600140648195034e34dc15183b9002e0034a4980bd21620b7c93784611d45069e0ca80810772002c27d815d0d06158c15185f1001a09f20cac0050102187c341800b02e60a8c09b84fb02ba065435285f1064e0fa4378924b088d065630f8683000a002c040817305460ee427d815d0ac60b5413e85f082e7127c990896b112609cca3a81e306f21ed441f866d096a191c64c8bfa826f002c002813704ee0574064813718be10143418d6122764b1209bc1370d7604dc0ae80c902e6101403a86830d5a065477389f2832b0574064808100be05cc2028005026e142403a850309fa005c2bf83d7010a13a400586830546280c1148265261e3104990896b112651d45668d4f25b505ce09b80c909fa32fa09bc05f001613ec0ae80c911ee102a08ec82501c9020608e815d01021a0c00588b71b0e001400b82970a6e13ec2b181c2823b04dc34183da820f17449fe4081826e15bc02f800b09f6133202fc60f00be1a0c95f85630016001400b80c9010204740838d1709fa2ec42cf8f99116e21bca26870905ad041e08380fd12da0d6c16b411d8c1e05740058005002e032408e8b49090e101420582970d5a25042cf411d82ba032427e840a8103183c34192bf0546017c2b1800b09f6057400280170192098408e85ad01020fdc8ef859f1f3213f40d88351254621349ab82d30be209f44c188eb27d20914223411d82ba032408e8d1702d313f4200411d801613ec130815d000a03244be84010a1225b2066c901023605b2064c005039208fc0b481c9026e15b42a286830a6e1bbc00681a70192463c0e481370ade05cc3419247281a110489540c9826e15b42a286830a6e150437781730ac6378406480cd032a04746cf4169839204dc34183db069615b42a285370a821bbc0b98563050e002c32b81690b720fd48c787910362125427f82da82d30bac34884e509be36ac0e681692402216c6b342eb8546070c59f8bd10593437c73683bf1a49070e951870b0a4a0db40e1849d1d7e4d6c16b4287839204dc2b681730016259c276427b9f9e018a10bc72b0e5a1db43b188330591013e02782ec83930014341849f0c3e085c0e484bb17ae2deca8289cc839312ec0e4821702ba0f3c984800b17aa2a7413080a91981085e00b86830ac6085c13d8bd722762c0c27782fd166909ee3de86bb2385085e00b857f001607241e786830ac612ec5ea838709de19045398a031bc20fb46b3887683930724341815d079e0ee42b18287022a103410b827b21c23f8c73f902284f7155c13d926f163e0a9c11d826120610a1e0e4840d0d0605741e783b90ac6085c13ec27d1fc6386c2ab8fcf1a2909f69378b63033e) (ReplayFast.packedGroup 6 0xab600582ac85c70b8c70b42e78c360a02171ce3d05c60b04552926f08d611c422f847711d6395472b8e53096227b2171c0031cb50abe85f82b520dd03be312869b01dd06b60d6924716dd0ab65da927b173d0a96980835302b61b1a145cf8b204240942388ca2850722a4012888884e70abc15641178546045a134ccdb1cdd099ea7290a8845f28944c48a4b03ca4a020ffc09d191e10120c2c045030906960d291ca838707c41174161862e081a074cd6308be11dc7b340d3a10a1012028c00b1db2000c77b8ea10abe0b0402880d31bea34bc0268eb280a301446fa40e188d62a92028cea10abe0ac40018ef70582083c3b3879d10421da43e3821726be3bac7788051060a07fc75982e513b23b42028cea10abe0ac40018ef70582083c3b487c726be3bc407087610eda198c17f915300a103860708ea10abe0ac40018ef705820c1c3358ef11bea085c77583cf1d42000c77b82c10abe0ac410787670f3a0c0c17182171dd63acc1728ed1060e198c3d688530bb63bd40e18ee10aa609a2070c0031dee3a842af82b105820dc4183866b1de2083c3b3879d06060b8c33180170f5a05846fa82171dd60f3c1a185db0ae23acc4298ef505ca3b440e18ee10726154c0708e8b008e0c6c23b80e883870cc412281c282c30584778826708d6000c77b42679de23a846fa83cb062a3aca10bc3bf1191058610b82670cc63a842af8df51db201041a1867d0d0a3bdc7598531058220f43b388210f3a07fc315859b1da205847b8426784a6085c6fa82651d423b6402083cf1dee214c759883d009a1d843b6821505c6099c134ce8b08ee141a133d36b0f5e141a10bceeb1d42157c0208ed91dee37d475982c1077e357a028ce8b1d66002c77b80511dd60f3c429936b1dde1ebc19941ff9dee3bbc3d78d44836f0014a798b3e815f00640574191829a006629b81c7003204cc925891d11b61bc49914019838e099ca7582a300160b8c009801b117e06449b28269152204cc0c6924b09ba07dc37882050562006410b827a8323071c057828b0266492c0f986f10322004c1db88608323492c378813311b60a0c1f440af8b06491c3f28d8b038e53ac0f9924703fe09cc907844d24961bc4002800b054a0b9c1758263015e07340db830103222ea20dbc9b716e2287c4828b6916d606b421580dd0e7606dc3a892fb16d90bae0e3920f0dba096c43941918602271c5dc819115ad0b9e0678f710dba21ca152d247000a002c98f84ac850714dc1194273876a15d49254269800a16149ab41c7838e49ec3004235800a0caa0d6c1e103ca287a0cad32128ea25ac05c815f05fe0a340d6889304e6150c0ca8378817f26bc2168b408133000c1594031800a000c04c85a10f2e17fc00b8fa704d2461c74c8029007a156c7d98faf04fe11c43e487c50e66208405f86630cd63ec411a8a2f079e3eac70980d7006108d63cb85ff0132461c0148fb308e209a474c803d04fe1f144058fa902ee13d204cc5ff013102fe2b086290c5a180c88781b10aa102667d780bf01320b6488780ed16162c0c1b5802904220f3c42a8772813302fc7d78fad0f2e158435e8fb301322b7c5ea92b31c263e4c206855b08e23e94141409985d61e5c35e8fb30d66005c2018471054a02640068234854b156c00b85610b8215443018dd51f4e0bd431783b907161f1441086290c6219ac17382a485eb005c7d3866304161bf43848f0a817f0bac38580bf0d7a49e205fc70b0ac216bc05f94f309a10bae7d78fad002e15842a0856f0ada15c417a892b1f563aec1b782d9081e2bfc2e2893901da08dc57c42e78e123ec2086c00502190a9615982a50d723ea216dc1e711de296216bc0050dda005c28b41bf82aa06fa16ac17f098202e2169cf15061621d20d5c1ab0b7d0afe22c847113e243bc9b585be854f436c22f90e2852f01347e783cf203d053e001814e850f0f2c293428586822a02113c22706250a0e01b839084fb15842be867d09a909de304851a81fb03f4511426fa20a17d412380aa80eb01d412ac00525b104061378100847f003438441fd9916532a0cfc19f1be907d6002914683d3322c48041e38e6e45ba0e4c55307cd070e1a38696836315bc2b6892a834f001492f40c1844e359c0608182833f386c1238e6e82bb2a0ca0f86d7156104de6b686e480fb01f4480411f802e10f429a832a823b0b8416e83490eed0456955844d05b104262bb810081eb09741e240bb8b5a232a054cb0b01da01c61e7931e80df3ec41558ff280cf14dc11840578d4a3584686402f8d2207d200cce6f1c36091c11d93eb1be9000e020814b0032000c0ae800d000a02a496c873700ee100431e93728007015c2b1800b001a00640029205002e010429b80f510a650941a588b7005e15bc2b888550dde448442785212556005c6f0935702fe000a00cc00b0ac6015c00c8571008203d40a5800d10aa4724002801700de325c9b28a59109207c403380ba80df01042b1801900ae15c407a814b10aa001400b860f25561fbc8cb806794aa14ba00cc057000a005c02085630016153403880190a6e50940ae86ef08162e7200cc04110aa001400b80191e7a108a00cc041029619e433f805700e2153403791c9000a005c2b1815d0afa04241bb85a72996019c20289410031019e03392ab001a001400b80191282)) (q (ReplayFast.packedGroup 6 0x1acc16485c10a2a050c0b0800d0e12100c15880510de217fc1098fe51fc23e2c2ad8471276e1efc3b6831f07b6094c3018c1b11f23f4c33183cf0bb5084e1098b1e859317fc06587bd0a4a07147c386fe8517020435e86b30b8e49e40654213a9c20b0443e41df857a084418786c28103000c37d80810196491c45e82008103000c04980291156077c34686930d2e020414f41df80061bec04980010bfe38c4361870b04462bec2ed80d993062a94245824e8127024c95e80d91026024c25e80008127024c06c81df000217e42ed41df81b2032c1f38afb0b7e260c552847100520b2206cc09300020f9c1e783b90bfe163c11186bd000f0a2c1f385f124de349401886071fca11c41728830800303640fd85ff0006035c1dc80cb0002077c1fe800701da10840a6896703be078c0a541df83be07ec06c80030b1e035c1dc800102960034907833f072229845048ae709e6023410182651e0237dc75a8ab504264d1a19fc00103f60364001858f241e052c00681df01ae2c1c3358797072229845048ae7011a0b9475c41df83f6036406b83b9029600341c88a61141202346f88e9b088a3aba06bc1fb0196000c00080d70052077a06bc00100060acc88780d903f6078c03783e70772093419f852708ca035c193433f8a56410401882ab122e3e4206cc5ff01b214fc2ed8561284a00040fd80030a9a001c2a584d307ca05fc037400787ce348c93780311fbe3f9470d80071f150a1e498854c81b307ec00180cb0dbe318406c41fb800617fc29191af0dfe07ec662839a83f71b7c63085350b462b8c465406f81721ac403741038a560a1c35840c9a3920322040c01500462cc2000c103067e0a742ff800103e621940fd400182060cfc14e85410196000410581f68003032c081833f053a0a64a3d85470a7245e424c85ff0772052c2c791c9001a00a469087ab0dfe114c18b88af08a2170c2b580b91a0a13146b480010101114e081833f28f617fc014884905321eac37f8f71186910c601487aa875f3dc40a6433f81f6052a153c8b106163c5a081d1830205063638684c88207040c29180cb0bfe1bfc0a591c9249604cc26e818d0b12046432c82a71276217a153c35d052a1a4c2e385c108b21acc09f83768207310c00180cb020615f41054103820617fc42993c70295040e08185a30ac2195a081c5ff10a609cc4b38273019617fc37f85c70052040c25788ab19cd09ce2ff8a2e830b17fc0e280cf23da1bfa065c0cb030908062298050835f17fc13941858bfe09cc2b08184832f108437f41858bfe07ec00185c90b420614266855d09860e14100809c830b17fc2e485a128464e3c0c2800300a2065c38387a70b1e53dc1d781250a9a27aa0cbc0cb073506162ff88bd26121bfc0d7840f0006052c0cb818508620114108886080db17fc31a869f00da08d2127c2a7077e397a10dc7291305005e2f180168003443c9a987b30ef6110419f85b10436096c36e824f12021bec1718d39079a53042e880008adf438c23b8f5e8adb409423b8f268ad7403c9a08e488ad3291423c40cd9202050c0a0800d080a102c21384d701990d2e897807b120105ee12b8af717320d2c5cd811103c2055c0bd42a583ca0c4200bc0170bbd001600282a4845f00141174185800a06120cac0050329104e00284128acf00149f640a9800a02a208fc005023d030600b80c0821300140844563800a19d2179c01705e50e16002838489a300142684517802e145a092c0050249136600284d886d700141b54239802e08e22afc0050cc1155600b8a02872700141c94551800a28da01dc0170075151600286da82bf00140af4543800a28a206cc01701b102fe00280be8a6b005c30a448f800a123a297c0052815086600b821888a7001422942f1802e0bc2102c00504091486002852e89870014261443b802e10ea068c00501a1056e002815a86d3005c1b4451f800a242a28dc0050ee1145600b899e80db005c0364513800a262a282c0050bcd0f6600b83d88a0700143f644ff802e387a1d1c005074513ee00289c28073005c01c43a1802e0e8203dc01700f513d600b859e89cf005c2734151800a05420b1c01702c510c6002843089e3005c6b344ef802e1be2105c0170415052600b814889db005c70844e5800a25aa26fc0051949104600b841089ab005c64d44d3800a2c2a266c005167d12b600b8b82894b001437a4499802e126224ec0170fc1126e002896c890f00142bc447b800a476223cc005150d03b600280ec88e7005c5a24461800a224a05ec0050179117600b865a88b3005c6084457800a3632224c01711d111060028542887b001469b442f802e1fba1f5c01707d50f5e00283d6881f00146a1440d802e15ea1fbc0170ca10fd6002858487db00148fb43e1800a4d821edc01718990f160029320877b005c6ea40a3800a028a1ddc00510f50e4600289a6805b005c016438d800a26521c5c00513690e1e00289b286ef005c2a8436d800a26621b1c00513cd0d4e002898c869700144e04347800a27121a0c00513bd0cde00289e4866700144e6432f800a2742195c005135d0c9e00289da863700144d04311800a2622183c00513790c16002898e860300144f142ff800a278217ac0051375005e0028016837f0d8c0df41bd800606f2175d27b0139069602184710349) (q (ReplayFast.packedGroup 6 0x17fc01686ff0bca00740a4402d805a1ae44b3402d8196001c04085c1003a171c00f83a9077a0eac38684ef000212140148415163a106c9848377091a127421886c30c3a0df407f81dd02da01cc201401f8196001c2e38029010217fc98f82350dfe1c3400f85af030a2b7200fc007019602042e085c7093a000449585e1096e032c00381f7003b17042e3849d0052020400085ff09660e7ca8f80030dfe0e142ce843104464c24024892b06fa038c53a84ff114a1222003c5ff005e007c07e8097005e00742ff800700e21bfa003c01d0196171c2e08265082200bc065801f0d72025c014802d26121c2420183e30f56050c0038047083203dc0b68900808f007c359818d0bb20074065801f0d7200a404b87ab005a4c2438483b90662001c02388a3076649ba023c5ff0a0a09341938aa7011a2902016c02f003e1ae406585c70052001c43b806d005a0df43d58c85028a18fc53a812f026213b4256877307fa011a016c0cb005e007c00e85c710ee0e84036880d00521ae41dc86b30bfe1bfc2f2893309921ff40168b0e81fb0d5c1a883f481c717fc20c841b06d500760658029003e1ae42ff802f003a033c37f87ab03a6071407180970d4e001c0a284c118d608e4a9192ed0e2100b601688e701ca0aac79093411bfd00b601687970552404c9a08e4c805b0adc1618e352682400a00ec007019600a400f86b90bfe00bc07e85e50dfe1eac0168013261200540b6801d012e2ff41fe81a8805b00bc07e85e1003a0ed400f85ff019617941c986b90b8e4e8c0168f31092e13b200ec0cb0bfe00bc07e85e50052007c35c86ff0f56171c37880e3000e00749d88299089613b207ec097003e1a9c35980cb0b8e16f2071c01f0d4e1acc01780cb0b8e17042ff835706a21bfc2f2931f0e1e164c2774097803e00bc000806d86ae0d442ff83f4803f00bc06580290bfe061403680970002047c10880e30296007c3b983e309e1038e01780cb030a17fc03680970002047c01482110bb6108a036c0cb030a171c014806d1b3a08442f64097898217fc0018222805f000c01780cb005217042e3808104da038c32b89670546001c2ff80fd029631ac04b88af0179025e1dc809724de141c7de40fd81c6001c16a814b0a0e31ac45740e38bfe088c26040d98882038a017c08106b60d5c19885ff01fa00bc06c8494805f0cc4040835706b603f406586b9005e163c2ff83510052001c0828b91025a0de43dc87b10eae1e8c0af8461066e06562ff8331010216c45ab808d02aa05e408582dd04f2113c8c084a482bf17fc09685b1045e0cdc50080b717cd04b63818c04820b0cc4040835706b6036407ec5ff0882118407e40d9819617042e380810bfe0d5c37f81b106ee0a341ad8351066200a42d880d909ca09aca6085cb07d103662d885ef250220b45128b81169a2e2c5948307016e04b40df402f819602042ff83570b8e17040d88377051a1a9c359835b066216c42a584e70292127c2e580fd005e0ab4a4c8b6e805f16c401780d881fb17fc2d88441045d03662ff8b4117ce0cdc33b8bfa805f52641838b81171653ec594400781b2032c003802f0d2203f40008081012a0f7c92086c3163a05949ce40fd8d2217fc00188ab042238c41158223000617fc37f886d0422098c88b826a805f1ae400380cb0bfe00bc0008081079e0f7c1b5402f800e032c2e084f50d72163c1dc80d90bfe0a8c1a8835706b60fd4146802f05d20f3c23c80fd11e6348c69284650a0d03f62ff80d9019602f41e283dd032900be2ff83570dfe032c2e0802f06a208cc00384f50afe1ae434880d901fa0b7422b81051266137c1e8888f1201041634884e328863d1207ec0d903a9001e06c80cb0bfe000c2b080fd145e06c433183eb25c6041433e868504720c4c301815f0dfe1c3c7b880810a96001c0eac2cf0c36480427140078546001c15182dd08ae17c42df89830a22124a0afc0cb01b217fc07e8a2f020a1704001826506ae09f41ac853c820b032c2ff80fd0362082c51740fd8ac2000c06c80fd0afa367207ec5ff0bb6259c37f931f0102152c15185f1003213042a640e3854a123a06cc4fd0195024e2268f148103020400085ff012603b425d8566812702042ff809301b208dc0a840d9a4f6024e00080410126000488782b3043e024c2ff80810a96032c0148403056600040a180951bae0acc04080010bfe02f41d988d101fa041412f8900812b17fc35586b301b1024e2ff80810a96000404980950d5603663838222812b032c04980290006077a049c0cb0052171c2e086b30d7217fc040854b036213d42c794190992295c132815f0c3202f2040c0010126020435c86b30d4e02541dc80d91b86050c04185731f2e515c0eb40d98126020404a83b90d7203641ac85da812b0a2c04086a70d66024c10980e30b82025418b8323095611ca04ac0930102084c07186bd03aa024c040821301c6170414586bd0d4e1acc35c8001012a126c3848515299e349493789f11fca0e0c30183da812b024c040821301c601442af927b083a163c04a809301021acc2ff82011eb6099427d42018126020407185c10516195c27940958126020407185c105161af435c800106fa050c32b84f71892298404a850729c1038e2ff80cb01c6491c10042138126020435c8dc3000203ec14586bd0d4e) (ReplayFast.packedGroup 6 0x1fa013c0db0b6202b4052809b1c2a415c72688630f921dac8b882e30852009c3c540a5814a02b608f8e430b62043404d80ad03fe03e47478e1500921ca2086c0db0b6206642708e15054602b43948075004d02b604d80ad1c86026c726846b0172036c6f8810d1c82238c2588e3e823f026c5a5410d9c8616c406d8e1519a201fc30f846b169602e425882e71c7e012418440f98b62334434a40db8b62036c6688e150136143c0568aa481b7039470a809b13563932058c09b015b393423b847108d60394724879b017102962d88e1519a21e2a03fc09b1c9901ae6f88e2b012a385202dc02f0289016658f808d118d00be0058617257a00bc035849f29e64a0c92384e900b6016417584f9014a02b403f40a5814a02c43138565065d02c618d842d160902961b28af680ff01fc4f5817a80ff4d942df4059816213e4923802f00d64a0c02c80a5076a04e407c807f02d902c6017806b25062ff40e684f9014b4a0c0f98a5900b1016e017806b250605441d884f900b3027405280512506491c63589eb0082093a017c61700b214740528141097a046c091928303e614dc08f804100160d2c017805b01620d5c37f40b3892a2a2421683048163247421081dd02a207f4550405ba386214c658814d05b2108407a8d88805f016430b84bd0236048c29b834b013a4a0c005885323d60104923833b2386248c19a802f032e054202cc617035e185c02084bd0282046c09186550a6e4a0c0f9800b10a61ef40a6891d03ba016416c90330dd2059c387803a80b3322c6f183e8801f002c5bd924704ae281453f808d0b562ddc04e92c716ce283c0868b7f121a2df42b180591b9a187c00780dd0e721d043fd882d0bde12a42d8837511f62de2007cb7d0b562ddc5bd809d258e2d9c0868b7f140a24349238257141e29fc046856300b237342518647036a06e4007873d0e761d043f88751105a12042f7846308b6486a007ca05016202cc0da810d16fe2dec04e8b7d0b562ddc9638b67121a491c12b8a0f14fe02342b180591b9a188c310861f184a0614251864701b6016c0d6882d27fa17bc25485cd0b9e14cc2d8875f0f3223ec007830316f210e427581eb004106b60468757030e118c22d884080b3128c323884510861d040c3882901b6037421c843727fa17bc02c805b01621c8c2e685cf0b661d720c2c08d0c4e04441a28dcd108a1d5c3a0918c821b53cc5bd40fd811a0142073c0fd0309033e57a927b15e102ee0678421101a0fd405d858906ee0a5426a40bf877206fc25e81bb032a049406c8007008e0cc400187070cfa002c0ea86a912be043417d867d096e039c0ba84bd1a6a17949258ab9168202fc14940e78772212407385bf0582260a086c047037e0ee425b84bd000e065400581bb021a06b408881d50d520494001870701ca212407393e7085a06dc2218d9283ab0494001870715d5070600183d8837f000c38387a7077204940a588490d0106ee0dd842d03b106ee0ca81ad170a044425b8b8b024a0364151849f000e011c19880030e0e2bac541952309d2023459481810ea61d543f8873f24c2498c948839517024c7c55f41ad824a03640ca849f000e011c19880030e0e289425b95231482291c50882fb06e61ed43f880211492110c12b4195897e049404b8195035a282438381a9000e000c0928aeb09d203140d8c00b162d03161c88af50e0a03120d6c195012e12fc092804704e20d342698265156a28241c88aed13a62c5a0d4c00b09a506565308097897e127c003804700061c1c1a8818d032a06a413b83d9012e13a432981ad08862a720d6caab14f229b40dd8aac8353011c2e58125064a0d5c198858b092a0e8c6408a82832b0634023835106ae12fc003800307b2002c16b819509561bfc2f2854b299506560238357024a001c0018707113e1c2422193f515b21bfc2f2854b01d10636005810c830b1c1c20686be808f000c023837a82bf47b48dd81c1258104061388100812f115404b41498862199a09fc4b5232d04c60f281ac825f08dc003411f8bfe1342082c0e30619029600680a481ff038c2c0403180623ed2002c0e30009035e15180d681fb12e400340e3a48e001a065c46f08e902f60058520812f24ac21d4095847616ea039c549000d01b619e8248809341042934039801a00e2023d4f3000d00be864802d88be430a014c24f0435007e516808d068d00760f081da800f17fc01480070196007c34985c10b8e0074a75849d0dfe00b43538ca08053007406585c1000e171c24e85ff003e1bfc016802f0d6600a404a91d72412506416c4029805e1c1c06585c1000e171c24e80290bb64ac2014c0cb0b8e012401786b30e0e00742e08007093a17fc00f86ff005a53ac01482a310a6176c16c861320664c7c437894709b64be42a5804712021532024c02f0d66007406585c1000e171c24e85ff003e1bfc01682e0805f17fc065801f0dfe17042e3800708ba00a400e849d005a1b0c017813f03ee12dc273402f803e00741ad80d906a20cc406585ff0dfe17942e384af0b82001c24e802d29d600a415183b90b1e00bc167854f008e0f1405e84e508c210f4a3a83790f721ec43ab87a3032a154417f84eb1999011e6918d2524de219c283402f800e12d40a5402d8d561a7c09f8554803f44ec00ec00701961704040801f0752)))) (q (q (ReplayFast.packedGroup 6 0x8040638cc10d36212c16085111d46181422f88f881f3088c1008bcd0cce00cc04d812b0faa548c11680d1a5da031e0908cc080632edc023814d176e161c0018165040200c40688707012e1a1c3d382190c9e031c8f983d704de0632068c097029500c60a68bb70006059410080330a2e00c406882b3194e3dc40d782831dc5034615685b30066034407c8247049a126c9b940f98066012407c8d4d1f2103e6019804901f235347c240f980660aac7098d4d1f0503460a68201194e03ec7b881af26e6532a018c35d0066000c100809b01f23f0c7c78e211ff20aac1fc80311fe20c6437688490faa034448040f9840200cc04d80f9217e14ac65380fb22de03ba07cc03304020b0415a906f194e03ec8b78cc0813703e47e1809b217d05965db82010381057e16e82b30065052620c88728257003439b913b2219044e3fe810081e30b4c08040ed800603ae15e82e10065035602d870d069a1a4c00386c101aa056c98040d5917a000c0a440c58efe4b9a019c05b006502fe1ef9241088613f458e81650b3a4e72054c003088500ce01980bf0152003406284f3019f163c09240c583ce44fa054ca61017e033c1c881e503621c1406a833106f21ee43ab80330152001c5048235018a280427481b502f2042c0a58195014213ca06ac033017e29840d880a9000e011c279920f24961b9c953815b09d2031450440bf81da0e449848a0903c2298411a8371036202a4948926d0e722bb43c38063a3361a4c0af4033836202a41c880bf156a174c05a8033019e1c140f292fd291e16341208a60806705a40a58195004e05a40f88145025202fc0d88ab50ba60e446428ae710ee48043f58b130c9a0bbc02680b50296127c072803301522c1c09580630e5e06843a4866902264e5c07880eb0f2a03540c3412ba77a309205fc265072206c4067893f0f721d043da87f102d2052c24f80e5004e02a453080bf160e0ca457d84b516262c3c323932d08c606b4240847d025608ea0b4c1b101520e440d480cf127e1edc414816912c22ad20b4c391036206a4067893f0f6a1fc405f8b07001a05a40f98b09263e547c05d8395098a2f8a0f9c39103621c0450480a9016e280453041a9801a28240d0c265036202a41c88ab514c2274c40b8aec82d302fc5838169034202e40d8800d0152298411f82351db1068624f9197111505a61c8800d1412078408581b10152033c382893f0f721d5c5308285046a48b450040bf8b1e05a405f80ce82d32bec2868b13032a02e4250818c817f0e4457d8371017d03b61328ab4815303b40d480a90b1e2c1a076c0a929e62c1a054c05b0722016c0548007160603b41ef81688153016c05481a1019e04fc0d441a180b603b40d480a92a3e03fe1b8814c8153016c58a80ed085610b43318b1301520dc42628b0f01fe053421083d3099600e450440ff886a191c3ff88010fe21e142408021295e06e41ca931f073a096455a40a9819e016c5898b151606001c3808663098a2c3c21a80ff0c3e1c34082866714122bb427582750b96174c2f58a63156a02a487f40ff80b62c0c00380ff020b142401c840081ff016c5878663098a2c4c3238b150e02282427580ff1122204207fc05b019e1e1c4b340e399421b02053cedd1e0a3aa477f8df90582182a050d20f24960094905407783f601da02dd27b0c2e491c45e81f30e16491c292809d09f2016c0e9928322be00bc31f8041068617a40d589ea80b71c2c8af805a80ef1abc5424039a612000c12283af01c600e403b850118ae537c1f783f11a2202f203bc245075e00e48cf92a9034203fc03b840f2342029c8a88104807314240d080a1007109168de800523bd04160508105248e0acc581403980ee00e2100c12f015a01ce003823723860204023870b008215841cd94650a7e164403982010d263282040c245000e08dc8e18081263e0532122c00729e6176a11bc007046e091208bc2a3022e49bc7f28f8b087e3f4a122c00729e609ca11dc03302261d1c8b64239800e12ec139423599d60e420e4c36f0392370a117c2530299029621683628017002c05240b3801602ca096c00b025902ee00580ba8153002c054410980160422115c00b0b85088e00583928437002c2a2421380161252108c00b0a85082e005867a8403002c28941ff80160e8a0fec00b09f501ce005807282a3002c0a841fb801651820fbc00b10a507ae00584e483bf002c26641d780161572076c00b01d90756005846083a3002c21e41bf80160fd20ddc00b14ad06de00583e0835f002c2a541a580160f120ccc00b17cd065e0058bfa830b002c525417d80162d020bdc00b066d059e0058b8e827b002c6014139801625e208fc00b18090436005830081f30c2c34e8ff8814704f42b440398072028a073c00301cd036e6fd8e81048e388a058c18901b102b60fd8006814b12542a28a8b08560d4a04dc2cb01c901fe15181270091009e0138e4b02fa026c7268e4908e2009c725800700fe37c460587c510163594072920324f600ba03fc0271c96001c92385ff00fe020420987bd032d01fe70a809b1c9a3924238806b85462a92013c0a500d637c40138e490aae16c470a8cd100fe11c460581d10e521f0c71a82c710360b8c8a1831723be3902052ce15014a0b8c12280b10f15029606d8e15004e39242148e2b034a) (ReplayFast.packedGroup 6 0x1e605b80631701013e03e802101b201940a68005093e2b5c38283790f6a1ee43f8875700c612fc25a8be917be191c02781b503722e946238178809f191c4ac80d906f21ee43ab87b5107e1fc41009249009e13a4065867100f22cda03ec02101b201940a68005093e08040bd81d9027212fc25a820b025a047c0cb87b50f72191c3f8883f0eae018c0cc80b72492013c27480cb0ce205f403cd24b01424a9a027c919029a00141dc8ba5030206cc0a9810f009e120a032c22b00c60c9c5c28ad717b9018e0a68071000900860a680050976146c0a680050042023425d84bf08f612d424f834101b202340478089007f191c0a68005077205ec18383bb24561ed43d887f10f46246401f80270097154492586f109b2483c13c813311b60fa4168838a807f0bb440a804b090500860a680050772127c01f80870116095c03180d90a36225c5128185245612fc25a87b50f7211ec52387f10e821f7c32389190042075451f80df009e4532010d239017629240108a1080c7053425d8004807f12ec188402381de3304335847e800b018c01f80170cc614dc1328023000a08049ed854d189605a409d824700a2141c25383c91429018e01f80170cc614dc00180630852379c18b815e80c73dc4011800500c6098c0e681c500ca1532031cf71007e008c002825f0a9a2d64051870e807f008c00b8201000600fc44686d50cd60aea01fc017000a008c01f800301d602942a6403f8006080467a8d030d320f340614023804600fc0318003047e0b82031c03f0046005c331821f000614dc319803f0046018c001821f08f20a8c0028f7123ce06ac552898280c7008c0c9803f069e087c00b866303ee000c6e48877024900fe011823f0006005c331853703ee00cc002815f01d601e47b8805b030d008e03180230066000c00b86630a6e07dc002825b007e01e402483c907cd01e612e8317047a08ca01fc0330bfa443c03e80ea8047000c01182e104021e4412d818d00b600fc03c8289019901e6001807880fb0c844804079831a0b8437489008047008c031c1a10009008e00b86630a6e096c6458901002e198c29b825d04b6000c0fb800502be060c592823300460a8409d842500ab000c10084051306054402893e903560ffa002c2650009007e1ab8032800b016c02a8b9d002e198c057808500b608040318407003e001412281bf035e099a00fc05b003d018e02d8509003d015602a805b055a005c33180af173a018c274850909fa0364a0f87b90eae03645d9809f242628b2031c05b00c6015400b8663015e0d1c02d8017055a1c04098893f18022e9a031c0551ee2108491c82ad00b6091400b87011766027c5168157159a13ac5d6405580b62dba01fc20103be343200bc01729e6018a018c22704520fda00bc079029a01540318031002e00cc06782f30e0e000c28b835d0afa161c01f81b70a76020a01fcf710bca08a4224401780f2000c00b80632a460534018820118e601f416e814b0d0a19f425b80f50e1e11341d780f1036e0efc77180c30f0600fc86d407d8006080463980790546018c0a6825300aa0b3c03e8511032a02e450a8109041e1d9c3ce81130c5640a41238eb48227080484382471da504267c68203009a042200bc07900c605340188201093e005c4368263029625941e583c7033d0426370821481e301e40188201075e06dc134407d88ae087c63085fa80f301e4078812b034200c203cc00301e201540318713021219f4189807900f9042603187130f4e3184018826518be0a1a078c00300c6548c02a815f00c603c41aa834906fa1c4c0188201023a04240b081d306862a8c36784ab04ca27bc0dd88bd083e0fec089416180aa0df40a240f180aa018c01982b301e2072c298945681e3018c02a837d0e2600cc1598161006253cc0c38f7102ca186c0784187836e370a0b2c05506fa018c38980330566058401882010afa05944388a5b03ba22b406a93d113dd059621781d30a6245e414e829b021214bc2ee82f080ab061c0b280630062000c3e080eb031a31840a6804501f6081448f886100aa15320c3c18702cb018c01882010f22343412183cd02ca22320c3c003047e03aa0b2c0030f821a140a6818d04ba13241b440a584b6015403a406380620804031814d00b602940b2818704b6000c07589651a19061e10086a482cb00c402d80a500c605341008187035221dc00181f702ca098c3788de31b86532c9258033033a126c81b41658062018c02d80a5030e06a4001815f03ee14dc0a6825d062e379c119823d06b605920d4c14d001a1c2429b81a104b607a20d0c20120f5061e018805b014a018c0a68201029606842a68c4b030e494a0d0c14b00b600c4052818910aa25940b2418f86a200ca0b5c20101d61c240a1879104b60edc0ee823302d6536c0c6c2d9221e00ca02ac18f10a2015426341878852115c7b88caa82d308047478cc8827753ac387936500362c8409d416580a2016c23d41259546057a031c26500c50296052811e80c7016c1b1803100b64c2456d811f014a11ec52681e113a64a445b28739069a018a018c05b176e049401841218a560aba07cc15f10ee29d2018cbb70402000c01882650e261f0411180f9179a199c0198165024204ac24d82b32a460a620b2c0330402199c11181ed040e06bc1f341218066)) (q (ReplayFast.packedGroup 6 0x223446083f9048501de012806384ca01b2027c26500c90096046803f009e018c4b3803f06ae0094019805102562222031c08d009e015e01f8007000a0144386805706ae00cc0958dc280af1b043478056809f00fc4b3816f000e00fc0d78077000a303400183570066013c03c849b01f6018a03cc70d0c6e0a64378924a80ef000c333407183fe0572037c1db22762a0c109804700de111c49f87b90e821ed43c98a6d029a0794558800704f24e5c97281b902522aac26e8325261e0a44038835f095d01c644083e9123a0c84038890109e202e41d38d6a80e303940a58171096a07fc06e406fa276001c09982f9241e234c373815b261d01b6964800703e204fc2c789672276205c02c81c300da35a4037800301f101be019801525da000c037406d80660164007814b0256000c068406580b603fc55f896701fe2afc1a6806500b6294a032d13b03e20194033c13302320512032c05b00ce01941b68adb261227f404681e1227600cc55c82cd07590196331806480cf016c55d40658b1e005a02ec0b9002a039202ccc8500a700548c1402d806634e400a80ea801700fc005802d164a0eba024c2a7017100f601f800a805b0ee401f814d0842086a014d455082e101200ac02d002a003442487d5005208fc019803d0092014c25b936480a7084c0fb838d00064d9421694eb0391012611f8029001a1f544248015007a00cc33181f700064d9494194eb03fe072201ec03d006500b600a800d10921f54014823f006600b401ec201000a005c331800326ca53ac29b81f704624f1c063402da6ca4a0c5484015801a1f54014823f0066005401e802d0006017201ec201000a005c4f7866300cd00b600a8029005a07dc03293c6805b00a401984bd2a4607fc8908082802b00b400a800d0faa00a40a1803300a6016401e8a8d00660124534806580b636fa02cc017007e198c0fb87dc80a7014c0028017007e198c0018067009d014e9078a8d14d200f4024ca930006189c17e801a807b12f4548402d805200cc093802d0cc612f400b81ff00060f9a016c029001a050c28c8127047e00cc001853700fe093488792270472031c639832500ba01640b940298052003c25d8a9c805300a425d823f005a0ee425d8007029e014401e838f0f921ccc0078b1f079e09ec70d402d801e01c40e840298976001c11f840b00521aec0a6837f001a1f5425d8007001e0ee411f81430066101440b8443005a014c6398049049a2bcc1f34053801a03ec53892ed02da0522016c03303a207f41f34029829a050c8f6401b937e0b12004c06512ce0ee400d81f70006063402d86fb00da00cca759033005201dc0c5802d001203040a6402d85c60f2c8624029877207dc032801b0006016c03694eb0df600cc8198123026a14dc100800d12ce00fc0a180290012256c47590c90b3600b2014c2bf0df600cc0c680fb119e058c14781dd00a24d2c03d8052803701941dc8967007e02743c58983000600a49b294eb010d00261dc806500b600344b3803f003600a40d380510a06006c0d380510a220ee429b81f70df6001c5bd8257066a01b41b0817712b60fcc0298c4b27b614a457787050b9a16542cb800921ce43943328bd680a71bec00380530db2260c9f385bf27d21244733821721b1014e45d8c7d0a1500a61dc81f700ca1bec019805b000e31cc0c6800d12ce00fc036895b29d640cc03c807d0052050c02988df0642021c74f838905ee1d2c876845f21f5021e28388ec80fb4f6c03b878a80f3062c03a897c80ef24dc1e585b680db1bec019817f098204540f740658772259c01f804b80b607fa016c02d17c100fe002814c8073129c193402183ae03f412b400f8072008401f814d0402000c00786e701d6063492581410d2e151c0b5400f807e0f3c001814d00424c6425d825307720cc41ae800f03aa045a010c4bb007e053400183cf263e00e4032833106a20084007803303aa012c384805080cb0804075870902821e44114816a80c7080407782df05863302027c20102be04ac063403f8976163c027806302aa0cf41329309227600cc0328adb07da00fc23d8bf500da04441cb406584ca1c3489d89670006205c0e18033009e018c19e93090402019422180790c4e0444473812b00ed01e611583ad064e230c5f74065806622f4243806480ef08040774065958a027410e86271d99018e40b804f096a0e2c5b2808d16aa44ec5ad80330c4e04440018b5b0e1a2d7c100844311ce2d84635812b086a3bea027d309009e205c50d404fa6120614188826513fa4b9c3c087a5043a1c341008257009e065405483391491013e9848185096a291c13289fd04ae0c4497387850ba60d9c3868201149a1c04323913b12ce11a43458a4909fa110c05f80a100ed00fe0f084bf06c500e6984814d0072003402740398072108402d803f03ad013e076835b0066012e0018dc2807f0804082400f81b200840a68005093e019403e800f060e12fc25a870506f20d8c1a087b50f721ec432387f10eae1e8c01f80cb009620aa01fc30706f21ee43ab8363159a06040a9810f007d003e03e802101b201940a68005093e013c25f84b517262e2c3238079010e018c0f580dd10b21cf40d9815702aa1fc42408b8d169a003c21984fd267d021e06c814d1b2a003c91c81eb170203743a0882d020d) (q (ReplayFast.packedGroup 6 0x136114806480970b3c0194049823600ca022c1230065010e0008f8a807b00047ca403b80023e3a01ac0011f0900be0008e20805300047f8402580023fe200cc0011fa5004e0008e1a80230004049815e801f00fc548400d807e0152004c03f00e2084a000c00105460564007800d0012000c0c6815f085204ac1d7803d0025003e001800d0012063410f815e801b080400683b907aa0002006c0110012003c02180010546000c639820f0ed21f1c3b0878902be00bc004815f0086003401381df1c4e39c471b801300c209fc73484b11cd9004602d84050816003c2b880290012000c0af818d001a009c0008011002607fc50a80db0cd6005a009c00d00020a8c73880e11cd500460cd83430286109c07b81dd09ae304a007c00f00860004151800318e6083c3b0876d001a00440a880b304c21bda008c00d004e00247138e5d070238da007c0010546000c004815f001a49bc5528003081610142a68e5f099e0a04007809703ed003e8fd8c6b037a07da006c201006a0004151800d000631cc10787690f8e4ebc0078c4a801b0004151926f00220024006800f008231cc01a80010546083c3b087690f8e1e2402089210792408c87d908100c209fc87684b121ed0046007803500020a8c0208c73041e1da43e393af12f64fa2007c001054649bc008800d0026000c1dc800f000a094c01a8001054650ec3b0876d001200941e580b91c52006483f400f801206341dc803500020a8ca1d87690e6a0534111812b06fe0d2400784670639004e2a6801180020a8c937800d006a0004151943b0ed21f1c1dc801104a600140098025154a00ec020902504fe117c81084b1203900ee2ac8035009a0e642968aee804b0ee402540138022094c01a8001054650ec3b487c70ec21db42ac83bf12f60004151800920363f3c2f8801320ed0066026801385ca0852008c009008206340a683570001003e00780110796025482a4011812233fa007c3c900a10036004800302bd0006019800f002a0004008812b0019004601980090022000c88740118066003c00a800100220036001800c8023005400484290191003e0048098801b0024126812102060f0a005c00f007d0026006800900660804001800b00a603ac0228126801b0024001800b009203aa004c00b00060a8c0048011000a0ee4007800d04020624012400d8402223407982ba8013002c00182e101f60044132803b0246003428f8013008e002400c805705223a9c27a40578006002c008826500760b84009804700121ddc02b85070d92016c03740199526006453e8a69151a02e4235805e8013002c004401380220994005800305c2247401d82a304a608fc48080430dd208241d787690e62011c02e8013025e0f3c25d821104f6088202ec3b90027016c00940578eee25c4392403b8022002c00182e101f60a2448e924b2a46048c09986f110c200ec05686e68077048c0a18901076e31fc01d83cf0a6d01566b58070805b127c020802c802706bc00481c713910046008800b0006004c0198015000201240a6812b00a70aec16086d4809300cc0218015000231cc016820d0ed2012415c82c7004e404c84581ce80931f1c39882e326be0f2c9d49018803747b43739484802744ec0a6401181da002e005801b00220994009855300da07da009c00b059e014a008c00b059e049c009804903c6122c001801b002a00cc06b810b002201541378507198101560198a67004e01744b883c080930b3c18b832d0465004602494eb00160b3c0938011002a0ebc61a40498036002c167801503ee349c18b814d10aa4a3c925401b80160b3c00a80fb00063184a9187071141002e0a58041029608dc00d800b18e6175402480d5163e003c00b93090cc6126c0fb83d5053d01260a68253009212ec1e7800f263e083439281d10ec215bc9f8856c809300fc58f400b80360ee4042800b01aa012403580330a1e0f2402d80570f15012675f8e09079203a2005c3b9001601246e1803280930a8c1dc800b154a06ac4ec80e88037080400d83b9009201a403987250a1e0c2c04d8247062a3aba024c3b9001e2c7a00dc0550546143c185808101ca026c1658edf048e006c1d280488037091c1ff801b13b221d2039c069194501560a5807324de1754639820f0ed21f1c019805500ee25fc4ec80751549015601f800500aa41ea03bcc7310c626ac2df89d901d238243a6897680ab0d241be837f18be04dc233805480eb03a4704874d0bd101a637983c31a01009663980eb00ea068c6a68d02804301e403b814d00060094007808d000e05bc034807b1bc6039c053807d04b601fc1a891df0ee61024010407f8066329c126407d875e008a03dc06900f201dc0a68003011a01ec7b88421164a477c126818e80f7001c0018069004a003c04680a70b1e01e435a816f0046001c06980208047001c01181a524a501a603c833100ee05341298003004a003c1dc808d000e07840b788bd093611e403d86f10dc6378c2f2844309d230d4639858f07a20e540a5810b08ae4dcc0c080690546475c3a787550ea249bc21987db0ff61df43d9824b04a2166403e85b5103244e4112941702ce353c09e407da29a48ac5c0407b82de01dc0a68025001e01ec0a54079800603ac0b78007011a00940018077028e0534007807900f717ec12a40798576) (ReplayFast.packedGroup 5 0x16000400391af0002000c00b8663000a00240068967102e01d40078387043a00f2007c0090006005c003800d007202e2003c05b0002000c0038015002e198c0028009001a07c44b3881700ea019c43b807106560e2c001802b000d00360008003002e002400382fd03e2205c033832a80130024005c0630001002602d800100064c240108817030a00040109309002e00145168a1b018a3742001c05b03b60004031800112ce000c6b58009000602e4000800715620bf402c8a6c801300041be8003009e001c00a8001016a084c2e9836703fe2ac49fe9309069a208c1928d1b003a11b40948144800700043e0800903fe000c000837f2a46001c343864f03910026000850d0202001c00a80030021001e02d80070006000400f870d0036199c019400180b6001c000822f0012000c0c48c730296215400585890b1e009c00681331b7601e402680bc801b299c02f8021142601a2005c03f0426002c00480b1045e017403d800c8017002442a8189000608bc000858718c2014402387070062341a004c00b00020054020800f096a0022007c001005a0054020815f10ee48040148187006a0ebc16d806080130044553400180b6001c004822f000631cc0a580450092003c00985890afe009c00c818d0dce492c2838001283201b43bb4019800e00240a5800318e6004c013800f008a0624025818f241e111c00c8021004607d48ef84050665008e00481890296042c0078007000631cc00980270662063c025920f0a0e111c00c8021000210cc012822f075e01bc01186e31bc6021445e844309d206043a787510ff61ecc1c5941705ea4d4c08640198012001c0a5818f008a062400c81f523be07e200cc0090312052c0078007000631cc00980270096483c22383b9075e07541348d4d0085004e0078009016208bc01f85370426003401d8076801f00242c7805d001d002602d822f0016127c00483b9079e01540e880130086006414b8c1b006e26b2004c22f0016127c017851f032a14dc01480090077111c0298056805f13741a18057001d00a60058a90804b00ec014802f07f20092029d4eb1d9e4d94039805323c900d60ba806a804f0ee40138d4d006900b6151802c800b001403240678546019a00ac2a300290166151805880f702bc032403180620192019c0e3006501e6151811880ef0644019407584a6070a039c70f00c9000600080aa80e30a8c53a406f80ca0fa4019406d9d4e0192035c001279501a61518a0a80c30a8c653405f8546266a02ec00127b5015e000898280ab4c7c0324053851200ca028c26300c9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34409 : (runProg 6 (evenMask 217) (s34409,get4 s34409 0) p34409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h48 h76 h84 h86 h88 h104 h106 h116 h126
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s34409 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3738,(R Z7305 u83 83),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5103,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5864 u48 48),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u116 (R u88 Z2903 88) 116),(R (R Z6736 u68 68) u92 92),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u65 Z239 65),Z4038,(R Z7616 u104 104),(R u65 Z239 65)⟩,⟨Z1256,(R (R Z5366 u86 86) u106 106),Z1256,Z1256⟩,⟨Z2212,Z6082,Z2212,Z2212⟩,⟨Z3109,(R Z6883 u68 68),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z447 65),(R Z4498 u48 48),Z7836,(R u65 Z447 65)⟩,⟨Z1407,(R (R Z5552 u38 38) u106 106),Z1407,Z1407⟩,⟨(R u126 Z2384 126),(R Z6227 u82 82),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u63 Z3269 63),Z7030,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z696,(R Z4716 u48 48),Z696,Z696⟩,⟨(R Z1655 u92 92),(R Z5728 u48 48),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u116 Z2684 116),Z6502,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3538,(R (R Z7173 u82 82) u83 83),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,(R (R Z7379 u83 83) u104 104),(R u65 Z27 65)⟩,⟨Z1046,(R Z5139 u38 38),Z1046,Z1046⟩,⟨(R Z2027 u104 104),(R (R Z5966 u68 68) u83 83),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2968,(R (R Z6762 u68 68) u82 82),Z2968,Z2968⟩⟩,⟨⟨Z291,(R Z4258 u86 86),(R Z7662 u92 92),Z291⟩,⟨Z1287,(R (R Z5388 u38 38) u86 86),Z1287,Z1287⟩,⟨Z2244,Z6126,Z2244,Z2244⟩,⟨(R u126 Z3209 126),(R (R Z6910 u82 82) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z497 76),Z4542,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1490,Z5596,Z1490,Z1490⟩,⟨(R Z2502 u104 104),(R Z6280 u83 83),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3324,(R Z7055 u83 83),Z3324,Z3324⟩⟩,⟨⟨Z719,(R Z4817 u38 38),Z719,Z719⟩,⟨Z1797,(R Z5759 u38 38),Z1797,Z1797⟩,⟨(R u113 Z2732 113),Z6595,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3587,(R Z7198 u82 82),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3861,(R Z7432 u92 92),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1086,(R (R Z5174 u48 48) u106 106),Z1086,Z1086⟩,⟨(R Z2109 u33 33),(R Z6008 u68 68),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u126 Z3009 126),(R (R Z6821 u68 68) u92 92),(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4308 u86 86),(R Z7698 u104 104),(R u79 Z331 79)⟩,⟨Z1303,(R Z5466 u106 106),Z1303,Z1303⟩,⟨(R Z2289 u106 106),Z6155,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u126 Z3225 126),Z6937,(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4590 u38 38),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1512,(R Z5647 u48 48),Z1512,Z1512⟩,⟨(R u113 Z2531 113),(R Z6324 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,(R Z7100 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z742 79),(R Z4859 u38 38),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1823,(R Z5793 u38 38),Z1823,Z1823⟩,⟨(R u126 Z2787 126),(R Z6646 u104 104),(R u126 Z2787 126),(R u126 Z2787 126)⟩,⟨Z3633,(R (R Z7234 u82 82) u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3998,Z7484,(R Z164 u20 20)⟩,⟨Z1171,(R (R Z5336 u48 48) u86 86),Z1171,Z1171⟩,⟨(R u34 Z2145 34),Z6043,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3068,(R Z6851 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R Z379 u24 24),Z4426,(R Z7780 u104 104),(R Z379 u24 24)⟩,⟨(R (R Z1340 u82 82) u92 92),Z5511,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2343,(R Z6192 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3249 127),(R Z6985 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4652 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5698 u48 48),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6442,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3488,Z7144,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z760 15),(R Z4894 u48 48),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1900,Z5825,Z1900,Z1900⟩,⟨(R u127 Z2849 127),Z6683,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3690,(R (R Z7274 u82 82) u104 104),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3745,(R (R Z7334 u83 83) u92 92),(R u1 Z8 1)⟩,⟨(R Z885 u20 20),(R Z5111 u48 48),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1975 u98 98),Z5903,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u49 Z2932 49),(R Z6742 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z255,Z4138,(R Z7634 u92 92),Z255⟩,⟨Z1262,(R (R Z5373 u38 38) u86 86),Z1262,Z1262⟩,⟨Z2219,Z6095,Z2219,Z2219⟩,⟨Z3124,(R Z6889 u92 92),Z3124,Z3124⟩⟩,⟨⟨Z455,Z4514,Z7845,Z455⟩,⟨Z1447,(R Z5562 u48 48),Z1447,Z1447⟩,⟨(R u126 Z2394 126),(R Z6232 u82 82),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7038 u82 82),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z704,(R Z4764 u48 48),Z704,Z704⟩,⟨(R u34 Z1727 34),(R Z5736 u106 106),(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u116 (R u84 Z2689 84) 116),Z6510,(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,⟨Z3553,(R (R Z7179 u82 82) u83 83),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R Z7390 u83 83),(R u65 Z31 65)⟩,⟨Z1064,Z5146,Z1064,Z1064⟩,⟨Z2037,(R (R Z5983 u68 68) u92 92),Z2037,Z2037⟩,⟨(R Z2986 u62 62),(R (R Z6774 u68 68) u83 83),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4274 u86 86),(R (R Z7671 u92 92) u104 104),(R Z297 u86 86)⟩,⟨Z1291,(R (R Z5400 u86 86) u106 106),Z1291,Z1291⟩,⟨(R (R Z2264 u12 12) u48 48),Z6136,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u126 Z3213 126),(R Z6915 u82 82),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨Z512,(R Z4554 u38 38),Z512,Z512⟩,⟨Z1495,(R Z5604 u48 48),Z1495,Z1495⟩,⟨(R u49 Z2510 49),(R Z6291 u83 83),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3328,(R Z7062 u83 83),Z3328,Z3328⟩⟩,⟨⟨Z723,Z4823,Z723,Z723⟩,⟨Z1808,Z5766,Z1808,Z1808⟩,⟨(R u113 Z2743 113),Z6608,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3594,(R Z7216 u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z88,Z3866,Z7439,Z88⟩,⟨Z1096,(R Z5183 u48 48),Z1096,Z1096⟩,⟨(R Z2130 u106 106),(R Z6016 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3025 63),(R (R Z6825 u68 68) u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4354 u48 48),(R Z7717 u104 104),(R u79 Z341 79)⟩,⟨Z1307,(R Z5484 u48 48),Z1307,Z1307⟩,⟨Z2304,Z6168,Z2304,Z2304⟩,⟨(R u126 Z3229 126),Z6942,(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z4600 u38 38),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1527,(R Z5656 u106 106),Z1527,Z1527⟩,⟨(R u113 Z2535 113),Z6342,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,(R Z7107 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z746 79),(R Z4868 u38 38),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u34 Z1831 34),(R (R Z5799 u38 38) u106 106),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R Z2802 u86 86),(R Z6652 u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3641,(R Z7240 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z194,Z4010,(R (R Z7571 u92 92) u104 104),Z194⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5342 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2149,(R Z6056 u92 92),Z2149,Z2149⟩,⟨Z3084,(R (R Z6863 u68 68) u104 104),Z3084,Z3084⟩⟩,⟨⟨Z406,(R Z4456 u48 48),(R Z7818 u104 104),Z406⟩,⟨Z1349,Z5521,Z1349,Z1349⟩,⟨Z2348,(R Z6204 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3253 127),Z6991,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4662 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5709,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2607 49),(R Z6459 u92 92),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3495,(R Z7154 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z786 79),(R Z5074 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1911,(R Z5833 u48 48),Z1911,Z1911⟩,⟨Z2859,Z6712,Z2859,Z2859⟩,⟨Z3701,(R Z7279 u82 82),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R (R Z7341 u83 83) u92 92),(R u65 Z19 65)⟩,⟨Z889,(R Z5123 u48 48),Z889,Z889⟩,⟨Z2001,Z5939,Z2001,Z2001⟩,⟨(R u113 Z2947 113),(R (R Z6749 u68 68) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4156 u38 38),(R Z7641 u92 92),(R Z270 u38 38)⟩,⟨Z1268,(R (R Z5378 u48 48) u86 86),Z1268,Z1268⟩,⟨Z2230,(R Z6104 u82 82),Z2230,Z2230⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6899,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z478,(R Z4520 u38 38),Z478,Z478⟩,⟨Z1468,(R Z5569 u106 106),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6246 u83 83) u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3296 127),(R Z7044 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z710,(R Z4791 u86 86),Z710,Z710⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5747 u48 48),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u116 Z2694 116),Z6526,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3572,(R (R Z7187 u82 82) u83 83),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3842,(R Z7416 u104 104),(R u1 Z36 1)⟩,⟨(R Z1072 u86 86),(R Z5157 u38 38),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z5996 u68 68),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R Z2990 u62 62),(R Z6788 u68 68),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4282 u86 86),(R Z7676 u92 92),(R u15 Z302 15)⟩,⟨Z1295,(R (R Z5413 u48 48) u86 86),Z1295,Z1295⟩,⟨(R u76 Z2275 76),(R Z6142 u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3217 126),(R Z6921 u83 83),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4568,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1500,Z5615,Z1500,Z1500⟩,⟨(R u49 Z2518 49),(R Z6302 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,Z7071,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z730 15),Z4836,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1813,(R Z5775 u48 48),Z1813,Z1813⟩,⟨Z2753,Z6628,Z2753,Z2753⟩,⟨Z3614,(R Z7222 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,Z7459,(R u1 Z104 1)⟩,⟨(R Z1102 u24 24),(R (R Z5320 u86 86) u106 106),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2135,(R Z6028 u68 68),Z2135,Z2135⟩,⟨(R u127 Z3049 127),(R (R Z6832 u68 68) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z349,Z4378,Z7725,Z349⟩,⟨Z1321,(R Z5491 u106 106),Z1321,Z1321⟩,⟨Z2327,(R Z6175 u82 82),Z2327,Z2327⟩,⟨(R u63 Z3235 63),(R Z6964 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z618,(R Z4610 u38 38),Z618,Z618⟩,⟨(R u126 Z1533 126),(R Z5665 u106 106),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u113 Z2540 113),(R Z6402 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3452,(R Z7113 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z750 79),(R Z4874 u38 38),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u104 104),(R (R Z5807 u38 38) u48 48),(R (R (R Z1866 u68 68) u98 98) u104 104),(R (R (R Z1866 u68 68) u98 98) u104 104)⟩,⟨(R u63 Z2814 63),Z6659,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3651,(R Z7247 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4018,(R Z7577 u92 92),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5352 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u34 Z2153 34),Z6071,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3094,(R (R Z6868 u68 68) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z415 1),Z4474,(R Z7823 u104 104),(R u1 Z415 1)⟩,⟨Z1383,(R Z5533 u38 38),Z1383,Z1383⟩,⟨(R (R (R Z2372 u38 38) u48 48) u62 62),(R Z6210 u82 82),(R (R (R Z2372 u38 38) u48 48) u62 62),(R (R (R Z2372 u38 38) u48 48) u62 62)⟩,⟨(R u127 Z3257 127),(R Z7017 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z688,Z4688,Z688,Z688⟩,⟨Z1606,Z5714,Z1606,Z1606⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6470 u92 92),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3505,Z7159,Z3505,Z3505⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5078 u86 86),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1919,(R Z5844 u106 106),Z1919,Z1919⟩,⟨(R Z2883 u24 24),(R (R Z6719 u68 68) u92 92),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3719,(R Z7285 u82 82),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R Z7352 u83 83),(R u65 Z23 65)⟩,⟨(R Z941 u20 20),(R Z5129 u38 38),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2019,(R Z5959 u68 68),Z2019,Z2019⟩,⟨(R u113 Z2956 113),(R (R Z6755 u68 68) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z282,(R Z4174 u48 48),(R Z7656 u92 92),Z282⟩,⟨Z1282,(R (R Z5384 u38 38) u86 86),Z1282,Z1282⟩,⟨Z2238,Z6118,Z2238,Z2238⟩,⟨(R u127 Z3164 127),(R Z6904 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4532,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1479,(R Z5582 u48 48),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6270 u83 83),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3317,(R Z7049 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z715,(R Z4809 u48 48),Z715,Z715⟩,⟨(R Z1786 u33 33),(R Z5755 u38 38),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 Z2707 49),Z6580,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3581,(R Z7193 u82 82),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3849,(R Z7425 u92 92),(R u1 Z40 1)⟩,⟨Z1082,(R (R Z5161 u38 38) u48 48),Z1082,Z1082⟩,⟨Z2087,(R (R Z6003 u68 68) u104 104),Z2087,Z2087⟩,⟨(R u126 Z2998 126),(R Z6813 u68 68),(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4298 u48 48) u86 86),(R Z7681 u92 92),(R u15 Z314 15)⟩,⟨Z1299,(R Z5439 u48 48),Z1299,Z1299⟩,⟨Z2285,Z6147,Z2285,Z2285⟩,⟨(R u126 Z3221 126),(R Z6931 u83 83),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4576 u48 48),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1505,(R (R Z5634 u48 48) u106 106),Z1505,Z1505⟩,⟨(R u113 Z2527 113),Z6307,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3392,Z7081,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z735 15),(R Z4850 u38 38),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1818,Z5786,Z1818,Z1818⟩,⟨(R (R Z2777 u38 38) u62 62),(R Z6635 u104 104),(R (R Z2777 u38 38) u62 62),(R (R Z2777 u38 38) u62 62)⟩,⟨Z3618,(R (R Z7227 u82 82) u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z148,Z3886,(R Z7472 u104 104),Z148⟩,⟨(R Z1154 u24 24),(R Z5329 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u34 Z2141 34),(R Z6035 u82 82),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u127 Z3057 127),(R Z6837 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4406 u48 48),(R Z7769 u104 104),(R Z374 u24 24)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5503 u48 48),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2338,(R (R Z6186 u82 82) u92 92),Z2338,Z2338⟩,⟨(R u63 Z3242 63),(R (R Z6975 u92 92) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4633 u48 48),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u126 Z1542 126),(R Z5688 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u49 Z2548 49),Z6420,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3458,(R Z7121 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z754 79),(R Z4884 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z5814 u38 38),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u127 Z2837 127),Z6670,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3670,(R Z7264 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4030,Z7600,(R u65 Z232 65)⟩,⟨Z1235,(R (R Z5359 u48 48) u86 86),Z1235,Z1235⟩,⟨Z2159,(R Z6076 u104 104),Z2159,Z2159⟩,⟨(R u116 Z3099 116),(R Z6876 u68 68),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u65 Z437 65),Z4482,(R Z7829 u104 104),(R u65 Z437 65)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5543,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u126 Z2377 126),(R Z6218 u82 82),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3261 127),Z7022,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z692,(R Z4709 u48 48),Z692,Z692⟩,⟨(R Z1630 u24 24),(R Z5720 u38 38),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u116 (R u84 Z2680 84) 116),(R Z6488 u92 92),(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3527,Z7166,Z3527,Z3527⟩⟩,⟨⟨(R u79 Z794 79),(R Z5093 u38 38),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1958,(R Z5853 u48 48),Z1958,Z1958⟩,⟨(R u88 Z2889 88),(R Z6729 u68 68),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3729,(R Z7292 u82 82),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R (R Z7320 u83 83) u92 92),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5104,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1972 u98 98) u104 104),Z5866,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2912,(R Z6737 u68 68),Z2912,Z2912⟩⟩,⟨⟨Z244,Z4042,(R Z7617 u104 104),Z244⟩,⟨Z1257,(R (R Z5369 u48 48) u86 86),Z1257,Z1257⟩,⟨Z2214,Z6086,Z2214,Z2214⟩,⟨(R u116 Z3111 116),(R Z6884 u82 82),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4500 u48 48),Z7839,(R u65 Z449 65)⟩,⟨(R (R Z1415 u12 12) u20 20),(R (R Z5555 u38 38) u48 48),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u126 Z2388 126),(R Z6228 u82 82),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u63 Z3271 63),Z7032,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z697,Z4722,Z697,Z697⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5733 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u84 Z2686 84) 116),Z6504,(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨Z3539,(R (R Z7175 u82 82) u83 83),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3826,(R (R Z7381 u83 83) u104 104),(R u65 Z28 65)⟩,⟨Z1048,(R Z5141 u106 106),Z1048,Z1048⟩,⟨(R Z2028 u104 104),(R Z5970 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2979,(R (R Z6763 u68 68) u82 82),Z2979,Z2979⟩⟩,⟨⟨(R Z294 u86 86),(R Z4262 u86 86),(R Z7663 u92 92),(R Z294 u86 86)⟩,⟨Z1288,(R (R Z5393 u48 48) u86 86),Z1288,Z1288⟩,⟨Z2245,Z6127,Z2245,Z2245⟩,⟨(R u126 Z3210 126),(R Z6911 u82 82),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u76 Z499 76),Z4544,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1491,Z5598,Z1491,Z1491⟩,⟨Z2503,(R Z6286 u83 83),Z2503,Z2503⟩,⟨Z3325,(R (R Z7056 u83 83) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z720,Z4818,Z720,Z720⟩,⟨Z1798,(R Z5761 u106 106),Z1798,Z1798⟩,⟨(R u113 Z2733 113),Z6600,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3589,(R Z7200 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3862,(R Z7433 u92 92),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1093,(R Z5175 u106 106),Z1093,Z1093⟩,⟨Z2121,(R Z6011 u68 68),Z2121,Z2121⟩,⟨(R Z3015 u106 106),(R (R (R Z6822 u68 68) u92 92) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4334 u38 38),(R Z7712 u104 104),(R u79 Z334 79)⟩,⟨Z1304,(R (R Z5474 u38 38) u106 106),Z1304,Z1304⟩,⟨Z2295,Z6162,Z2295,Z2295⟩,⟨(R u126 Z3226 126),(R Z6939 u104 104),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4592 u38 38),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1514,(R Z5648 u48 48),Z1514,Z1514⟩,⟨(R u113 Z2532 113),Z6326,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3399,Z7101,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z743 79),(R Z4861 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1825,(R (R Z5796 u38 38) u106 106),Z1825,Z1825⟩,⟨(R u126 Z2790 126),(R Z6647 u104 104),(R u126 Z2790 126),(R u126 Z2790 126)⟩,⟨Z3635,(R (R Z7236 u82 82) u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4002,Z7488,(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1181 u83 83),(R Z5337 u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2146,Z6044,Z2146,Z2146⟩,⟨Z3071,(R Z6854 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u88 Z382 88),Z4432,(R Z7781 u104 104),(R u88 Z382 88)⟩,⟨Z1341,(R Z5512 u38 38),Z1341,Z1341⟩,⟨Z2344,(R Z6200 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3250 127),Z6986,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4657 u48 48) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5702 u48 48),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6446,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3489,Z7147,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z761 15),Z4895,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1901,(R Z5828 u48 48),Z1901,Z1901⟩,⟨(R u127 Z2850 127),Z6694,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3691,(R (R Z7276 u82 82) u104 104),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R (R (R Z7336 u83 83) u92 92) u104 104),(R u1 Z9 1)⟩,⟨(R Z886 u20 20),Z5116,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5907 u92 92),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u113 Z2940 113),(R Z6746 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z259,Z4142,(R Z7635 u92 92),Z259⟩,⟨Z1264,(R Z5374 u86 86),Z1264,Z1264⟩,⟨Z2223,Z6096,Z2223,Z2223⟩,⟨(R u63 Z3140 63),(R Z6894 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z459,Z4516,Z7848,Z459⟩,⟨Z1452,Z5563,Z1452,Z1452⟩,⟨(R Z2396 u106 106),(R Z6234 u83 83),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7040 u82 82),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z705,(R Z4788 u86 86),Z705,Z705⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),(R Z5739 u48 48),(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,⟨(R u116 (R u84 Z2691 84) 116),Z6512,(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3557,(R (R (R Z7181 u82 82) u83 83) u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R Z7393 u83 83),(R u65 Z32 65)⟩,⟨Z1065,(R Z5148 u38 38),Z1065,Z1065⟩,⟨Z2040,(R Z5986 u68 68),Z2040,Z2040⟩,⟨(R Z2987 u62 62),(R (R Z6781 u68 68) u92 92),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4276 u86 86),(R (R Z7672 u92 92) u104 104),(R Z298 u86 86)⟩,⟨Z1292,(R (R Z5404 u48 48) u86 86),Z1292,Z1292⟩,⟨(R (R Z2265 u12 12) u48 48),Z6138,(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨(R u126 Z3214 126),(R Z6916 u82 82),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4556 u38 38),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1496,Z5606,Z1496,Z1496⟩,⟨(R u49 Z2511 49),(R Z6292 u83 83),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,(R Z7066 u83 83),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z726 15),Z4827,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1809,(R Z5769 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2744 113),Z6615,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3595,(R Z7218 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,Z7442,(R u1 Z90 1)⟩,⟨(R Z1097 u24 24),(R Z5187 u48 48),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R Z2131 u106 106),(R Z6023 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3035 63),(R (R Z6827 u68 68) u92 92),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4356 u48 48),Z7718,(R u79 Z343 79)⟩,⟨Z1308,(R Z5488 u106 106),Z1308,Z1308⟩,⟨Z2317,(R (R Z6170 u82 82) u83 83),Z2317,Z2317⟩,⟨(R u63 Z3232 63),Z6944,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),(R Z4604 u38 38),(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨Z1529,Z5658,Z1529,Z1529⟩,⟨(R u113 Z2536 113),Z6344,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,(R Z7110 u92 92),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4869 u38 38) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u34 Z1833 34),(R (R Z5800 u38 38) u106 106),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2806,Z6655,Z2806,Z2806⟩,⟨Z3642,(R (R Z7241 u82 82) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4012,(R Z7573 u92 92),(R u1 Z200 1)⟩,⟨(R u88 Z1217 88),(R (R Z5343 u38 38) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u34 Z2150 34),Z6058,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z3087,(R (R Z6864 u68 68) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z408 1),Z4458,(R Z7819 u104 104),(R u1 Z408 1)⟩,⟨Z1355,(R Z5525 u106 106),Z1355,Z1355⟩,⟨Z2355,(R (R Z6206 u82 82) u104 104),Z2355,Z2355⟩,⟨(R u127 Z3254 127),(R Z7002 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4668 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5710 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6462 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,(R Z7156 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z787 79),(R Z5075 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1912,(R Z5838 u106 106),Z1912,Z1912⟩,⟨Z2862,(R Z6713 u68 68),Z2862,Z2862⟩,⟨Z3703,(R Z7281 u82 82),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R (R Z7342 u83 83) u92 92),(R u65 Z20 65)⟩,⟨Z934,Z5125,Z934,Z934⟩,⟨Z2002,(R Z5954 u68 68),Z2002,Z2002⟩,⟨(R u113 Z2952 113),(R (R Z6751 u68 68) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z272 u38 38),Z4158,(R Z7642 u92 92),(R Z272 u38 38)⟩,⟨Z1271,(R Z5380 u86 86),Z1271,Z1271⟩,⟨Z2235,(R Z6106 u83 83),Z2235,Z2235⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6900,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4522,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1470,(R Z5573 u48 48),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6250 u83 83),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3297 127),(R (R Z7046 u82 82) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z711,(R (R Z4795 u48 48) u86 86),Z711,Z711⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R Z5748 u48 48),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2700,Z6532,Z2700,Z2700⟩,⟨Z3575,(R Z7189 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3845,Z7421,(R u1 Z37 1)⟩,⟨(R Z1074 u86 86),(R (R Z5158 u38 38) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2083,(R Z5998 u68 68),Z2083,Z2083⟩,⟨(R Z2991 u62 62),(R Z6791 u68 68),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4286 u86 86) u106 106),(R Z7677 u92 92),(R u15 Z305 15)⟩,⟨Z1296,(R Z5424 u106 106),Z1296,Z1296⟩,⟨Z2276,(R Z6143 u104 104),Z2276,Z2276⟩,⟨(R u126 Z3218 126),(R (R Z6925 u83 83) u104 104),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4570,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1501,(R (R Z5618 u38 38) u106 106),Z1501,Z1501⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6303 u92 92),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3359,(R Z7075 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z731 15),Z4839,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1814,(R Z5779 u48 48),Z1814,Z1814⟩,⟨Z2766,(R Z6630 u104 104),Z2766,Z2766⟩,⟨Z3615,(R Z7223 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R Z7468 u104 104),(R u65 Z127 65)⟩,⟨Z1129,(R (R Z5323 u48 48) u86 86),Z1129,Z1129⟩,⟨Z2137,Z6030,Z2137,Z2137⟩,⟨(R u127 Z3050 127),(R Z6833 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z353,Z4384,Z7726,Z353⟩,⟨Z1324,(R Z5492 u106 106),Z1324,Z1324⟩,⟨Z2328,(R Z6176 u82 82),Z2328,Z2328⟩,⟨(R u63 Z3238 63),Z6966,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4612 u38 38),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u126 Z1536 126),(R (R Z5673 u38 38) u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2541,(R Z6404 u92 92),Z2541,Z2541⟩,⟨Z3454,(R Z7114 u92 92),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z751 79),Z4877,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,(R Z5809 u38 38),Z1871,Z1871⟩,⟨(R u63 Z2815 63),Z6666,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3661,(R (R Z7258 u82 82) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4022 u106 106),(R Z7581 u104 104),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5353 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u34 Z2154 34),Z6072,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R Z3095 u52 52),(R Z6869 u68 68),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u1 Z420 1),Z4476,(R Z7825 u104 104),(R u1 Z420 1)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5535 u106 106),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R (R Z2373 u38 38) u62 62),(R Z6211 u82 82),(R (R Z2373 u38 38) u62 62),(R (R Z2373 u38 38) u62 62)⟩,⟨(R u127 Z3258 127),(R Z7018 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z689,(R Z4694 u48 48),Z689,Z689⟩,⟨(R Z1627 u24 24),Z5715,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2632 113),(R Z6472 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3506,Z7162,Z3506,Z3506⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5079 u38 38) u86 86),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1920,(R (R Z5847 u48 48) u106 106),Z1920,Z1920⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z6720 u68 68),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,⟨Z3722,(R Z7286 u82 82),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R (R Z7363 u83 83) u104 104),(R u65 Z24 65)⟩,⟨Z1023,(R Z5134 u48 48),Z1023,Z1023⟩,⟨Z2022,(R (R Z5962 u68 68) u82 82),Z2022,Z2022⟩,⟨(R u113 Z2958 113),(R (R (R Z6757 u68 68) u82 82) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z284,(R Z4176 u48 48),(R Z7658 u92 92),Z284⟩,⟨Z1283,(R (R Z5385 u38 38) u86 86),Z1283,Z1283⟩,⟨Z2240,Z6120,Z2240,Z2240⟩,⟨(R u127 Z3165 127),(R (R Z6905 u82 82) u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z488 76),Z4534,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1480,(R Z5589 u38 38),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6272 u83 83),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3318,(R Z7051 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z716,Z4813,Z716,Z716⟩,⟨(R Z1787 u33 33),(R Z5756 u38 38),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u49 Z2719 49),Z6583,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3582,(R (R Z7195 u82 82) u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R (R Z7427 u92 92) u104 104),(R u1 Z41 1)⟩,⟨Z1083,(R Z5162 u38 38),Z1083,Z1083⟩,⟨(R Z2104 u33 33),(R (R Z6004 u68 68) u104 104),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u126 Z3002 126),(R Z6817 u68 68),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4300 u48 48) u86 86),(R Z7683 u92 92),(R u15 Z317 15)⟩,⟨Z1300,(R Z5450 u48 48),Z1300,Z1300⟩,⟨(R u76 Z2286 76),Z6148,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3222 126),Z6933,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u79 Z555 79),Z4578,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1506,(R Z5635 u106 106),Z1506,Z1506⟩,⟨(R u113 Z2528 113),Z6319,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3393,(R Z7095 u92 92),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z737 15),Z4854,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u34 Z1819 34),(R (R Z5789 u38 38) u106 106),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R (R Z2778 u38 38) u62 62),(R Z6636 u104 104),(R (R Z2778 u38 38) u62 62),(R (R Z2778 u38 38) u62 62)⟩,⟨Z3619,(R (R Z7229 u82 82) u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z154,Z3978,(R Z7473 u104 104),Z154⟩,⟨(R u88 Z1158 88),(R Z5330 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2142,(R Z6036 u82 82),Z2142,Z2142⟩,⟨(R u127 Z3061 127),(R Z6838 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4408 u48 48),(R Z7776 u104 104),(R Z376 u24 24)⟩,⟨(R Z1337 u92 92),(R Z5504 u48 48),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2339,(R (R Z6188 u82 82) u92 92),Z2339,Z2339⟩,⟨(R u63 Z3244 63),(R Z6977 u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4634 u48 48),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u126 Z1545 126),(R (R Z5689 u48 48) u106 106),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z6422 u104 104),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3460,Z7123,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4885 u48 48) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z5818 u106 106),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u127 Z2840 127),Z6672,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3680,(R Z7267 u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4033 u48 48),Z7604,(R u65 Z233 65)⟩,⟨Z1236,(R Z5360 u86 86),Z1236,Z1236⟩,⟨Z2191,Z6078,Z2191,Z2191⟩,⟨Z3100,(R Z6877 u68 68),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z440 65),(R Z4486 u106 106),(R Z7832 u104 104),(R u65 Z440 65)⟩,⟨Z1395,(R Z5547 u48 48),Z1395,Z1395⟩,⟨Z2378,(R Z6219 u82 82),Z2378,Z2378⟩,⟨(R u127 Z3262 127),Z7026,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z693,(R Z4710 u48 48),Z693,Z693⟩,⟨(R Z1631 u24 24),(R (R Z5721 u38 38) u48 48),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u116 Z2681 116),(R Z6490 u92 92),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3528,Z7168,Z3528,Z3528⟩⟩,⟨⟨Z811,(R Z5095 u106 106),Z811,Z811⟩,⟨Z1959,(R Z5857 u48 48),Z1959,Z1959⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z6730 u68 68),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,⟨Z3733,(R Z7294 u83 83),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,(R Z7331 u83 83),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5105,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5869 u48 48),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u49 Z2920 49),(R Z6739 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z247,(R Z4126 u86 86),Z7622,Z247⟩,⟨Z1259,(R Z5370 u86 86),Z1259,Z1259⟩,⟨Z2217,Z6087,Z2217,Z2217⟩,⟨(R u116 Z3114 116),Z6886,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4502,Z7842,(R u65 Z450 65)⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5556 u38 38),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2389,(R Z6230 u82 82),Z2389,Z2389⟩,⟨(R u63 Z3273 63),Z7036,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z702,(R Z4759 u38 38),Z702,Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5734 u48 48) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 Z2687 116),(R Z6506 u104 104),(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3540,(R (R (R Z7176 u82 82) u83 83) u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3827,(R (R Z7382 u83 83) u104 104),(R u65 Z29 65)⟩,⟨Z1049,(R Z5144 u48 48),Z1049,Z1049⟩,⟨Z2029,(R Z5978 u68 68),Z2029,Z2029⟩,⟨Z2980,(R (R (R Z6767 u68 68) u83 83) u92 92),Z2980,Z2980⟩⟩,⟨⟨Z295,(R Z4266 u86 86),(R (R Z7667 u92 92) u104 104),Z295⟩,⟨Z1289,(R (R Z5398 u86 86) u106 106),Z1289,Z1289⟩,⟨Z2250,Z6128,Z2250,Z2250⟩,⟨(R u126 Z3211 126),(R Z6912 u82 82),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨Z502,Z4546,Z502,Z502⟩,⟨Z1492,(R Z5599 u38 38),Z1492,Z1492⟩,⟨(R Z2504 u104 104),(R Z6287 u83 83),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3326,(R Z7057 u83 83),Z3326,Z3326⟩⟩,⟨⟨Z721,(R Z4819 u106 106),Z721,Z721⟩,⟨Z1799,Z5762,Z1799,Z1799⟩,⟨(R u113 Z2738 113),(R Z6603 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3591,(R Z7201 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R Z7437 u104 104),(R u65 Z66 65)⟩,⟨Z1094,(R Z5176 u106 106),Z1094,Z1094⟩,⟨Z2122,(R Z6012 u68 68),Z2122,Z2122⟩,⟨Z3018,(R (R Z6823 u68 68) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z335 79),(R Z4336 u38 38),(R Z7713 u104 104),(R u79 Z335 79)⟩,⟨Z1305,(R (R Z5477 u38 38) u48 48),Z1305,Z1305⟩,⟨Z2300,Z6163,Z2300,Z2300⟩,⟨(R u126 Z3227 126),Z6940,(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R Z4594 u38 38) u106 106),(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨Z1517,Z5653,Z1517,Z1517⟩,⟨(R u113 Z2533 113),Z6334,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3412,Z7102,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z744 79),(R Z4864 u48 48),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1827,(R (R Z5797 u38 38) u106 106),Z1827,Z1827⟩,⟨(R u126 Z2793 126),(R Z6650 u104 104),(R u126 Z2793 126),(R u126 Z2793 126)⟩,⟨Z3637,(R (R Z7237 u82 82) u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4006,(R Z7567 u92 92),(R (R Z166 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5340 u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u34 Z2147 34),Z6050,(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨Z3074,(R Z6855 u68 68),Z3074,Z3074⟩⟩,⟨⟨(R u88 Z393 88),(R Z4436 u38 38),(R Z7798 u104 104),(R u88 Z393 88)⟩,⟨Z1343,(R Z5514 u106 106),Z1343,Z1343⟩,⟨Z2345,(R Z6202 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3251 127),Z6987,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4658 u48 48) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5703 u48 48),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2572 113),Z6448,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3491,Z7151,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z766 15),(R Z4898 u48 48),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1905,Z5829,Z1905,Z1905⟩,⟨(R u127 Z2852 127),Z6695,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3696,(R (R Z7277 u82 82) u104 104),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3749,(R (R Z7338 u83 83) u92 92),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),(R Z5118 u38 38),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1977,Z5931,Z1977,Z1977⟩,⟨(R u113 Z2943 113),(R Z6747 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z261,Z4146,(R (R Z7636 u92 92) u104 104),Z261⟩,⟨Z1265,(R (R Z5375 u86 86) u106 106),Z1265,Z1265⟩,⟨Z2224,(R Z6102 u82 82),Z2224,Z2224⟩,⟨(R u127 (R u126 Z3151 126) 127),Z6895,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z465,(R Z4517 u38 38),Z465,Z465⟩,⟨Z1464,(R Z5567 u106 106),Z1464,Z1464⟩,⟨Z2401,(R Z6235 u83 83),Z2401,Z2401⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7041 u82 82) u92 92),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z706,(R Z4789 u86 86),Z706,Z706⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),(R Z5743 u48 48),(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,⟨(R u116 (R u84 Z2692 84) 116),Z6518,(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,⟨Z3560,(R (R Z7183 u82 82) u83 83),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R Z7411 u92 92),(R u65 Z34 65)⟩,⟨(R Z1070 u86 86),(R Z5153 u48 48),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2049,(R Z5994 u68 68),Z2049,Z2049⟩,⟨(R Z2988 u62 62),(R Z6782 u68 68),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4278 u38 38) u86 86),(R Z7673 u92 92),(R Z299 u86 86)⟩,⟨Z1293,(R (R Z5408 u48 48) u86 86),Z1293,Z1293⟩,⟨Z2273,Z6139,Z2273,Z2273⟩,⟨(R u126 Z3215 126),(R Z6917 u83 83),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u15 Z531 15),Z4560,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1497,(R Z5608 u38 38),Z1497,Z1497⟩,⟨(R u49 Z2514 49),Z6298,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,(R Z7067 u83 83),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z727 15),Z4828,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1810,(R (R Z5770 u48 48) u106 106),Z1810,Z1810⟩,⟨(R u113 Z2745 113),Z6623,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3602,(R Z7219 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,Z7443,(R u1 Z91 1)⟩,⟨(R Z1098 u24 24),(R Z5188 u48 48),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R Z2133 u106 106),(R Z6026 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3037 63),(R (R Z6828 u68 68) u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4370,Z7721,(R u79 Z344 79)⟩,⟨Z1311,(R Z5489 u106 106),Z1311,Z1311⟩,⟨Z2318,(R (R Z6172 u82 82) u83 83),Z2318,Z2318⟩,⟨(R u63 Z3233 63),Z6945,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R Z4606 u38 38) u48 48),(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨(R u126 Z1530 126),(R Z5659 u48 48),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u113 Z2537 113),Z6346,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,(R (R Z7111 u92 92) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4872 u38 38) u48 48),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1836,(R Z5802 u38 38),Z1836,Z1836⟩,⟨(R u63 Z2808 63),Z6656,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3644,(R Z7243 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4014 u38 38),(R Z7574 u92 92),(R u1 Z201 1)⟩,⟨(R u88 Z1218 88),(R (R Z5348 u48 48) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u34 Z2151 34),Z6066,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R Z3092 u52 52),(R (R Z6865 u68 68) u104 104),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u1 Z411 1),Z4462,(R Z7821 u104 104),(R u1 Z411 1)⟩,⟨Z1364,(R Z5528 u48 48),Z1364,Z1364⟩,⟨(R (R (R Z2369 u38 38) u48 48) u62 62),(R (R Z6207 u82 82) u104 104),(R (R (R Z2369 u38 38) u48 48) u62 62),(R (R (R Z2369 u38 38) u48 48) u62 62)⟩,⟨(R u127 Z3255 127),Z7007,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z669,(R Z4678 u48 48),Z669,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5712,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R Z6466 u92 92) u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3498,(R Z7157 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z788 79),(R Z5076 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1913,(R (R Z5839 u48 48) u106 106),Z1913,Z1913⟩,⟨(R (R Z2881 u24 24) u52 52),(R (R Z6714 u68 68) u82 82),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3715,(R Z7282 u82 82),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R (R Z7346 u83 83) u104 104),(R u65 Z21 65)⟩,⟨(R Z938 u20 20),Z5127,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2015,(R Z5955 u68 68),Z2015,Z2015⟩,⟨(R u113 Z2953 113),(R (R (R Z6752 u68 68) u82 82) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z275,Z4170,(R (R Z7653 u92 92) u104 104),Z275⟩,⟨Z1274,(R (R Z5382 u38 38) u86 86),Z1274,Z1274⟩,⟨Z2236,Z6110,Z2236,Z2236⟩,⟨(R u127 Z3162 127),(R (R Z6901 u82 82) u83 83),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4524,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1471,(R Z5577 u48 48),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6258 u83 83),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3298 127),(R Z7047 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z712,(R Z4797 u86 86),Z712,Z712⟩,⟨Z1765,(R Z5753 u38 38),Z1765,Z1765⟩,⟨(R u49 Z2705 49),(R Z6574 u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3578,(R (R Z7190 u82 82) u92 92),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3847,Z7422,(R u1 Z38 1)⟩,⟨Z1075,(R Z5159 u38 38),Z1075,Z1075⟩,⟨Z2084,(R Z5999 u68 68),Z2084,Z2084⟩,⟨(R u126 Z2992 126),(R (R Z6806 u68 68) u92 92),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4290 u86 86),(R Z7678 u92 92),(R u15 Z308 15)⟩,⟨Z1297,(R Z5427 u48 48),Z1297,Z1297⟩,⟨(R u76 Z2277 76),(R Z6144 u104 104),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u126 Z3219 126),(R Z6927 u83 83),(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4572,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1502,(R (R Z5621 u38 38) u48 48),Z1502,Z1502⟩,⟨(R u113 Z2525 113),(R Z6304 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3378,Z7078,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z732 15),(R Z4845 u48 48),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1815,(R Z5783 u48 48),Z1815,Z1815⟩,⟨(R (R Z2774 u38 38) u62 62),(R Z6631 u104 104),(R (R Z2774 u38 38) u62 62),(R (R Z2774 u38 38) u62 62)⟩,⟨Z3616,(R Z7225 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R Z7469 u104 104),(R u65 Z129 65)⟩,⟨Z1141,(R Z5327 u86 86),Z1141,Z1141⟩,⟨(R u34 Z2138 34),Z6031,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u127 Z3051 127),(R Z6834 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z364,(R Z4386 u38 38),Z7728,Z364⟩,⟨Z1333,(R Z5495 u48 48),Z1333,Z1333⟩,⟨Z2329,(R Z6182 u82 82),Z2329,Z2329⟩,⟨(R u63 Z3239 63),Z6970,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4614 u38 38),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1538,(R (R Z5676 u38 38) u48 48),Z1538,Z1538⟩,⟨(R u49 Z2546 49),Z6406,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3455,(R Z7116 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z752 79),Z4878,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1892 u33 33) u38 38),(R (R Z5811 u38 38) u48 48),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u63 Z2826 63),Z6667,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3663,(R Z7260 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4024 u106 106),Z7587,(R u65 Z226 65)⟩,⟨(R u88 Z1228 88),(R (R Z5354 u38 38) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2155,(R Z6074 u104 104),Z2155,Z2155⟩,⟨(R Z3096 u52 52),(R Z6870 u68 68),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4478 u38 38),(R Z7826 u104 104),(R u1 Z426 1)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5538 u48 48),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R (R (R Z2374 u38 38) u48 48) u62 62),(R Z6212 u82 82),(R (R (R Z2374 u38 38) u48 48) u62 62),(R (R (R Z2374 u38 38) u48 48) u62 62)⟩,⟨(R u127 Z3259 127),(R Z7020 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z690,(R Z4696 u48 48),Z690,Z690⟩,⟨(R Z1628 u24 24),(R (R Z5718 u38 38) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2634 113),(R Z6478 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,Z7163,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5084 u48 48) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1922,(R (R Z5848 u48 48) u106 106),Z1922,Z1922⟩,⟨(R (R Z2885 u24 24) u52 52),(R (R Z6724 u68 68) u104 104),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,⟨Z3725,(R Z7288 u82 82),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R (R Z7377 u83 83) u104 104),(R u65 Z25 65)⟩,⟨Z1025,Z5135,Z1025,Z1025⟩,⟨(R Z2024 u104 104),(R (R Z5963 u68 68) u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2961,(R (R Z6758 u68 68) u82 82),Z2961,Z2961⟩⟩,⟨⟨Z286,Z4178,(R Z7659 u92 92),Z286⟩,⟨Z1285,(R (R (R Z5386 u38 38) u48 48) u86 86),Z1285,Z1285⟩,⟨Z2241,(R Z6122 u92 92),Z2241,Z2241⟩,⟨(R u127 Z3166 127),(R Z6906 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z491,(R Z4538 u48 48),Z491,Z491⟩,⟨Z1481,(R Z5591 u106 106),Z1481,Z1481⟩,⟨Z2492,(R Z6274 u83 83),Z2492,Z2492⟩,⟨Z3319,(R Z7052 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z717,Z4815,Z717,Z717⟩,⟨(R Z1788 u33 33),(R (R Z5757 u38 38) u48 48),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2727 113),Z6584,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3585,(R Z7196 u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3858,(R Z7429 u92 92),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1084,(R Z5163 u38 38),Z1084,Z1084⟩,⟨(R Z2105 u33 33),(R Z6006 u68 68),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u126 Z3004 126),(R (R Z6818 u68 68) u92 92),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4302 u86 86),(R Z7684 u92 92),(R u15 Z320 15)⟩,⟨Z1301,(R Z5457 u106 106),Z1301,Z1301⟩,⟨(R u76 Z2287 76),Z6150,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3223 126),(R Z6934 u92 92),(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨(R u79 Z556 79),Z4580,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1508,(R Z5636 u106 106),Z1508,Z1508⟩,⟨(R u113 Z2529 113),(R Z6322 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3394,Z7096,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z739 15),(R Z4855 u48 48),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u34 Z1820 34),(R Z5790 u38 38),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R (R Z2779 u38 38) u62 62),(R Z6639 u104 104),(R (R Z2779 u38 38) u62 62),(R (R Z2779 u38 38) u62 62)⟩,⟨Z3620,(R (R (R Z7231 u82 82) u92 92) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z3986 u86 86),Z7477,(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 Z1159 88),(R (R Z5331 u38 38) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2143,(R Z6038 u83 83),Z2143,Z2143⟩,⟨(R u127 Z3062 127),(R (R Z6849 u68 68) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4410,(R Z7777 u104 104),(R Z377 u24 24)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5509,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2341,(R Z6190 u82 82),Z2341,Z2341⟩,⟨(R u63 Z3247 63),(R Z6980 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4636 u48 48),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1547 u86 86),(R Z5690 u106 106),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u49 Z2550 49),(R Z6423 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3463,Z7127,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z757 79),(R Z4886 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1897 u33 33),(R (R Z5819 u48 48) u106 106),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u127 Z2846 127),Z6674,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3683,(R (R Z7272 u82 82) u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4034 u48 48),(R Z7605 u104 104),(R u65 Z237 65)⟩,⟨Z1239,(R Z5363 u86 86),Z1239,Z1239⟩,⟨Z2210,Z6079,Z2210,Z2210⟩,⟨(R u116 Z3105 116),(R Z6879 u68 68),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z441 65),Z4490,Z7833,(R u65 Z441 65)⟩,⟨Z1398,Z5548,Z1398,Z1398⟩,⟨(R u126 Z2382 126),(R Z6220 u82 82),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u127 Z3263 127),Z7027,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z694,(R Z4712 u48 48),Z694,Z694⟩,⟨(R u88 Z1646 88),(R Z5722 u38 38),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u116 (R u84 Z2682 84) 116),(R Z6492 u92 92),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3531,Z7169,Z3531,Z3531⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5098 u48 48),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1960,(R Z5858 u48 48),Z1960,Z1960⟩,⟨(R u116 Z2896 116),(R (R Z6731 u68 68) u82 82),(R u116 Z2896 116),(R u116 Z2896 116)⟩,⟨Z3735,(R (R Z7295 u83 83) u92 92),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3743,(R (R Z7332 u83 83) u92 92),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5106 u38 38),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1974 u104 104),(R Z5887 u82 82),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2921 49),(R (R Z6741 u68 68) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z250,Z4134,Z7625,Z250⟩,⟨Z1260,(R Z5371 u86 86),Z1260,Z1260⟩,⟨Z2218,Z6094,Z2218,Z2218⟩,⟨(R Z3120 u92 92),Z6888,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u65 Z452 65),Z4506,Z7844,(R u65 Z452 65)⟩,⟨(R (R Z1420 u12 12) u20 20),(R Z5557 u38 38),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R u126 Z2390 126),(R Z6231 u82 82),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7037 u82 82) u83 83),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z703,(R Z4761 u106 106),Z703,Z703⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5735 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u84 Z2688 84) 116),(R Z6507 u104 104),(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3542,(R (R Z7177 u82 82) u83 83),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3828,(R Z7387 u83 83),(R u65 Z30 65)⟩,⟨Z1063,Z5145,Z1063,Z1063⟩,⟨Z2036,(R (R Z5982 u68 68) u92 92),Z2036,Z2036⟩,⟨Z2981,(R (R (R Z6772 u68 68) u83 83) u104 104),Z2981,Z2981⟩⟩,⟨⟨(R Z296 u86 86),(R Z4270 u86 86),(R (R Z7668 u92 92) u104 104),(R Z296 u86 86)⟩,⟨Z1290,(R (R (R Z5399 u48 48) u86 86) u106 106),Z1290,Z1290⟩,⟨Z2256,Z6134,Z2256,Z2256⟩,⟨(R u126 Z3212 126),(R Z6913 u82 82),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R Z510 u106 106),Z4548,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1494,(R Z5601 u106 106),Z1494,Z1494⟩,⟨(R Z2505 u104 104),(R Z6290 u83 83),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3327,(R (R Z7061 u83 83) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z722,(R Z4822 u48 48),Z722,Z722⟩,⟨Z1800,(R Z5764 u48 48),Z1800,Z1800⟩,⟨(R u113 Z2739 113),(R Z6604 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3593,(R (R Z7215 u82 82) u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),Z3864,Z7438,(R (R (R Z87 u68 68) u82 82) u98 98)⟩,⟨Z1095,(R Z5179 u48 48),Z1095,Z1095⟩,⟨Z2125,(R Z6015 u68 68),Z2125,Z2125⟩,⟨(R u63 Z3024 63),(R (R Z6824 u68 68) u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4342 u106 106),(R Z7716 u104 104),(R u79 Z340 79)⟩,⟨Z1306,(R Z5481 u106 106),Z1306,Z1306⟩,⟨Z2303,Z6166,Z2303,Z2303⟩,⟨(R u126 Z3228 126),Z6941,(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R (R Z4596 u38 38) u106 106),(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨(R Z1522 u62 62),(R Z5654 u38 38),(R Z1522 u62 62),(R Z1522 u62 62)⟩,⟨(R u113 Z2534 113),Z6335,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3413,Z7106,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z745 79),Z4866,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u34 Z1829 34),(R (R (R Z5798 u38 38) u48 48) u106 106),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u126 Z2796 126),(R Z6651 u104 104),(R u126 Z2796 126),(R u126 Z2796 126)⟩,⟨Z3639,(R Z7239 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4008,(R Z7569 u92 92),(R (R Z167 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5341 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2148,(R Z6054 u92 92),Z2148,Z2148⟩,⟨Z3075,(R (R Z6856 u68 68) u104 104),Z3075,Z3075⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4454 u48 48),(R Z7802 u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1344,(R Z5517 u48 48),Z1344,Z1344⟩,⟨Z2347,(R Z6203 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3252 127),Z6990,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4660 u48 48) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5708 u38 38),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,(R Z6452 u92 92),Z2594,Z2594⟩,⟨Z3493,(R Z7152 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4899 u48 48),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1906,(R Z5832 u48 48),Z1906,Z1906⟩,⟨Z2855,Z6698,Z2855,Z2855⟩,⟨Z3697,(R Z7278 u82 82),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3756,(R (R Z7339 u83 83) u92 92),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z888 u20 20),(R Z5120 u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1978,Z5935,Z1978,Z1978⟩,⟨(R u113 Z2946 113),(R (R (R Z6748 u68 68) u82 82) u83 83),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z264,(R Z4154 u38 38),(R Z7638 u92 92),Z264⟩,⟨Z1267,(R Z5377 u86 86),Z1267,Z1267⟩,⟨Z2229,(R Z6103 u82 82),Z2229,Z2229⟩,⟨(R u127 (R u126 Z3152 126) 127),Z6896,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z477,(R Z4518 u38 38),Z477,Z477⟩,⟨Z1465,(R (R Z5568 u48 48) u106 106),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6242 u83 83),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3295 127),(R Z7042 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z708,(R (R Z4790 u38 38) u86 86),Z708,Z708⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),Z5744,(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨(R u116 (R u84 Z2693 84) 116),Z6519,(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,⟨Z3566,(R (R Z7186 u82 82) u83 83),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z35,Z3832,Z7412,Z35⟩,⟨(R Z1071 u86 86),Z5155,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2051 u38 38) u48 48),(R Z5995 u68 68),(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,⟨Z2989,(R (R Z6786 u68 68) u104 104),Z2989,Z2989⟩⟩,⟨⟨Z300,(R (R Z4280 u38 38) u86 86),(R Z7674 u92 92),Z300⟩,⟨Z1294,(R (R Z5412 u48 48) u86 86),Z1294,Z1294⟩,⟨Z2274,Z6140,Z2274,Z2274⟩,⟨(R u126 Z3216 126),(R (R Z6920 u83 83) u92 92),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4564 u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1499,(R Z5613 u48 48),Z1499,Z1499⟩,⟨(R u49 Z2515 49),Z6299,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3355,(R Z7070 u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z728 15),(R Z4834 u48 48),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1812,(R Z5771 u106 106),Z1812,Z1812⟩,⟨Z2750,Z6624,Z2750,Z2750⟩,⟨Z3613,(R (R Z7220 u82 82) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R Z7454 u104 104),(R u1 Z92 1)⟩,⟨(R Z1100 u24 24),(R Z5313 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2134 u106 106),(R Z6027 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3045 127),(R Z6830 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4374,Z7722,(R u79 Z346 79)⟩,⟨Z1320,(R (R Z5490 u48 48) u106 106),Z1320,Z1320⟩,⟨Z2326,(R Z6174 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3234 63),(R Z6959 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R Z4608 u38 38) u48 48),(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨Z1532,Z5660,Z1532,Z1532⟩,⟨(R u113 Z2538 113),Z6348,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3451,(R Z7112 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z749 79),(R Z4873 u38 38),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u116 Z1852 116),(R (R Z5803 u38 38) u48 48),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u63 Z2811 63),Z6658,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3649,(R Z7246 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4016 u38 38),(R Z7576 u92 92),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5350 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2152,Z6070,Z2152,Z2152⟩,⟨(R Z3093 u52 52),(R (R Z6867 u68 68) u104 104),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u1 Z414 1),Z4470,(R Z7822 u104 104),(R u1 Z414 1)⟩,⟨Z1366,Z5532,Z1366,Z1366⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R Z6208 u82 82) u104 104),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3256 127),(R Z7016 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z671,(R Z4680 u48 48),Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5713 u48 48),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z6467 u92 92) u104 104),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3500,Z7158,Z3500,Z3500⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5077 u86 86),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1918,(R (R Z5843 u48 48) u106 106),Z1918,Z1918⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z6716 u68 68),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,⟨Z3718,(R Z7283 u82 82),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,(R Z7351 u83 83),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),Z5128,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2016,(R Z5958 u68 68),Z2016,Z2016⟩,⟨(R u113 Z2955 113),(R (R Z6753 u68 68) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z277,(R Z4173 u48 48),(R Z7655 u92 92),Z277⟩,⟨Z1280,(R (R (R Z5383 u38 38) u86 86) u106 106),Z1280,Z1280⟩,⟨Z2237,Z6111,Z2237,Z2237⟩,⟨(R u127 Z3163 127),(R Z6902 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z484,(R Z4526 u106 106),Z484,Z484⟩,⟨Z1478,(R Z5581 u48 48),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6266 u83 83) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3300 127),(R Z7048 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z714,(R Z4806 u106 106),Z714,Z714⟩,⟨Z1770,(R (R Z5754 u38 38) u106 106),Z1770,Z1770⟩,⟨(R u49 Z2706 49),(R Z6575 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3579,(R Z7191 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3848,(R Z7423 u92 92),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1081,(R Z5160 u38 38),Z1081,Z1081⟩,⟨Z2086,(R (R Z6002 u68 68) u104 104),Z2086,Z2086⟩,⟨Z2995,(R (R Z6811 u68 68) u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z309 15),(R Z4294 u86 86),(R Z7680 u92 92),(R u15 Z309 15)⟩,⟨Z1298,(R Z5436 u106 106),Z1298,Z1298⟩,⟨(R u76 Z2278 76),Z6146,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3220 126),(R Z6930 u83 83),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4574 u48 48),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1503,(R Z5628 u48 48),Z1503,Z1503⟩,⟨(R u113 Z2526 113),Z6306,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,Z7080,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z734 15),Z4849,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1817,(R Z5784 u48 48),Z1817,Z1817⟩,⟨(R Z2776 u38 38),(R Z6632 u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3617,(R Z7226 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3885,(R Z7470 u104 104),(R (R Z139 u68 68) u83 83)⟩,⟨(R Z1153 u24 24),(R Z5328 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2139,(R Z6034 u82 82),Z2139,Z2139⟩,⟨(R u127 Z3056 127),(R Z6835 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z366,(R Z4394 u106 106),Z7732,Z366⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5499 u48 48),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2330,(R Z6184 u82 82),Z2330,Z2330⟩,⟨(R u63 Z3241 63),(R Z6971 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4616 u38 38),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u126 Z1539 126),(R Z5683 u48 48),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6408,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3456,(R Z7117 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z753 79),(R Z4879 u48 48),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R (R Z5812 u38 38) u48 48),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u127 Z2834 127),Z6668,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3665,(R Z7263 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4026,(R Z7598 u104 104),(R u65 Z227 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5356 u86 86) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u34 Z2156 34),(R Z6075 u104 104),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R Z3097 u52 52),(R Z6873 u68 68),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4480 u38 38),(R Z7828 u104 104),(R u65 Z434 65)⟩,⟨(R Z1390 u92 92),(R Z5542 u38 38),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2376,(R Z6214 u82 82),Z2376,Z2376⟩,⟨(R u127 Z3260 127),(R Z7021 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z691,Z4702,Z691,Z691⟩,⟨Z1629,(R Z5719 u38 38),Z1629,Z1629⟩,⟨(R u116 Z2678 116),(R Z6486 u92 92),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3521,Z7165,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z793 79),(R Z5085 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1923,(R Z5850 u106 106),Z1923,Z1923⟩,⟨(R u116 Z2886 116),(R Z6726 u68 68),(R u116 Z2886 116),(R u116 Z2886 116)⟩,⟨Z3726,(R Z7289 u82 82),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R (R Z7378 u83 83) u104 104),(R u65 Z26 65)⟩,⟨Z1037,Z5138,Z1037,Z1037⟩,⟨(R Z2025 u104 104),(R (R Z5964 u68 68) u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2965,(R (R Z6759 u68 68) u82 82),Z2965,Z2965⟩⟩,⟨⟨Z288,Z4182,(R (R Z7660 u92 92) u104 104),Z288⟩,⟨Z1286,(R (R Z5387 u38 38) u86 86),Z1286,Z1286⟩,⟨Z2242,(R Z6124 u92 92),Z2242,Z2242⟩,⟨(R u126 Z3208 126),(R Z6908 u82 82),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4540 u48 48),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1482,Z5593,Z1482,Z1482⟩,⟨(R Z2501 u104 104),(R Z6278 u83 83),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3320,(R Z7053 u83 83),Z3320,Z3320⟩⟩,⟨⟨Z718,Z4816,Z718,Z718⟩,⟨Z1796,(R Z5758 u38 38),Z1796,Z1796⟩,⟨(R u113 Z2731 113),Z6587,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3586,(R Z7197 u82 82),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R Z7430 u92 92),(R u1 Z43 1)⟩,⟨Z1085,(R Z5168 u48 48),Z1085,Z1085⟩,⟨(R Z2108 u33 33),(R Z6007 u68 68),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z3006,(R (R Z6820 u68 68) u92 92),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z328 79),(R Z4306 u86 86),(R Z7687 u92 92),(R u79 Z328 79)⟩,⟨Z1302,(R Z5460 u48 48),Z1302,Z1302⟩,⟨(R u76 Z2288 76),Z6154,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3224 126),Z6935,(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R u79 Z557 79),Z4584,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1511,(R Z5643 u48 48),Z1511,Z1511⟩,⟨(R u113 Z2530 113),(R Z6323 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,Z7098,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z741 15),Z4857,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u34 Z1822 34),(R (R Z5792 u38 38) u48 48),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u126 Z2781 126),(R Z6640 u104 104),(R u126 Z2781 126),(R u126 Z2781 126)⟩,⟨Z3632,(R (R Z7233 u82 82) u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3994,Z7481,(R Z163 u12 12)⟩,⟨(R u88 Z1165 88),(R (R Z5333 u86 86) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u34 Z2144 34),Z6042,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u127 Z3063 127),(R Z6850 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4422,(R Z7778 u104 104),(R Z378 u24 24)⟩,⟨(R Z1339 u82 82),Z5510,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2342,(R Z6191 u82 82),Z2342,Z2342⟩,⟨(R u127 Z3248 127),(R Z6981 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4638,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1553,(R Z5694 u48 48),Z1553,Z1553⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6434,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3465,(R Z7138 u104 104),Z3465,Z3465⟩⟩,⟨⟨Z758,(R Z4890 u48 48),Z758,Z758⟩,⟨Z1899,(R Z5824 u48 48),Z1899,Z1899⟩,⟨(R u127 Z2847 127),Z6675,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3686,(R (R Z7273 u82 82) u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4036 u48 48),(R Z7613 u104 104),(R u65 Z238 65)⟩,⟨Z1247,(R (R Z5364 u38 38) u86 86),Z1247,Z1247⟩,⟨Z2211,Z6080,Z2211,Z2211⟩,⟨(R u116 Z3108 116),(R Z6880 u68 68),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u65 Z446 65),Z4494,Z7835,(R u65 Z446 65)⟩,⟨Z1401,(R Z5551 u38 38),Z1401,Z1401⟩,⟨Z2383,(R Z6226 u82 82),Z2383,Z2383⟩,⟨Z3264,Z7029,Z3264,Z3264⟩⟩,⟨⟨Z695,(R Z4714 u48 48),Z695,Z695⟩,⟨(R u88 Z1647 88),(R Z5723 u38 38),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u116 (R u84 Z2683 84) 116),Z6500,(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3536,Z7172,Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5102,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1970,(R Z5863 u48 48),Z1970,Z1970⟩,⟨(R u116 (R u88 Z2898 88) 116),(R Z6735 u68 68),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩,⟨Z3737,(R Z7296 u83 83),Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34409 ok34409)
