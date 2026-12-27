import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s22530 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214061338670) (lf 57349) (lf 57349)) (node (lf 102816082665643) (lf 95663149187118) (lf 102816082665643) (lf 102816082665643)) (node (lf 51133264076821) (lf 972882534013272102) (lf 51133264076821) (lf 51133264076821)) (node (lf 14020102025499227619420) (lf 9002857875967457067046) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 11476885643) (lf 981897981551394894) (lf 11476885643) (lf 11476885643)) (node (lf 33538661834789) (lf 1008906378532257846) (lf 33538661834789) (lf 33538661834789)) (node (lf 1843297) (lf 122608163618876) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 1044938474622943292) (lf 3326217) (lf 3326217))) (node (node (lf 14563860629) (lf 8264979093723850162192) (lf 14563860629) (lf 14563860629)) (node (lf 1548349) (lf 138554572243056) (lf 1548349) (lf 1548349)) (node (lf 136905372803303) (lf 115461539463250) (lf 136905372803303) (lf 136905372803303)) (lf 3195211)) (node (node (lf 1318945) (lf 1134992876326518812) (lf 1318945) (lf 1318945)) (node (lf 11953940565910645915652) (lf 105013293121556) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727597867061) (lf 1098959680724140052) (lf 68727597867061) (lf 68727597867061)) (lf 837759150552727568))) (node (node (node (lf 1204363) (lf 138549404860468) (lf 1204363) (lf 1204363)) (node (lf 11611234469) (lf 981880382318870574) (lf 11611234469) (lf 11611234469)) (node (lf 9076798002144061571222) (lf 972882534281707562) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 115457138689183988937637950) (lf 9002857878166480322602) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5301985295) (lf 1008923977362178134) (lf 5301985295) (lf 5301985295)) (node (lf 93091568025198314593337364) (lf 117660629778496) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 843811) (lf 115455096930372) (lf 843811) (lf 843811)) (node (lf 3260709) (lf 6174670916) (lf 3260709) (lf 3260709))) (node (node (lf 972878685320429704) (lf 138548129792016) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 68723839311901) (lf 1117012562409111636) (lf 68723839311901) (lf 68723839311901)) (node (lf 1974507) (lf 1099005860212703327) (lf 1974507) (lf 1974507)) (lf 3211609)) (node (node (lf 15101075617) (lf 819749693805723692) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519692063694914) (lf 1098983322371915796) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986667575) (lf 765702101975515172) (lf 7986667575) (lf 7986667575)) (lf 878296495806578716))) (node (node (node (lf 1351813) (lf 13087752250) (lf 1351813) (lf 1351813)) (node (lf 131403384938639) (lf 1080969471201902644) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133398278219) (lf 945860937054306354) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445859000902036996286) (lf 972875381953085490) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3422724115) (lf 1135039060579942512) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558581) (lf 8265123235300205346880) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990819) (lf 108858027147334) (lf 1990819) (lf 1990819)) (node (lf 3424565) (lf 115454895603786) (lf 3424565) (lf 3424565))) (node (node (lf 51131384569877) (lf 7084324429206577840156) (lf 51131384569877) (lf 51131384569877)) (node (lf 864795044787617948) (lf 122606687084582) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16175194347) (lf 6789140490831622602772) (lf 16175194347) (lf 16175194347)) (lf 3260771)) (node (node (lf 15369347237) (lf 9297996777246626889772) (lf 15369347237) (lf 15369347237)) (node (lf 62128917192783) (lf 90166329425956) (lf 62128917192783) (lf 62128917192783)) (node (lf 113643749955258445950943288) (lf 846766894463025188) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 1008913529384468508))) (node (node (node (lf 13356032135) (lf 13826023502) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 1008926169741606964) (lf 1466419) (lf 1466419)) (node (lf 68725987057749) (lf 101161445752888) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249018097) (lf 1044936275599687736) (lf 17249018097) (lf 17249018097))) (node (node (lf 83418980840616371454885892) (lf 783705505637187600) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1531963) (lf 15033172052) (lf 1531963) (lf 1531963)) (node (lf 7986815079) (lf 127556167467082) (lf 7986815079) (lf 7986815079)) (lf 3473729)) (node (node (lf 86441664369572614215221262) (lf 837755298235498524) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 105012488011784) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990771) (lf 801722102901522452) (lf 1990771) (lf 1990771)) (lf 3375485)) (node (node (lf 15637880999) (lf 963864884029325356) (lf 15637880999) (lf 15637880999)) (node (lf 1089990970954113218) (lf 1099000915631702052) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2056315) (lf 90166128148516) (lf 2056315) (lf 2056315)) (lf 13087637548)))) (node (node (node (node (lf 548869) (lf 1080971124630487086) (lf 548869) (lf 548869)) (node (lf 129205167055019) (lf 837765193840148526) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045637) (lf 1044940128051331110) (lf 64327672045637) (lf 64327672045637)) (node (lf 14020102025498824769596) (lf 9002956955159259398182) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1187973) (lf 1080977173353726030) (lf 1187973) (lf 1187973)) (node (lf 64324987412517) (lf 8265006138411358617658) (lf 64324987412517) (lf 64324987412517)) (node (lf 106390194929471084095471648) (lf 105015977672764) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3375389) (lf 9002983988851651575868) (lf 3375389) (lf 3375389))) (node (node (lf 12416458901) (lf 8043645186436697161744) (lf 12416458901) (lf 12416458901)) (node (lf 68723839311931) (lf 1008919572671791182) (lf 68723839311931) (lf 68723839311931)) (node (lf 16175145189) (lf 1098993770618060882) (lf 16175145189) (lf 16175145189)) (lf 3359055)) (node (node (lf 4362346513) (lf 8855446047466539712540) (lf 4362346513) (lf 4362346513)) (node (lf 12027736546106338197510) (lf 81370236403732) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 112434676543674628493180980) (lf 8560262109091584475156) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 927831143100301328))) (node (node (node (lf 1597587) (lf 12215148598) (lf 1597587) (lf 1597587)) (node (lf 12684992677) (lf 9298239972726016966702) (lf 12684992677) (lf 12684992677)) (node (lf 53332287348821) (lf 1044940128319766570) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105567) (lf 6936804531906789441586) (lf 2105567) (lf 2105567))) (node (node (lf 13892722831) (lf 1135024766928781398) (lf 13892722831) (lf 13892722831)) (node (lf 65424633258023) (lf 136352327729216) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925349) (lf 122610042732612) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 115454895603780) (lf 3211559) (lf 3211559))) (node (node (lf 6107144219) (lf 1116971880478834704) (lf 6107144219) (lf 6107144219)) (node (lf 68723570745373) (lf 1117024657037197396) (lf 68723570745373) (lf 68723570745373)) (node (lf 1974501) (lf 738665111048454152) (lf 1974501) (lf 1974501)) (lf 3391835)) (node (node (lf 417827) (lf 94563637559340) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 860280998322323492) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130743) (lf 8560054952304818077732) (lf 16712130743) (lf 16712130743)) (lf 837759151358033948))) (node (node (node (lf 1543577607) (lf 1008913531397734458) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664227982) (lf 15033172020) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 104576584825608357357961242) (lf 105015306584114) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067553) (lf 9002983983354093436978) (lf 8658067553) (lf 8658067553))) (node (node (lf 10403094675) (lf 774698304234946576) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058262908980) (lf 9298167925027583557696) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 7047258181) (lf 122608834805830) (lf 7047258181) (lf 7047258181)) (node (lf 3522871) (lf 972892974139195472) (lf 3522871) (lf 3522871))) (node (node (lf 10537361557) (lf 8264916049926136627228) (lf 10537361557) (lf 10537361557)) (node (lf 1135011022429847708) (lf 1004393985495842824) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16040943823) (lf 7748371182666264117268) (lf 16040943823) (lf 16040943823)) (lf 3309929)) (node (node (lf 10847144907794593103878) (lf 8855301941074556616748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1513271053890756686) (lf 122606553006116) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 136905775456473) (lf 7969840206738331500580) (lf 136905775456473) (lf 136905775456473)) (lf 1134996726765027356))) (node (node (node (lf 1188959098322862084) (lf 14362894422) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 133603213631667) (lf 1135039055815114804) (lf 133603213631667) (lf 133603213631667)) (node (lf 12839492374438441861204) (lf 122607895281720) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17248952513) (lf 103359462277180) (lf 17248952513) (lf 17248952513))) (node (node (lf 1237015) (lf 9297942718657935556624) (lf 1237015) (lf 1237015)) (node (lf 94902964506261946789871642) (lf 119861129461846) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16040927463) (lf 134155384815690) (lf 16040927463) (lf 16040927463)) (lf 3178821)) (node (node (lf 1564833) (lf 123155772080156) (lf 1564833) (lf 1564833)) (node (lf 1153027620231151776) (lf 1098983321566609416) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7718199347) (lf 6936804515414115024916) (lf 7718199347) (lf 7718199347)) (lf 3506557)) (node (node (lf 15637717129) (lf 1135001672419541036) (lf 15637717129) (lf 15637717129)) (node (lf 8929206034056095482002) (lf 860288695038050342) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255135803) (lf 945846087875969060) (lf 8255135803) (lf 8255135803)) (lf 1008900885470511148)))) (node (node (node (node (lf 1138821) (lf 107214866432052) (lf 1138821) (lf 1138821)) (node (lf 8633913990596238000266) (lf 8855301942174068244526) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48934106587207) (lf 860285396771553322) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249050813) (lf 7969822195638356869162) (lf 17249050813) (lf 17249050813))) (node (node (lf 1286277) (lf 119857706909780) (lf 1286277) (lf 1286277)) (node (lf 64325524332597) (lf 131953878499386) (lf 64325524332597) (lf 64325524332597)) (node (lf 140752589668512) (lf 122608834625604) (lf 140752589668512) (lf 140752589668512)) (node (lf 3522845) (lf 108857825738820) (lf 3522845) (lf 3522845))) (node (node (lf 14564139157) (lf 9298023783451228373008) (lf 14564139157) (lf 14564139157)) (node (lf 33539064438813) (lf 9298122896727891165262) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925227) (lf 1098997069152944216) (lf 1925227) (lf 1925227)) (lf 3293521)) (node (node (lf 10805813393) (lf 6862972516317008347180) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575865442498) (lf 945860935041040404) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1135043461982863588) (lf 6272640672762163413028) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 981891930814890000))) (node (node (node (lf 4630585349) (lf 981891933365026870) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 864793387331960884) (lf 1433647) (lf 1433647)) (node (lf 12691900407449987498068) (lf 1004406082942500914) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2056415) (lf 9002839868166017318962) (lf 2056415) (lf 2056415))) (node (node (lf 13892706439) (lf 1135026965952036954) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 963875879145603136) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925351) (lf 127556167467076) (lf 1925351) (lf 1925351)) (node (lf 3244331) (lf 1098997064119550020) (lf 3244331) (lf 3244331))) (node (node (lf 12550643867) (lf 9298140877041540218896) (lf 12550643867) (lf 12550643867)) (node (lf 139101174472891) (lf 9150566962934502342742) (lf 139101174472891) (lf 139101174472891)) (node (lf 2072805) (lf 846751501300236296) (lf 2072805) (lf 2072805)) (lf 3375457)) (node (node (lf 1466531) (lf 1135001672419278892) (lf 1466531) (lf 1466531)) (node (lf 61028331806791) (lf 860290893927120932) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577781943) (lf 801730898189238308) (lf 16577781943) (lf 16577781943)) (lf 13087506460))) (node (node (node (lf 4765048839) (lf 12886237248) (lf 4765048839) (lf 4765048839)) (node (lf 7583686701) (lf 113255335444532) (lf 7583686701) (lf 7583686701)) (node (lf 1126021967331868826) (lf 1098983324385181746) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8658034753) (lf 7969840217733447778360) (lf 8658034753) (lf 8658034753))) (node (node (lf 12013756563) (lf 774698306382430224) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 117661569302606) (lf 136902151184567) (lf 136902151184567)) (node (lf 6778560549) (lf 1099000917913403462) (lf 6778560549) (lf 6778560549)) (node (lf 3440955) (lf 1099005860212703312) (lf 3440955) (lf 3440955))) (node (node (lf 12684894365) (lf 783712102706954268) (lf 12684894365) (lf 12684894365)) (node (lf 516151) (lf 1004406080123928584) (lf 516151) (lf 516151)) (node (lf 16040714415) (lf 9002749779680795328532) (lf 16040714415) (lf 16040714415)) (lf 3309941)) (node (node (lf 15503581351) (lf 11543412780) (lf 15503581351) (lf 15503581351)) (node (lf 50033618231379) (lf 1004421475165995044) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641238713) (lf 90165322743844) (lf 136905641238713) (lf 136905641238713)) (lf 107213926858796))) (node (node (node (lf 1122437) (lf 15033983072) (lf 1122437) (lf 1122437)) (node (lf 1089973376620322978) (lf 8265006136212335362102) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 794719) (lf 105015977476156) (lf 794719) (lf 794719)) (node (lf 3219847) (lf 891816085681651772) (lf 3219847) (lf 3219847))) (node (node (lf 1499287) (lf 981863889644191760) (lf 1499287) (lf 1499287)) (node (lf 103916399648939) (lf 123159932829786) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040911047) (lf 6376095824) (lf 16040911047) (lf 16040911047)) (lf 3293509)) (node (node (lf 1564827) (lf 927827290783072284) (lf 1564827) (lf 1564827)) (node (lf 614467) (lf 860278798225293332) (lf 614467) (lf 614467)) (node (lf 16443662515) (lf 846758099175309332) (lf 16443662515) (lf 16443662515)) (lf 3408255)) (node (node (lf 127554490237064) (lf 8855446056262632734764) (lf 127554490237064) (lf 127554490237064)) (node (lf 51132995625029) (lf 105014501081126) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980598971) (lf 9003056033251550101540) (lf 16980598971) (lf 16980598971)) (lf 1116987276527599660)))) (node (node (node (node (lf 1138823) (lf 119859854393396) (lf 1138823) (lf 1138823)) (node (lf 4094009387) (lf 11677630510) (lf 4094009387) (lf 4094009387)) (node (lf 135804250415303) (lf 93464864260138) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007735) (lf 846770193400561706) (lf 1007735) (lf 1007735))) (node (node (lf 3154255887) (lf 131954482479188) (lf 3154255887) (lf 3154255887)) (node (lf 33538661720085) (lf 1008908577555513402) (lf 33538661720085) (lf 33538661720085)) (node (lf 942181) (lf 12818448452) (lf 942181) (lf 942181)) (node (lf 3522847) (lf 6174621764) (lf 3522847) (lf 3522847))) (node (node (lf 828750302433935496) (lf 119856431841296) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 35738221977629) (lf 1008923970718318676) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925291) (lf 127558314950748) (lf 1925291) (lf 1925291)) (lf 3408215)) (node (node (lf 1581217) (lf 8264925065921484406828) (lf 1581217) (lf 1581217)) (node (lf 8486466157489704943750) (lf 122605479362580) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 138555110105316) (lf 6936741473815424745508) (lf 138555110105316) (lf 138555110105316)) (lf 1080971122617221136))) (node (node (node (lf 1122437) (lf 1135007172595253302) (lf 1122437) (lf 1122437)) (node (lf 61026049810471) (lf 12885426228) (lf 61026049810471) (lf 61026049810471)) (node (lf 16711885015) (lf 1004411580500721714) (lf 16711885015) (lf 16711885015)) (node (lf 2023615) (lf 9002857882564526833714) (lf 2023615) (lf 2023615))) (node (node (lf 5435957257) (lf 1135030264486920288) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 1116998268757901376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990891) (lf 134148203995204) (lf 1990891) (lf 1990891)) (node (lf 3195187) (lf 9002956972751445442630) (lf 3195187) (lf 3195187))) (node (node (lf 12550627467) (lf 9298239956233342550032) (lf 12550627467) (lf 12550627467)) (node (lf 106115557073053) (lf 8855446081551400173658) (lf 106115557073053) (lf 106115557073053)) (node (lf 1957999) (lf 74772159954952) (lf 1957999) (lf 1957999)) (lf 3514795)) (node (node (lf 10773348923200854310916) (lf 9150404810258172526636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130856783569094) (lf 122606552907812) (lf 130856783569094) (lf 130856783569094)) (node (lf 66528306077753) (lf 6936804524210208047140) (lf 66528306077753) (lf 66528306077753)) (lf 963859940924637212))) (node (node (node (lf 13355786375) (lf 1008911880586788928) (lf 13355786375) (lf 13355786375)) (node (lf 4362444817) (lf 123151745450036) (lf 4362444817) (lf 4362444817)) (node (lf 53332555816989) (lf 105015709040696) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050873) (lf 972878680487919672) (lf 17249050873) (lf 17249050873))) (node (node (lf 46732801187861) (lf 9297933711458680799248) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581241) (lf 136353267253326) (lf 1581241) (lf 1581241)) (node (lf 2007269) (lf 122609640030282) (lf 2007269) (lf 2007269)) (node (lf 3350935) (lf 1044953867785830488) (lf 3350935) (lf 3350935))) (node (node (lf 270359) (lf 1008892084880834588) (lf 270359) (lf 270359)) (node (lf 1564855) (lf 1004411577682149384) (lf 1564855) (lf 1564855)) (node (lf 7584161873) (lf 9002776801278559600660) (lf 7584161873) (lf 7584161873)) (lf 3506553)) (node (node (lf 12416508069) (lf 131952938975276) (lf 12416508069) (lf 12416508069)) (node (lf 102158438002440724053245970) (lf 1044940127917113380) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9445854497302812229816) (lf 1044925280483311652) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 878304193461829676))) (node (node (node (lf 1171595) (lf 16913031292) (lf 1171595) (lf 1171595)) (node (lf 33538930286643) (lf 131953610063926) (lf 33538930286643) (lf 33538930286643)) (node (lf 1843423) (lf 103360468959292) (lf 1843423) (lf 1843423)) (node (lf 3178761) (lf 1044938474622894140) (lf 3178761) (lf 3178761))) (node (node (lf 12282159239) (lf 100065222246416) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 131956428636256) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076870068535266164902) (lf 134148203995216) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227975)) (node (node (lf 1826967) (lf 981870486714220572) (lf 1826967) (lf 1826967)) (node (lf 1459221260487139394) (lf 1004400583371014164) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16846315699) (lf 972858889278619668) (lf 16846315699) (lf 16846315699)) (lf 774708755769425936)) (node (node (lf 1400875) (lf 819750793317351470) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 91265841102886) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846250171) (lf 6936804525309719674918) (lf 16846250171) (lf 16846250171)) (lf 878304193596047406))))) (node (node (node (node (node (lf 90117) (lf 963877534318641198) (lf 90117) (lf 90117)) (node (lf 96218878664843) (lf 1080959575597154350) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327403610181) (lf 1004421475300212774) (lf 64327403610181) (lf 64327403610181)) (node (lf 14020102025499227619388) (lf 91264834371622) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1187979) (lf 1008919577168183374) (lf 1187979) (lf 1187979)) (node (lf 33538661834773) (lf 8265105215404137693238) (lf 33538661834773) (lf 33538661834773)) (node (lf 106390194929471084095537232) (lf 945860937725395004) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3277077) (lf 1098981670956695612) (lf 3277077) (lf 3277077))) (node (node (lf 12416376969) (lf 105562780467216) (lf 12416376969) (lf 12416376969)) (node (lf 35738222026805) (lf 138555109113976) (lf 35738222026805) (lf 35738222026805)) (node (lf 16175145191) (lf 122609640112210) (lf 16175145191) (lf 16175145191)) (lf 3244363)) (node (node (lf 2214830097) (lf 8265105201110486532124) (lf 2214830097) (lf 2214830097)) (node (lf 56630687948871) (lf 81370236354580) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528305913909) (lf 7969939277134040809492) (lf 66528305913909) (lf 66528305913909)) (lf 864780748316999696))) (node (node (node (lf 1335435) (lf 138551552344116) (lf 1335435) (lf 1335435)) (node (lf 12684992683) (lf 1080959575597416494) (lf 12684992683) (lf 12684992683)) (node (lf 9076798002144061472918) (lf 1004421475568648234) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105595) (lf 93463857627178) (lf 2105595) (lf 2105595))) (node (node (lf 9731956875) (lf 1080981569252753494) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 119859653066816) (lf 1499191) (lf 1499191)) (node (lf 942187) (lf 122609640030276) (lf 942187) (lf 942187)) (node (lf 3309861) (lf 127550328799300) (lf 3309861) (lf 3309861))) (node (node (lf 972878685320413320) (lf 981863889644453904) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 33538661785629) (lf 1135026961187029076) (lf 33538661785629) (lf 33538661785629)) (node (lf 2072811) (lf 1099005867393450088) (lf 2072811) (lf 2072811)) (lf 3227993)) (node (node (lf 303139) (lf 837764092583641132) (lf 303139) (lf 303139)) (node (lf 12175256455500754599946) (lf 1099000914557960212) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712130803) (lf 7748398213060121411620) (lf 16712130803) (lf 16712130803)) (lf 89620667072540))) (node (node (node (lf 11074183301) (lf 927848738104918074) (lf 11074183301) (lf 11074183301)) (node (lf 855780147877691534) (lf 1135012667535654964) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133398278171) (lf 1004418177570586674) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105473) (lf 1044932977064804402) (lf 2105473) (lf 2105473))) (node (node (lf 5570207763) (lf 1135043458626453624) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136309) (lf 9150566950839874437184) (lf 66524279136309) (lf 66524279136309)) (node (lf 8929278100447367282850) (lf 122608834707526) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 1098993765584617546) (lf 3359031) (lf 3359031))) (node (node (lf 10478020867438799962132) (lf 94568469331996) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1135012671898730668) (lf 122608834625599) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16175194343) (lf 6936714443421567451156) (lf 16175194343) (lf 16175194343)) (lf 3342691)) (node (node (lf 1026915284114751620) (lf 105564659515436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53331750412305) (lf 122606552956964) (lf 53331750412305) (lf 53331750412305)) (node (lf 113643749955258445950812216) (lf 7305757420083579682852) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1080971123422527516))) (node (node (node (lf 7305658333200028598407) (lf 1335380) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32439284441139) (lf 1080983764853276724) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332555767837) (lf 1004418177973239864) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249018081) (lf 1098979471933440056) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537312403) (lf 8264925050528321617936) (lf 10537312403) (lf 10537312403)) (node (lf 33539064487979) (lf 16107044948) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047274567) (lf 127550328922186) (lf 7047274567) (lf 7047274567)) (lf 3506497)) (node (node (lf 1319067) (lf 105563585773596) (lf 1319067) (lf 1319067)) (node (lf 869299194305118368) (lf 122604674056200) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852679251) (lf 7969795161945964691476) (lf 7852679251) (lf 7852679251)) (lf 3391869)) (node (node (lf 15637733513) (lf 981879282807242796) (lf 15637733513) (lf 15637733513)) (node (lf 981902380672499858) (lf 1004396186532397094) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389615707) (lf 1044925280483409956) (lf 8389615707) (lf 8389615707)) (lf 107213927120940)))) (node (node (node (node (lf 155655) (lf 1116999921649516590) (lf 155655) (lf 155655)) (node (lf 6862972516324592599178) (lf 105564793733166) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132995510293) (lf 1098983323579875366) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599029) (lf 6936777505910978658346) (lf 16980599029) (lf 16980599029))) (node (node (lf 11611119761) (lf 1135020368882270286) (lf 11611119761) (lf 11611119761)) (node (lf 64324987412501) (lf 9298023806540972556346) (lf 64324987412501) (lf 64324987412501)) (node (lf 106390194929471083827036192) (lf 122608163717180) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3391773) (lf 1098981670956793916) (lf 3391773) (lf 3391773))) (node (node (lf 14563942549) (lf 8265006115321614434320) (lf 14563942549) (lf 14563942549)) (node (lf 33539064504365) (lf 1135020364117213262) (lf 33539064504365) (lf 33539064504365)) (node (lf 16712016101) (lf 1099000918718709842) (lf 16712016101) (lf 16712016101)) (lf 3178833)) (node (node (lf 6509830161) (lf 9298167905236374257692) (lf 6509830161) (lf 6509830161)) (node (lf 12027736550504384708614) (lf 122605479215124) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104933028083) (lf 9002983966861419020308) (lf 139104933028083) (lf 139104933028083)) (lf 89619862028304))) (node (node (node (lf 7158066364012550996100) (lf 13087719478) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12684992677) (lf 864791188308672564) (lf 12684992677) (lf 12684992677)) (node (lf 66526426882133) (lf 1098983323848310826) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105535) (lf 7305739413381651562546) (lf 2105535) (lf 2105535))) (node (node (lf 11745222795) (lf 1008926174237950042) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855654) (lf 138551351017536) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990885) (lf 12818546756) (lf 1990885) (lf 1990885)) (node (lf 3260711) (lf 1098993765584617540) (lf 3260711) (lf 3260711))) (node (node (lf 6107389979) (lf 1134986279256752144) (lf 6107389979) (lf 6107389979)) (node (lf 95509714816837451367415836) (lf 1135039055815114836) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 2072817) (lf 7969732104954111623176) (lf 2072817) (lf 2072817)) (lf 3490139)) (node (node (lf 1351843) (lf 981879282806980652) (lf 1351843) (lf 1351843)) (node (lf 1695823) (lf 860285396368900132) (lf 1695823) (lf 1695823)) (node (lf 16577880279) (lf 9002776810074652622884) (lf 16577880279) (lf 16577880279)) (lf 878304192388087836))) (node (node (node (lf 2617319431) (lf 1080966176089964602) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 16107044916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584825608357357895706) (lf 122607492628530) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067521) (lf 1098976173398655026) (lf 8658067521) (lf 8658067521))) (node (node (lf 12013707411) (lf 6715389541134645952528) (lf 12013707411) (lf 12013707411)) (node (lf 1405189058732695604) (lf 9150666030031676768320) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 7047258149) (lf 1044943978019749958) (lf 7047258149) (lf 7047258149)) (node (lf 3277113) (lf 1098993765584617552) (lf 3277113) (lf 3277113))) (node (node (lf 103914386186389) (lf 8855211860285916020764) (lf 103914386186389) (lf 103914386186389)) (node (lf 1135012671898615964) (lf 860285394489851912) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16040943791) (lf 7969732111551181389844) (lf 16040943791) (lf 16040943791)) (lf 3285391)) (node (node (lf 10847144912192639614982) (lf 9150449846254446313516) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1513262256791076880) (lf 945860936114782244) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 141303956283625) (lf 846766896073637924) (lf 141303956283625) (lf 141303956283625)) (lf 1135014318951071772))) (node (node (node (lf 145136138895364) (lf 14631067738) (lf 145136138895364) (lf 145136138895364)) (node (lf 133602945163411) (lf 102266795671606) (lf 133602945163411) (lf 133602945163411)) (node (lf 12839366271999406669852) (lf 1044940129259290680) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17248821441) (lf 972880879511175228) (lf 17248821441) (lf 17248821441))) (node (node (lf 5838921751) (lf 864770297587728400) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665770) (lf 123159664394326) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16577798375) (lf 115455096930384) (lf 16577798375) (lf 16577798375)) (lf 3195205)) (node (node (lf 1826977) (lf 131951865233436) (lf 1826977) (lf 1826977)) (node (lf 1153027620231119008) (lf 1098953083654496264) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577896691) (lf 828743699860488212) (lf 16577896691) (lf 16577896691)) (lf 3539325)) (node (node (lf 15637880969) (lf 8265105209906579554348) (lf 15637880969) (lf 15637880969)) (node (lf 51133264076883) (lf 1004403883113906214) (lf 51133264076883) (lf 51133264076883)) (node (lf 16980599027) (lf 972867685640241188) (lf 16980599027) (lf 16980599027)) (lf 1008913530458210348)))) (node (node (node (node (lf 1204357) (lf 105564055535668) (lf 1204357) (lf 1204357)) (node (lf 8633913991695749628042) (lf 9150449847353957941294) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 103367511432038939215151126) (lf 860288695306485802) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549821) (lf 9002839863767970807850) (lf 16980549821) (lf 16980549821))) (node (node (lf 1417373) (lf 119859854393428) (lf 1417373) (lf 1417373)) (node (lf 31339638464533) (lf 136351925076026) (lf 31339638464533) (lf 31339638464533)) (node (lf 1153045214564909216) (lf 12818399300) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3359007) (lf 1098987168514752580) (lf 3359007) (lf 3359007))) (node (node (lf 12416458889) (lf 113259361976336) (lf 12416458889) (lf 12416458889)) (node (lf 68723570860077) (lf 9298140911126400680014) (lf 68723570860077) (lf 68723570860077)) (node (lf 7181262891) (lf 1099000919121363032) (lf 7181262891) (lf 7181262891)) (lf 3342673)) (node (node (lf 12953329821) (lf 7084333445201925619756) (lf 12953329821) (lf 12953329821)) (node (lf 963883583311200390) (lf 1004418175557320724) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 138555110105330) (lf 6936723459416915230756) (lf 138555110105330) (lf 138555110105330)) (lf 1008895936393117712))) (node (node (node (lf 2483200005) (lf 1008913531129298998) (lf 2483200005) (lf 2483200005)) (node (lf 3154468903) (lf 12482723892) (lf 3154468903) (lf 3154468903)) (node (lf 1549291054346977364) (lf 105015306387506) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2056383) (lf 846774591044419634) (lf 2056383) (lf 2056383))) (node (node (lf 13892968591) (lf 1080987066810892384) (lf 13892968591) (lf 13892968591)) (node (lf 135801968418983) (lf 981890277923520576) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990887) (lf 127550328922180) (lf 1990887) (lf 1990887)) (node (lf 3309867) (lf 134148203970628) (lf 3309867) (lf 3309867))) (node (node (lf 14698127515) (lf 8855446040869469945872) (lf 14698127515) (lf 14698127515)) (node (lf 103916399599773) (lf 9298140915524447191126) (lf 103916399599773) (lf 103916399599773)) (node (lf 16980418733) (lf 7305757404690416893960) (lf 16980418733) (lf 16980418733)) (lf 3408225)) (node (node (lf 1351717) (lf 7084369473998944649260) (lf 1351717) (lf 1351717)) (node (lf 61028197556295) (lf 1004406082002976804) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577650871) (lf 801730898994544676) (lf 16577650871) (lf 16577650871)) (lf 927848736091652124))) (node (node (node (lf 9597689991) (lf 13087801408) (lf 9597689991) (lf 9597689991)) (node (lf 4362461201) (lf 1008919572671742004) (lf 4362461201) (lf 4362461201)) (node (lf 137453853434010) (lf 1099000916571226162) (lf 137453853434010) (lf 137453853434010)) (node (lf 8657969249) (lf 846777891189915704) (lf 8657969249) (lf 8657969249))) (node (node (lf 14161436819) (lf 8264916043329066860560) (lf 14161436819) (lf 14161436819)) (node (lf 1515703) (lf 119860592590926) (lf 1515703) (lf 1515703)) (node (lf 1908965) (lf 6375997514) (lf 1908965) (lf 1908965)) (node (lf 3506491) (lf 972892974407680082) (lf 3506491) (lf 3506491))) (node (node (lf 12684861589) (lf 10469408796) (lf 12684861589) (lf 12684861589)) (node (lf 516143) (lf 105012487815176) (lf 516143) (lf 516143)) (node (lf 8855513644349823500462) (lf 747678906567671828) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3252619)) (node (node (lf 12282290311) (lf 117659287601196) (lf 12282290311) (lf 12282290311)) (node (lf 63228026216531) (lf 105014367060004) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905641107641) (lf 945846087204765732) (lf 136905641107641) (lf 136905641107641)) (lf 819749701120606252))) (node (node (node (lf 1187977) (lf 16107462768) (lf 1187977) (lf 1187977)) (node (lf 1089971177395601554) (lf 113261912113206) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778331) (lf 891817742196850748) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 7969885255928744820796) (lf 3285391) (lf 3285391))) (node (node (lf 1761431) (lf 1008885487811067920) (lf 1761431) (lf 1761431)) (node (lf 103916399583387) (lf 131956025983066) (lf 103916399583387) (lf 103916399583387)) (node (lf 16040911015) (lf 14966030416) (lf 16040911015) (lf 16040911015)) (lf 3342661)) (node (node (lf 1826971) (lf 8043708243428550230044) (lf 1826971) (lf 1826971)) (node (lf 680003) (lf 1004393986301149204) (lf 680003) (lf 680003)) (node (lf 16577880275) (lf 9002857866071852417044) (lf 16577880275) (lf 16577880275)) (lf 3506559)) (node (node (lf 1044936279761125512) (lf 9298167914032467279916) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 64327672045651) (lf 122606687125542) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315739) (lf 6936741474914936373286) (lf 16846315739) (lf 16846315739)) (lf 1116999921515298860)))) (node (node (node (node (lf 1204359) (lf 123158389325876) (lf 1204359) (lf 1204359)) (node (lf 33538124898341) (lf 123156980039726) (lf 33538124898341) (lf 33538124898341)) (node (lf 135804116164807) (lf 1004411579963850794) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007727) (lf 846770193803214890) (lf 1007727) (lf 1007727))) (node (node (lf 5301739535) (lf 136352529055828) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299813) (lf 8265105217603160948794) (lf 64325524299813) (lf 64325524299813)) (node (lf 876647) (lf 6375997508) (lf 876647) (lf 876647)) (node (lf 3178789) (lf 134148203823172) (lf 3178789) (lf 3178789))) (node (node (lf 972865490509791368) (lf 123154966773776) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 68723839311925) (lf 1135024762163740756) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040943787) (lf 134148203970623) (lf 16040943787) (lf 16040943787)) (lf 3424599)) (node (node (lf 1843361) (lf 8855220876281263800364) (lf 1843361) (lf 1843361)) (node (lf 58829979639883) (lf 1044940126843371540) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023543) (lf 765702101170208804) (lf 2023543) (lf 2023543)) (lf 1134996725959720976))) (node (node (node (lf 10000343173) (lf 1135014320695902262) (lf 10000343173) (lf 10000343173)) (node (lf 96218744414351) (lf 105558753935412) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711950553) (lf 122607492481074) (lf 16711950553) (lf 16711950553)) (node (lf 1958111) (lf 97861904138290) (lf 1958111) (lf 1958111))) (node (node (lf 10805715081) (lf 1117024659922944112) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651826838) (lf 1135012667535818816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925315) (lf 134155384815684) (lf 1925315) (lf 1925315)) (node (lf 3227955) (lf 9002983994349209714758) (lf 3227955) (lf 3227955))) (node (node (lf 14698111115) (lf 9298275985030361579536) (lf 14698111115) (lf 14698111115)) (node (lf 139101174472877) (lf 9150593986731289870426) (lf 139101174472877) (lf 139101174472877)) (node (lf 7584211023) (lf 9002983960264349253640) (lf 7584211023) (lf 7584211023)) (lf 3539297)) (node (node (lf 10773348927598900822020) (lf 7084387488397454164012) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 122059683840142) (lf 891817740586237988) (lf 122059683840142) (lf 122059683840142)) (node (lf 66528305946681) (lf 828752496758816804) (lf 66528305946681) (lf 66528305946681)) (lf 981874339434151964))) (node (node (node (lf 11208351879) (lf 1080969474624847936) (lf 11208351879) (lf 11208351879)) (node (lf 7583834157) (lf 131948912214068) (lf 7583834157) (lf 7583834157)) (node (lf 68725718605909) (lf 122607895085112) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050865) (lf 1098979471933341752) (lf 17249050865) (lf 17249050865))) (node (node (lf 10182836931262867980292) (lf 783705503489703952) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16711688377) (lf 138552290541646) (lf 16711688377) (lf 16711688377)) (node (lf 1876133) (lf 118753631862858) (lf 1876133) (lf 1876133)) (node (lf 3375425) (lf 1098997064119582808) (lf 3375425) (lf 3375425))) (node (node (lf 778273) (lf 100066027552796) (lf 778273) (lf 778273)) (node (lf 1564847) (lf 74773166637064) (lf 1564847) (lf 1564847)) (node (lf 16175194345) (lf 6789203541226405904404) (lf 16175194345) (lf 16175194345)) (lf 3539321)) (node (node (lf 11208532105) (lf 136350985551916) (lf 11208532105) (lf 11208532105)) (node (lf 102158438020455122562727954) (lf 1044925280483532836) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9187586568371679461560) (lf 1098968476817063972) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 864785697394393132))) (node (node (node (lf 1269899) (lf 113255335444515) (lf 1269899) (lf 1269899)) (node (lf 31339638579237) (lf 136351656640566) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827035) (lf 122608163569724) (lf 1827035) (lf 1827035)) (node (lf 3211529) (lf 945859281344397372) (lf 3211529) (lf 3211529))) (node (node (lf 14429905047) (lf 8264961079325340647440) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 136354475212896) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1908841) (lf 134155384815696) (lf 1908841) (lf 1908841)) (lf 3293511)) (node (node (lf 1564815) (lf 1008892084881096732) (lf 1564815) (lf 1564815)) (node (lf 1459212463387459588) (lf 860288693830090772) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16309182643) (lf 81370035027988) (lf 16309182643) (lf 16309182643)) (lf 89619861766160)) (node (node (lf 32438747504683) (lf 837765192095268910) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135158293) (lf 122606687223846) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846119099) (lf 828753596270444582) (lf 16846119099) (lf 16846119099)) (lf 11678277678))))) (node (node (node (node (node (lf 155653) (lf 981891932828155950) (lf 155653) (lf 155653)) (node (lf 129204361732267) (lf 819750795330633774) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933972254741) (lf 105014501277734) (lf 48933972254741) (lf 48933972254741)) (node (lf 114852675792889672658288700) (lf 945847186716393510) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11611119755) (lf 1008919579315667022) (lf 11611119755) (lf 11611119755)) (node (lf 64325524299827) (lf 105565599039546) (lf 64325524299827) (lf 64325524299827)) (node (lf 106389051217826615441096736) (lf 1004418178241675324) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3293461) (lf 9002956967253887303740) (lf 3293461) (lf 3293461))) (node (node (lf 14563860617) (lf 7600923328666862616592) (lf 14563860617) (lf 14563860617)) (node (lf 35738222026797) (lf 963883575726997582) (lf 35738222026797) (lf 35738222026797)) (node (lf 16712016103) (lf 1044950569250971730) (lf 16712016103) (lf 16712016103)) (lf 3260747)) (node (node (lf 4362346525) (lf 8265123215508996046876) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504854511682) (lf 122605479165972) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727329169461) (lf 945837291782946836) (lf 68727329169461) (lf 68727329169461)) (lf 10939924496))) (node (node (node (lf 1597579) (lf 878304194132918326) (lf 1597579) (lf 1597579)) (node (lf 12684992683) (lf 8855446057362144362542) (lf 12684992683) (lf 12684992683)) (node (lf 9076798001593970114710) (lf 105014769713194) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105591) (lf 9002983978956046925866) (lf 2105591) (lf 2105591))) (node (node (lf 9731956871) (lf 1080981571400237142) (lf 9731956871) (lf 9731956871)) (node (lf 31339772796967) (lf 123158187999296) (lf 31339772796967) (lf 31339772796967)) (node (lf 106994141370981130044981282) (lf 118760074313796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326245) (lf 134148203872324) (lf 3326245) (lf 3326245))) (node (node (lf 1269787) (lf 1008885487811330064) (lf 1269787) (lf 1269787)) (node (lf 68723570810925) (lf 1117015860944044116) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980467885) (lf 6272631650169745866760) (lf 16980467885) (lf 16980467885)) (lf 3277145)) (node (node (lf 319523) (lf 864785690750517292) (lf 319523) (lf 319523)) (node (lf 12175328513094792527882) (lf 860278799299035172) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712130791) (lf 7969759141945038684196) (lf 16712130791) (lf 16712130791)) (lf 107212853116956))) (node (node (node (lf 1105927) (lf 963872585778118714) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260774) (lf 13825065012) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133398212635) (lf 972882534818578482) (lf 51133398212635) (lf 51133398212635)) (node (lf 8658067577) (lf 7969939293626715226162) (lf 8658067577) (lf 8658067577))) (node (node (lf 5570453523) (lf 85771570872336) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023607) (lf 9298140903429819285568) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876069) (lf 1004418178912763974) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 1098997064119550026) (lf 3424567) (lf 3424567))) (node (node (lf 85837127663781805736280084) (lf 774704903452196892) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1135012671898730652) (lf 860277697908342792) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16175194319) (lf 738671707312914452) (lf 16175194319) (lf 16175194319)) (lf 3178857)) (node (node (lf 1368103) (lf 864785692092792876) (lf 1368103) (lf 1368103)) (node (lf 62127843434513) (lf 105014366961700) (lf 62127843434513) (lf 62127843434513)) (node (lf 113643749955258445145505848) (lf 846766894865678372) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1116982328255512604))) (node (node (node (lf 1122313) (lf 1597524) (lf 1122313) (lf 1122313)) (node (lf 92487031301390908245950482) (lf 1135026961187029044) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725987057693) (lf 972882535221231672) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018049) (lf 9002983986652628320312) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537312389) (lf 8855220860888101011472) (lf 10537312389) (lf 10537312389)) (node (lf 32439015923739) (lf 16643981396) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047274535) (lf 127558314950730) (lf 7047274535) (lf 7047274535)) (lf 3522881)) (node (node (lf 1319063) (lf 864776895999770652) (lf 1319063) (lf 1319063)) (node (lf 1153027620231151800) (lf 1044940126038065160) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852679219) (lf 8560090972305744085012) (lf 7852679219) (lf 7852679219)) (lf 3416479)) (node (node (lf 12416491657) (lf 1008900880974118956) (lf 12416491657) (lf 12416491657)) (node (lf 1089988771729391762) (lf 860285396503117862) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389615675) (lf 1098968476817162276) (lf 8389615675) (lf 8389615675)) (lf 963877534184423468)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135014320159031342) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633913991695816810658) (lf 864786791604420654) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327672045589) (lf 1098969576328912934) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980598973) (lf 6936804527508742930474) (lf 16980598973) (lf 16980598973))) (node (node (lf 1286289) (lf 117658683621460) (lf 1286289) (lf 1286289)) (node (lf 33538930286629) (lf 12482936890) (lf 33538930286629) (lf 33538930286629)) (node (lf 140752589668568) (lf 108864469516356) (lf 140752589668568) (lf 140752589668568)) (node (lf 3440925) (lf 9003056046445689634876) (lf 3440925) (lf 3440925))) (node (node (lf 12416360585) (lf 8855301925681393827856) (lf 12416360585) (lf 12416360585)) (node (lf 33539064504349) (lf 8265105228598277226574) (lf 33539064504349) (lf 33539064504349)) (node (lf 16712081641) (lf 118760074346584) (lf 16712081641) (lf 16712081641)) (lf 3211601)) (node (node (lf 6510092321) (lf 783720896652492844) (lf 6510092321) (lf 6510092321)) (node (lf 98531217821735768159698950) (lf 81370236452884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104933028069) (lf 1098959680724238356) (lf 139104933028069) (lf 139104933028069)) (lf 107212048072720))) (node (node (node (lf 1409359877) (lf 927848737836482614) (lf 1409359877) (lf 1409359877)) (node (lf 1417381) (lf 12214255668) (lf 1417381) (lf 1417381)) (node (lf 66526963769431) (lf 860290894866645042) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056439) (lf 828760193340211250) (lf 2056439) (lf 2056439))) (node (node (lf 13892706443) (lf 1008926176385433690) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 927847081992372288) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876163) (lf 6376095812) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 118753430536260) (lf 3309863) (lf 3309863))) (node (node (lf 10537361555) (lf 8265105194513416765456) (lf 10537361555) (lf 10537361555)) (node (lf 106115557187757) (lf 1135043453861691476) (lf 106115557187757) (lf 106115557187757)) (node (lf 16980517037) (lf 6936741458422261956616) (lf 16980517037) (lf 16980517037)) (lf 3277149)) (node (node (lf 1368227) (lf 1008900880973856812) (lf 1368227) (lf 1368227)) (node (lf 44535523139655) (lf 1004400584444756004) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880247) (lf 6789203550022498926628) (lf 16577880247) (lf 16577880247)) (lf 864780749122306076))) (node (node (node (lf 4764803079) (lf 1135009371618508858) (lf 4764803079) (lf 4764803079)) (node (lf 4362461229) (lf 16643981364) (lf 4362461229) (lf 4362461229)) (node (lf 137453853434066) (lf 1044940128856637490) (lf 137453853434066) (lf 137453853434066)) (node (lf 8658034801) (lf 9003056040948131495986) (lf 8658034801) (lf 8658034801))) (node (node (lf 14161191059) (lf 7084324422609508073488) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 9298239982621621616704) (lf 12953526455) (lf 12953526455)) (node (lf 7852564549) (lf 1044943972181205062) (lf 7852564549) (lf 7852564549)) (node (lf 3359035) (lf 1044953867785797712) (lf 3359035) (lf 3359035))) (node (node (lf 12684861595) (lf 9297933718055750565916) (lf 12684861595) (lf 12684861595)) (node (lf 532543) (lf 860288693024784392) (lf 532543) (lf 532543)) (node (lf 16040911055) (lf 738671708923527188) (lf 16040911055) (lf 16040911055)) (lf 3482023)) (node (node (lf 12282355879) (lf 9298023798844391161900) (lf 12282355879) (lf 12282355879)) (node (lf 1513271052884099088) (lf 1004418176631062564) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 141303956283609) (lf 8560136017098110894116) (lf 141303956283609) (lf 141303956283609)) (lf 878297596391964716))) (node (node (node (lf 145136608681988) (lf 14631329882) (lf 145136608681988) (lf 145136608681988)) (node (lf 133603213598867) (lf 105565330604086) (lf 133603213598867) (lf 133603213598867)) (node (lf 12839492372788973043740) (lf 1098983324787834936) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3162371) (lf 103360267583548) (lf 3162371) (lf 3162371))) (node (node (lf 1237139) (lf 9664102416) (lf 1237139) (lf 1237139)) (node (lf 94905178124558541550665754) (lf 131955757547606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638257863) (lf 122609640030288) (lf 15638257863) (lf 15638257863)) (lf 3227973)) (node (node (lf 1269911) (lf 136349911810076) (lf 1269911) (lf 1269911)) (node (lf 565315) (lf 860277698713649172) (lf 565315) (lf 565315)) (node (lf 16846332147) (lf 828743700665794580) (lf 16846332147) (lf 16846332147)) (lf 3359103)) (node (node (lf 101166211170440) (lf 8265123224305089069100) (lf 101166211170440) (lf 101166211170440)) (node (lf 48933972369477) (lf 860290894061338662) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980599019) (lf 9002983975657512042532) (lf 16980599019) (lf 16980599019)) (lf 1080958479508570156)))) (node (node (node (node (lf 1335429) (lf 1597492) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 9298023799943902789678) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215052822) (lf 860290894329774122) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153060609606975676) (lf 846770192997908522) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 774704907479498884) (lf 123156241842260) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 64325255864357) (lf 138550948364346) (lf 64325255864357) (lf 64325255864357)) (node (lf 843877) (lf 6375948356) (lf 843877) (lf 843877)) (node (lf 3440927) (lf 5369315396) (lf 3440927) (lf 3440927))) (node (node (lf 14563942537) (lf 9664364560) (lf 14563942537) (lf 14563942537)) (node (lf 68723570860061) (lf 9150593980134220103758) (lf 68723570860061) (lf 68723570860061)) (node (lf 1958123) (lf 127556167467100) (lf 1958123) (lf 1958123)) (lf 3162451)) (node (node (lf 15100813469) (lf 95669054717996) (lf 15100813469) (lf 15100813469)) (node (lf 1035941177349128326) (lf 972882532805312532) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355885498596) (lf 7969741127546529169444) (lf 136355885498596) (lf 136355885498596)) (lf 1008913528579162128))) (node (node (node (lf 4630683653) (lf 1080963977066709046) (lf 4630683653) (lf 4630683653)) (node (lf 7449468971) (lf 102260219002932) (lf 7449468971) (lf 7449468971)) (node (lf 1549304248486510676) (lf 122607492431922) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2023663) (lf 846774591849726002) (lf 2023663) (lf 2023663))) (node (node (lf 7600842263877932630150) (lf 1080987068958376032) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7010591510958326464662) (lf 1008911876090396736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892547) (lf 127558314950724) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 1099005860212703300) (lf 3457325) (lf 3457325))) (node (node (lf 12550627475) (lf 9298167898639304491024) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021037) (lf 9150593984532266614870) (lf 139100906021037) (lf 139100906021037)) (node (lf 2072749) (lf 8560136001704948105224) (lf 2072749) (lf 2072749)) (lf 3440993)) (node (node (lf 10773132750418740527108) (lf 100067101294636) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 100949364644900102929432590) (lf 105014366863396) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2039929) (lf 8560090981101837107236) (lf 2039929) (lf 2039929)) (lf 89620667334684))) (node (node (node (lf 10134560903) (lf 107215269298240) (lf 10134560903) (lf 10134560903)) (node (lf 7583834159) (lf 117653516222516) (lf 7583834159) (lf 7583834159)) (node (lf 53332555817045) (lf 860290895269298232) (lf 53332555817045) (lf 53332555817045)) (node (lf 8657969217) (lf 9002857885863061717048) (lf 8657969217) (lf 8657969217))) (node (node (lf 7748434236364146507923) (lf 8855211853688846254096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 123159127523406) (lf 16711622839) (lf 16711622839)) (node (lf 16443580645) (lf 14965932106) (lf 16443580645) (lf 16443580645)) (node (lf 3522875) (lf 9002984000946279481426) (lf 3522875) (lf 3522875))) (node (node (lf 846764701413228692) (lf 85767544537116) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1581247) (lf 122604673859592) (lf 1581247) (lf 1581247)) (node (lf 1974385) (lf 7748380189865518874644) (lf 1974385) (lf 1974385)) (lf 3424633)) (node (node (lf 15503646887) (lf 119858310889516) (lf 15503646887) (lf 15503646887)) (node (lf 102158438020456222141603906) (lf 90166329573412) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141303956185305) (lf 972867685371641892) (lf 141303956185305) (lf 141303956185305)) (lf 878301994438541356))) (node (node (node (lf 1138699) (lf 16107724912) (lf 1138699) (lf 1138699)) (node (lf 1089973376418857106) (lf 12214501430) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 778327) (lf 1004411581171810364) (lf 778327) (lf 778327)) (node (lf 3318163) (lf 8560181066288524214332) (lf 3318163) (lf 3318163))) (node (node (lf 12282159251) (lf 1080943082922737680) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393259) (lf 136354072559706) (lf 138001394393259) (lf 138001394393259)) (node (lf 16577781927) (lf 127556167467088) (lf 16577781927) (lf 16577781927)) (lf 3162439)) (node (node (lf 1237135) (lf 8265069172313467502620) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 860280997248581652) (lf 1630403) (lf 1630403)) (node (lf 16577880243) (lf 81369229721620) (lf 16577880243) (lf 16577880243)) (lf 3539327)) (node (node (lf 127555698213000) (lf 9150666019036560490540) (lf 127555698213000) (lf 127555698213000)) (node (lf 51132995624981) (lf 1004411579695415334) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315707) (lf 6936777503711955402790) (lf 16846315707) (lf 16846315707)) (lf 1135001675037114412)))) (node (node (node (node (lf 1335431) (lf 131952334995508) (lf 1335431) (lf 1335431)) (node (lf 4094009381) (lf 131953073193006) (lf 4094009381) (lf 4094009381)) (node (lf 9076798002144061571270) (lf 93464864358442) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007711) (lf 846770194608521258) (lf 1007711) (lf 1007711))) (node (node (lf 5301723147) (lf 138551552344148) (lf 5301723147) (lf 5301723147)) (node (lf 64325524299797) (lf 113262583201856) (lf 64325524299797) (lf 64325524299797)) (node (lf 942183) (lf 14965932100) (lf 942183) (lf 942183)) (node (lf 3195173) (lf 115454224498756) (lf 3195173) (lf 3195173))) (node (node (lf 972878685320429716) (lf 131951059927056) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 35738221912093) (lf 1008926169741606996) (lf 35738221912093) (lf 35738221912093)) (node (lf 16846250155) (lf 134153237332060) (lf 16846250155) (lf 16846250155)) (lf 3490135)) (node (node (lf 12953329809) (lf 9150368781461153497132) (lf 12953329809) (lf 12953329809)) (node (lf 58829174300683) (lf 1044916484390510612) (lf 58829174300683) (lf 58829174300683)) (node (lf 8121147479) (lf 7305676355290286866468) (lf 8121147479) (lf 8121147479)) (lf 1135014318145765392))) (node (node (node (lf 11074084997) (lf 864793393975787578) (lf 11074084997) (lf 11074084997)) (node (lf 131403384971431) (lf 981890277923356724) (lf 131403384971431) (lf 131403384971431)) (node (lf 136354476007638) (lf 105015306485810) (lf 136354476007638) (lf 136354476007638)) (node (lf 1958079) (lf 972875381953036338) (lf 1958079) (lf 1958079))) (node (node (lf 87970662170760) (lf 1117024662070427760) (lf 87970662170760) (lf 87970662170760)) (node (lf 9076653868811560468630) (lf 8043744292016778559552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925283) (lf 108858027098182) (lf 1925283) (lf 1925283)) (node (lf 3277107) (lf 1098987168514932806) (lf 3277107) (lf 3277107))) (node (node (lf 14698373275) (lf 774704901304713244) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472861) (lf 9298167939321234718810) (lf 139101174472861) (lf 139101174472861)) (node (lf 7584210991) (lf 6125057704176870785044) (lf 7584210991) (lf 7584210991)) (lf 3162467)) (node (node (lf 88255274414894044026257412) (lf 102266124582956) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 130856783569038) (lf 1004411579561197604) (lf 130856783569038) (lf 130856783569038)) (node (lf 70926621024345) (lf 7969822192339821985828) (lf 70926621024345) (lf 70926621024345)) (lf 981891931620196380))) (node (node (node (lf 13355835527) (lf 1116998271643877440) (lf 13355835527) (lf 13355835527)) (node (lf 7583670289) (lf 138546787287092) (lf 7583670289) (lf 7583670289)) (node (lf 51133398294557) (lf 1004411580903374904) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050849) (lf 972878680487968824) (lf 17249050849) (lf 17249050849))) (node (node (lf 10182981046450943836164) (lf 7084333429808762830864) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711688377) (lf 14362001492) (lf 16711688377) (lf 16711688377)) (node (lf 16443547813) (lf 6376095818) (lf 16443547813) (lf 16443547813)) (lf 3408193)) (node (node (lf 221207) (lf 819740899725983772) (lf 221207) (lf 221207)) (node (lf 1581121) (lf 74773166686216) (lf 1581121) (lf 1581121)) (node (lf 17248952553) (lf 6936777493816350752788) (lf 17248952553) (lf 17248952553)) (lf 3187075)) (node (node (lf 15637733541) (lf 138550008840236) (lf 15637733541) (lf 15637733541)) (node (lf 133605361377491) (lf 1098983323445657636) (lf 133605361377491) (lf 133605361377491)) (node (lf 9445854497302006923448) (lf 891802891542118436) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 878307491996762156))) (node (node (node (lf 1400971) (lf 113262784577614) (lf 1400971) (lf 1400971)) (node (lf 31339638579221) (lf 138550679928886) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827031) (lf 105015977574460) (lf 1827031) (lf 1827031)) (node (lf 3227913) (lf 972880879511273532) (lf 3227913) (lf 3227913))) (node (node (lf 10134659209) (lf 102264245534736) (lf 10134659209) (lf 10134659209)) (node (lf 9224227824150619963546) (lf 138553498501216) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1621357445551800420) (lf 972892981051457618) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3342663)) (node (node (lf 1826959) (lf 1080949679992766492) (lf 1826959) (lf 1826959)) (node (lf 1459221259480481796) (lf 860290892853379092) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2007157) (lf 1098959680724041748) (lf 2007157) (lf 2007157)) (lf 819744752043212816)) (node (node (lf 90068884478223274941366282) (lf 864786790262145070) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51133264076869) (lf 945860936248999974) (lf 51133264076869) (lf 51133264076869)) (node (lf 2072701) (lf 846767994779959334) (lf 2072701) (lf 2072701)) (lf 13087653934))))) (node (node (node (node (node (lf 286725) (lf 1008913530592428078) (lf 286725) (lf 286725)) (node (lf 102816082649227) (lf 102266258800686) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327403610133) (lf 122606687322150) (lf 64327403610133) (lf 64327403610133)) (node (lf 14020102025499227422780) (lf 1098969576328691750) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1286283) (lf 1080977171206242382) (lf 1286283) (lf 1286283)) (node (lf 29140480991253) (lf 864793388674187322) (lf 29140480991253) (lf 29140480991253)) (node (lf 106390194929471084095537184) (lf 972882535489667132) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326229) (lf 972880879779774524) (lf 3326229) (lf 3326229))) (node (node (lf 10805747849) (lf 864770298930003984) (lf 10805747849) (lf 10805747849)) (node (lf 35738222026781) (lf 981897974504915022) (lf 35738222026781) (lf 35738222026781)) (node (lf 136905372803301) (lf 1044957723190165586) (lf 136905372803301) (lf 136905372803301)) (lf 3293515)) (node (node (lf 6509830173) (lf 9298140883638609985564) (lf 6509830173) (lf 6509830173)) (node (lf 12027664488512300269574) (lf 1004411578487455764) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 112434528969722038816768052) (lf 9002956945263654748180) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 13087408144))) (node (node (node (lf 1335443) (lf 864791194952532022) (lf 1335443) (lf 1335443)) (node (lf 1417387) (lf 9150666020136072118318) (lf 1417387) (lf 1417387)) (node (lf 1777753) (lf 122606955757610) (lf 1777753) (lf 1777753)) (node (lf 2105583) (lf 1098971775352143914) (lf 2105583) (lf 2105583))) (node (node (lf 11745239183) (lf 1135024764781297750) (lf 11745239183) (lf 11745239183)) (node (lf 30239992635415) (lf 131954281152576) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892581) (lf 118753631862852) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 972892974139195460) (lf 3162407) (lf 3162407))) (node (node (lf 3959660571) (lf 1080943082922999824) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810909) (lf 1135030259721961556) (lf 68723570810909) (lf 68723570810909)) (node (lf 16980517093) (lf 6936714436824497684488) (lf 16980517093) (lf 16980517093)) (lf 3359067)) (node (node (lf 352291) (lf 11543150636) (lf 352291) (lf 352291)) (node (lf 12175328519691862294538) (lf 1004393987374891044) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16712130775) (lf 765702102780821540) (lf 16712130775) (lf 16712130775)) (lf 878301993364799516))) (node (node (node (lf 1006706695) (lf 981891933633462330) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664260750) (lf 688180) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 67626072694859) (lf 1004421476105519154) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658067569) (lf 972875382221635634) (lf 8658067569) (lf 8658067569))) (node (node (lf 10134659219) (lf 6420241635954756255760) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023605) (lf 8855446067257749012544) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852597349) (lf 1004421477447696454) (lf 7852597349) (lf 7852597349)) (node (lf 3506487) (lf 134148203970634) (lf 3506487) (lf 3506487))) (node (node (lf 10478164998020239958042) (lf 8043555121041219354652) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 9298023808194401632412) (lf 860278797419986952) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16175194287) (lf 738671708118220820) (lf 16175194287) (lf 16175194287)) (lf 3211625)) (node (node (lf 10847144912193109418018) (lf 8265006130714777223212) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 62128917192721) (lf 90166329475108) (lf 62128917192721) (lf 62128917192721)) (node (lf 136905775554793) (lf 846766895268331556) (lf 136905775554793) (lf 136905775554793)) (lf 1116999920441557020))) (node (node (node (lf 1188959098322862084) (lf 14362001443) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 92487031319405306755432466) (lf 1135030259721961524) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 68725718556701) (lf 1004421476508172344) (lf 68725718556701) (lf 68725718556701)) (node (lf 17248952545) (lf 891816085010546748) (lf 17248952545) (lf 17248952545))) (node (node (lf 85771907383428) (lf 9150368766067990708240) (lf 85771907383428) (lf 85771907383428)) (node (lf 67623924949035) (lf 16912449620) (lf 67623924949035) (lf 67623924949035)) (node (lf 6912794663) (lf 134148203995210) (lf 6912794663) (lf 6912794663)) (lf 3547567)) (node (node (lf 1319055) (lf 119857237147676) (lf 1319055) (lf 1319055)) (node (lf 9445602264933595545760) (lf 1044909887320743944) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7986896979) (lf 9002812830075578630164) (lf 7986896979) (lf 7986896979)) (lf 3441021)) (node (node (lf 15637880997) (lf 1080958476085788716) (lf 15637880997) (lf 15637880997)) (node (lf 1089990970752647314) (lf 1004400584578973734) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255332443) (lf 7969939285930133831716) (lf 8255332443) (lf 8255332443)) (lf 981891932693938220)))) (node (node (node (node (lf 1106053) (lf 102265520603188) (lf 1106053) (lf 1106053)) (node (lf 8633859947400709554314) (lf 8265006131814288850990) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327135043605) (lf 1099000915765919782) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249050869) (lf 828755795293700138) (lf 17249050869) (lf 17249050869))) (node (node (lf 1417361) (lf 117660831105108) (lf 1417361) (lf 1417361)) (node (lf 33538930286613) (lf 123157785346106) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709958062240) (lf 108858027065412) (lf 123709958062240) (lf 123709958062240)) (node (lf 3490077) (lf 108857020432452) (lf 3490077) (lf 3490077))) (node (node (lf 14563844233) (lf 9150449830861283524624) (lf 14563844233) (lf 14563844233)) (node (lf 68723570860085) (lf 9150548944137946316878) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117024664621465828) (lf 122610042765400) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3244369)) (node (node (lf 1319069) (lf 6715398563727063498796) (lf 1319069) (lf 1319069)) (node (lf 127008023109831) (lf 122605479264276) (lf 127008023109831) (lf 127008023109831)) (node (lf 1135043461982863588) (lf 9003056024455457079316) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 963877532305375248))) (node (node (node (lf 2483101701) (lf 107214598209590) (lf 2483101701) (lf 2483101701)) (node (lf 1548461) (lf 100061195714612) (lf 1548461) (lf 1548461)) (node (lf 66526963769429) (lf 846774592856358962) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056431) (lf 7969822200036403380274) (lf 2056431) (lf 2056431))) (node (node (lf 11745222791) (lf 1080983770423492698) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730988573316399126) (lf 8043708263219759530048) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1876131) (lf 14966030404) (lf 1876131) (lf 1876131)) (node (lf 3162411) (lf 1044953867785797700) (lf 3162411) (lf 3162411))) (node (node (lf 10537361547) (lf 8265123208911926280208) (lf 10537361547) (lf 10537361547)) (node (lf 106115557187741) (lf 8265123247394833252438) (lf 106115557187741) (lf 106115557187741)) (node (lf 1974445) (lf 7969795155348894924808) (lf 1974445) (lf 1974445)) (lf 3318163)) (node (node (lf 1400995) (lf 1080958476085526572) (lf 1400995) (lf 1400995)) (node (lf 61028331806795) (lf 860288694903832612) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577781975) (lf 6936777502612443775012) (lf 16577781975) (lf 16577781975)) (lf 10940022812))) (node (node (node (lf 4764917767) (lf 1135014320964337722) (lf 4764917767) (lf 4764917767)) (node (lf 3154485265) (lf 16912449588) (lf 3154485265) (lf 3154485265)) (node (lf 122060489244826) (lf 1044957721042681906) (lf 122060489244826) (lf 122060489244826)) (node (lf 8658034785) (lf 846777890384609336) (lf 8658034785) (lf 8658034785))) (node (node (lf 12013723795) (lf 94567664025616) (lf 12013723795) (lf 12013723795)) (node (lf 12953526455) (lf 13825114190) (lf 12953526455) (lf 12953526455)) (node (lf 7852564517) (lf 1098987173548294214) (lf 7852564517) (lf 7852564517)) (node (lf 3391803) (lf 1098997064119550032) (lf 3391803) (lf 3391803))) (node (node (lf 10805813397) (lf 95667980976156) (lf 10805813397) (lf 10805813397)) (node (lf 516155) (lf 860290892048072712) (lf 516155) (lf 516155)) (node (lf 16040911023) (lf 8560027921910960783380) (lf 16040911023) (lf 16040911023)) (lf 3277173)) (node (node (lf 11745419399) (lf 113261241024556) (lf 11745419399) (lf 11745419399)) (node (lf 12396716473473078771728) (lf 972882533879054372) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 136905641238745) (lf 9002857874867945439268) (lf 136905641238745) (lf 136905641238745)) (lf 94568939159596))) (node (node (node (lf 1122439) (lf 15033720928) (lf 1122439) (lf 1122439)) (node (lf 837769598262853778) (lf 864791189650931766) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1826911) (lf 1099000916973879352) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 1098981670956597308) (lf 3187075) (lf 3187075))) (node (node (lf 1237127) (lf 79170474770448) (lf 1237127) (lf 1237127)) (node (lf 94905178124558541550600218) (lf 136353804124246) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638257831) (lf 118753631862864) (lf 15638257831) (lf 15638257831)) (lf 3260741)) (node (node (lf 1269903) (lf 138548935098396) (lf 1269903) (lf 1269903)) (node (lf 581699) (lf 1004392886789505044) (lf 581699) (lf 581699)) (node (lf 16443662547) (lf 9002839851673342902292) (lf 16443662547) (lf 16443662547)) (lf 3383707)) (node (node (lf 127555698213028) (lf 9298140892434703007788) (lf 127555698213028) (lf 127555698213028)) (node (lf 64327403610195) (lf 1004406082137194534) (lf 64327403610195) (lf 64327403610195)) (node (lf 16980599003) (lf 1098968476817260580) (lf 16980599003) (lf 16980599003)) (lf 1080971124496269356)))) (node (node (node (node (lf 1597573) (lf 13086916660) (lf 1597573) (lf 1597573)) (node (lf 3020251173) (lf 113261375242286) (lf 3020251173) (lf 3020251173)) (node (lf 119311441748167) (lf 105014769516586) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056863) (lf 7305757423382114566186) (lf 1056863) (lf 1056863))) (node (node (lf 1171471) (lf 123158389325908) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 981886979388637242) (lf 64325255864341) (lf 64325255864341)) (node (lf 876645) (lf 14965882948) (lf 876645) (lf 876645)) (node (lf 3490079) (lf 118753161986116) (lf 3490079) (lf 3490079))) (node (node (lf 14564139145) (lf 117657408552976) (lf 14564139145) (lf 14564139145)) (node (lf 35738221977645) (lf 981902372551442516) (lf 35738221977645) (lf 35738221977645)) (node (lf 2056427) (lf 127550328922204) (lf 2056427) (lf 2056427)) (lf 3277139)) (node (node (lf 1319057) (lf 783720898799976492) (lf 1319057) (lf 1319057)) (node (lf 1035945575395639430) (lf 105013293318164) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 138554908754148) (lf 6789167521225479897124) (lf 138554908754148) (lf 138554908754148)) (lf 1080953530431176720))) (node (node (node (lf 4630814725) (lf 1080971125167358006) (lf 4630814725) (lf 4630814725)) (node (lf 3154436111) (lf 1135009369000722484) (lf 3154436111) (lf 3154436111)) (node (lf 15101272279) (lf 891817741525762098) (lf 15101272279) (lf 15101272279)) (node (lf 2023647) (lf 846774592655032370) (lf 2023647) (lf 2023647))) (node (node (lf 1187857) (lf 1117015865977405536) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 1080969471202066496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892515) (lf 134153237332036) (lf 1892515) (lf 1892515)) (node (lf 3162419) (lf 945864779573641286) (lf 3162419) (lf 3162419))) (node (node (lf 14698111123) (lf 9150666003643397701648) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021021) (lf 9298167937122211463254) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135039063198040236) (lf 9002857859474782650376) (lf 1135039063198040236) (lf 1135039063198040236)) (lf 3490145)) (node (node (lf 10773348927599370608674) (lf 819749695819005996) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 131405532684431) (lf 90166329376804) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528306077785) (lf 9002812838871671652388) (lf 66528306077785) (lf 66528306077785)) (lf 107212853379100))) (node (node (node (lf 11208302727) (lf 981890282822516800) (lf 11208302727) (lf 11208302727)) (node (lf 7583686673) (lf 119852807913524) (lf 7583686673) (lf 7583686673)) (node (lf 68725987057755) (lf 1004406083345154104) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657838145) (lf 101160439021624) (lf 8657838145) (lf 8657838145))) (node (node (lf 1220629) (lf 9150359758868735950864) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 131955220676686) (lf 16711622839) (lf 16711622839)) (node (lf 15638241445) (lf 115455096930378) (lf 15638241445) (lf 15638241445)) (node (lf 3277117) (lf 1098993765584699474) (lf 3277117) (lf 3277117))) (node (node (lf 270363) (lf 981870486713958428) (lf 270363) (lf 270363)) (node (lf 1564859) (lf 891817738707189768) (lf 1564859) (lf 1564859)) (node (lf 7584211049) (lf 9002758786880050085908) (lf 7584211049) (lf 7584211049)) (lf 3449251)) (node (node (lf 8486322024707295297670) (lf 123156845821996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102157552558725185994768402) (lf 122606553104420) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9445854497302812360888) (lf 90166128050212) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 837764099630121004))) (node (node (node (lf 5033517067) (lf 16644595832) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 123157516910646) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778319) (lf 105015977525308) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 972880879511224380) (lf 3326211) (lf 3326211))) (node (node (lf 14429642899) (lf 1134986279256490000) (lf 14429642899) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 138553095848026) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15503777959) (lf 127550328922192) (lf 15503777959) (lf 15503777959)) (lf 3211591)) (node (node (lf 1564823) (lf 963856087936303132) (lf 1564823) (lf 1564823)) (node (lf 1728707) (lf 860285395295158292) (lf 1728707) (lf 1728707)) (node (lf 16846315731) (lf 945837291111743508) (lf 16846315731) (lf 16846315731)) (lf 734172510832263184)) (node (node (lf 127555698196616) (lf 9298239971626505338924) (lf 127555698196616) (lf 127555698196616)) (node (lf 64327135158341) (lf 122606687174694) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846250203) (lf 801731998506172454) (lf 16846250203) (lf 16846250203)) (lf 878301994572759086)))) (node (node (node (node (lf 1597575) (lf 131954482479156) (lf 1597575) (lf 1597575)) (node (lf 1351112876580225060) (lf 138550143057966) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 8191327264458147414166) (lf 1004418177033715754) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007679) (lf 8560136020396645777450) (lf 1007679) (lf 1007679))) (node (node (lf 5301723143) (lf 981902379597906006) (lf 5301723143) (lf 5301723143)) (node (lf 64324987297813) (lf 12885590080) (lf 64324987297813) (lf 64324987297813)) (node (lf 843843) (lf 115461539381316) (lf 843843) (lf 843843)) (node (lf 3227941) (lf 118753162035268) (lf 3227941) (lf 3227941))) (node (node (lf 972878684649324680) (lf 136349106503696) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 68723839311917) (lf 1080983764853276756) (lf 68723839311917) (lf 68723839311917)) (node (lf 16980517099) (lf 134155384815708) (lf 16980517099) (lf 16980517099)) (lf 3178841)) (node (node (lf 15100813457) (lf 9297942734051098345516) (lf 15100813457) (lf 15100813457)) (node (lf 58829979607051) (lf 1044957719029415956) (lf 58829979607051) (lf 58829979607051)) (node (lf 8121147447) (lf 765702101572861988) (lf 8121147447) (lf 8121147447)) (lf 774708756574732316))) (node (node (node (lf 1220741) (lf 12483584058) (lf 1220741) (lf 1220741)) (node (lf 131403384971407) (lf 1008911876090232884) (lf 131403384971407) (lf 131403384971407)) (node (lf 1794139) (lf 97862910869554) (lf 1794139) (lf 1794139)) (node (lf 1827007) (lf 1098976173398458418) (lf 1827007) (lf 1827007))) (node (node (lf 1204243) (lf 1135039058432458864) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 8265105220901695832128) (lf 1515577) (lf 1515577)) (node (lf 1990851) (lf 122608834658374) (lf 1990851) (lf 1990851)) (node (lf 3309875) (lf 134148203872330) (lf 3309875) (lf 3309875))) (node (node (lf 1286173) (lf 6862963500321660567580) (lf 1286173) (lf 1286173)) (node (lf 139100905906333) (lf 9298276037806919712880) (lf 139100905906333) (lf 139100905906333)) (node (lf 7449731119) (lf 6567779561946705330196) (lf 7449731119) (lf 7449731119)) (lf 3195235)) (node (node (lf 11611185285) (lf 837764094328520748) (lf 11611185285) (lf 11611185285)) (node (lf 1071978770998018190) (lf 105014366912548) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66527500640313) (lf 9002839860469435924516) (lf 66527500640313) (lf 66527500640313)) (lf 1008895937198424092))) (node (node (node (lf 11208417415) (lf 1135012670153392192) (lf 11208417415) (lf 11208417415)) (node (lf 7583834129) (lf 1008923970718318644) (lf 7583834129) (lf 7583834129)) (node (lf 68725718605853) (lf 105015709139000) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050817) (lf 972878680488017976) (lf 17249050817) (lf 17249050817))) (node (node (lf 10182981059645083369476) (lf 95667175669776) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2039993) (lf 14630469716) (lf 2039993) (lf 2039993)) (node (lf 1892455) (lf 14966030410) (lf 1892455) (lf 1892455)) (lf 3440961)) (node (node (lf 778267) (lf 102265050841116) (lf 778267) (lf 778267)) (node (lf 4362575929) (lf 1004418174752014344) (lf 4362575929) (lf 4362575929)) (node (lf 140753663541480) (lf 801722102096216084) (lf 140753663541480) (lf 140753663541480)) (lf 3219847)) (node (node (lf 12416508041) (lf 8043708252224643252268) (lf 12416508041) (lf 12416508041)) (node (lf 133605092909203) (lf 1098968476817285156) (lf 133605092909203) (lf 133605092909203)) (node (lf 9445854496202495295672) (lf 972867685371691044) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 11544059948))) (node (node (node (lf 11476787339) (lf 963883583041880142) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864371) (lf 981884780365381686) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827023) (lf 103360469008444) (lf 1827023) (lf 1827023)) (node (lf 3293449) (lf 103360267681852) (lf 3293449) (lf 3293449))) (node (node (lf 12416376981) (lf 837748701165731856) (lf 12416376981) (lf 12416376981)) (node (lf 9224227823600260169882) (lf 136355548954736) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1621361843598311524) (lf 1004421478253002834) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3162443)) (node (node (lf 8191210140627507527822) (lf 1116978477548601372) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11953940565910645915652) (lf 846758100181942292) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727597867093) (lf 7969885233938512265236) (lf 68727597867093) (lf 68727597867093)) (lf 878301992559493136)) (node (node (lf 90068884532266470469812234) (lf 11677368366) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672078421) (lf 1004418176765280294) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727329235005) (lf 846767995585265702) (lf 68727329235005) (lf 68727329235005)) (lf 927848737299611694))))))
set_option maxRecDepth 524288 in
private def p22530 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe061b683809e7b0d3c79e4f3386de3cca788c35b1e2109161ad824484970d6c125420b835e082a107c1af041d08360d7820c889b11ec2264599836216621ddc47f07750ee623f83b8877f11fc1df42b786b20ada15dc35905750af61ac82bc87c30ddc1f042ff86ae0bfa17cc35705f10bde1ab82f683af06b40eb4211835e0842137c1b104dd09ce0d8827287d30ddc1f443e386ee0f8a1cbc375072d109623e8424884711f4211442188fa108215ac35905690ae61ac82b884ef06c413b4271836209c213ac1b104e9084e0d78212872b0dd41ca439186ea0e421c9c37507250f9e1bb83e6883b11f420e441f88fa107a1b2c35506c90d9e1aa836686c70d541b1445188f61142227c47b089d114e23d8452891f11e4247448d88f21232248c47909210e661ba83989c0b0b5c7024fa386ee3e8a7b3c1931ecd3c6623e8f189e6f06c479b4f2386b23c8a7e3c4b30b213f16363871d8e721c72362c7570d893f0e02d817e9f83065c05e47518b0e0dfc37887509aaf03047034d539aa6355a7dfc19306d13ef60cc83688a4f147c29384c28733018427b83989f7702bc055802a86ff0db41bf4e0586b216a407882b89b0711c432b84869aab35541f78407080635da6aacd5507f60fdc6bc4d559b06103c75343e586ee0f926a9cd531aaa103c7024d5387f60fdc6a94fb986b6029c7884fb787f63aa2393c64f08ea3b641e887270e521dbc3b287310e323db40ac84129f6b193c21784631ee2061c39d81450d231b9c3484ed9825617a41e884489ba717c417c4d499a92374c6a283f51bad122e238848a9d5f11f423c843c9b133abc6c4840b1db13ece2a1854109853ec61ac80f105693ebe39a87558eae1d527b8c471030e118c2434e099b1a3acc1fc8ed69c0f0db401a80df1ee20dfa1f2c57b07c9355e6ab8e0907f2381a7d6cba31a160fe465d4e859ae63a141fc8e6e87cb034c1f24fab8cb63ce427a84c285f70d5c17d4fa982d605e408c4fa79f3e3e960c7816d02a93e8e23d847d07c113d627a84f30c813e8610082f884cb06a41324f9f831e0462509c257142537a61bb80cd07c935362f882fa9a9337a46a483f11a9937a620583f91bd13ce632d8f389f3b197c1b34f9b86ee0f927ccc7490cff1cbc33f4f97832e04827cac0f105753e4e1ba84ed07293a4e7498e9b075a3a9217ec35705f93e461ab85f105f93e3e32285810c0909261ad82489f1b0d540c98362838706ac26e81c29f17132427f4f89848a153e2a7854b098510d6208843486f70db41bd436b8cd60daa7c3c4c906fd3e1631686230bb93e0e07984209f030d5c2b6857105fd3dfe0d3807703fd3df60d582291ee91bc639786f09ef7058c0b681209ef3030c019829f07f63c6c7bbcf1701bd1a1639786849eeb01040e14f7389b2184c2c84f718de61a1e36c86869edf03640a24f6d885e121a7b5c3550cd606841b34f698cd606841b44f67867a3d9632f83689ec7192c1b04f6188e2194c1e384889ebf06741b44f5d8bd619643204f5b86ea11fc23e83989eb3067c7a441238cd6048a35bc07703f9124e3ae86b6824711e40d08492823f047c0b281228cf7034c1f442ad86a20ab2033c03106fa019c33d86ea9eaf00c41be4f5580563bfc13582b89ea700ac096817e9ea31ccc7a7c7650d153d3607981208bd717b42f584c29e9706747a4c0a701793d1e1aa866505a20daa7a2c35506d50ef623f80b307793d0e37187378e721cda7a0c03f018e00aa79fc0f103320b3c0904f3d8bd204ac1764f3b86ae17e479cc5410c813cde2bd80d304e53cd626581ba9e67139c028838a9e631a7433dc75f0cf519c6026806a8bbf1bac02686710cf601aa2edc5df0c4a176a797c66f0dd13cb610b81b89e57068c14d821b03793ca60c7811c9e4f02540a4814f02fd3c960a880bb012919d637886750d4606e2791c5b301f60ae2790c07b00f23c7e08380fd02fd0e062668035081e0e0278ec55d0ab6190278dc4cf053e06f278cc5b301f6108278bc6a10d071d2c3414f158b8e172c3204f1382ce0594124863505753c462a382489e1f01f404a4f0d88f2124a785c5c90baa1902784c1091e0f03fc0bf40c78192031c0bf46a789ca001c27f8f070d4d0ef62a883bc848f0d6c1234ef383623bca37fc47f07791bee39786fa8deb1d7437f466f8cde1bd2003c007000213940e44f078eba1d12357c75d0d5d1c5e079817e8ce719cc38b40098012000427183888e8f19c43a346bd8ce61af237bc6710ded1aa6354875f0d713c163af86a884870d6c12147078cea1c1a35dc75d0d4d1ac635d87530d613c0e0d581c29e0303340734eff81f203d40154efd81de03b4015436986aa0da277dc5ef0266114277cc4d30abd3bde366876f0ec1166606582728b27166425585929deb0c2c5434ef3819615c41394ef1831e03c40904eeb826204bc77541b9834606e2776c1ad096609a40eb4ee99c623bb47744e4f9c9e3bc413c828d1b653bc671a827b1b8d3bb67768dcf04f638e2718ce31052209e41468db69ddf18ac311813105f53bb613f82951b5d3ba67188ee89dd7032c01584bf04e938c67188285053636b2718cdbf050238c2774cdb91c520a2472a4e4f9c5a36ec1408e4e9dcf18ac3148ee580b6017c0bf4ee384aa097c4734ee1807e039a76fc36d080a0dea76ec18d06c1) (q (ReplayFast.packedGroup 6 0xd8a856c06b1e6206ea7ecc13d1fb1416e324905aa157028c052802aa153066c853c65d0921429609390a38bca0bb2850c3351f2106560ca8f0ca13f189c7738248a12f067416dc2db212d42762328146a1371b14368509989a20dfa84bc6651e893f4e18a8fd29e8301f40d78f409ea3061c09484591ea2121a84ac59d211e1d6439b871d091605642094947928e27bc22c894c928f115c2328946a1270d3c2f2853b0e7d424607d8424a11f16742e1508d86ae04c40bf508b82620bf277cc6230bea17e477c84c2a1131544843c0b3077d421648f908515fd413e075904ea10b0f1c57d5083a0c23ba2840c6cf0db941fe03e907ca06340c41be507d8a32083a80bc337202d2b6648f83c315b141ee0988d4ca0f315c42ca5077821e07ca83ac12908ba3dba80dc131203541ce07585a102c21b1c156507180720252837c22705f941b626c8590a0ab154482a506b848641a60ba82bca0cf12ac7be50658a3a0842831c2631e794186065826ea0bf03ec211505d81e6108a82dc4871eaf3d5c30250599f76092282bc377089d41560598248a0a7095c4ce50518ae23dca827c5a1055904ee09d8452a09b03ac2d08f34a097188c3138453209305bc37f5047859a3d14822c6250c4e40e2821c76b028d3f4e09385e51fa6051a820c03f01291a2e232868aa07f080c123503d82de114a81dc2d3206f073412282430c6a40da81cc1cd049240de0ba82baa06b13dc03083969fff0cb47ff503384023e260598f88a06313fc817c7470dd5409e81381eca0270d5c809405580760154015502d9eae121a815c16f017940a62f78452a04f02f40fb80a50a06075c26185ad1dbd409626b8f74a04700f4810c4db1e05407e39487329ed70b3c7b5501d8d1e1b8a7f0cfe106fd3f3e32e8fce9faf18bc7eb4f5f8cd23d7a80dc2011f213fde0938ff6825b04b4097802aa03304d40bf4ff7862a3fda7b2c19d1ec9405e0988f90a02b16ac32050138bea0bec808c5750c81403e0c9900d8cd20da20e1c0430385402e0218f02a01313fc803c7470d394016371873709153fee0988ffaa00708047eb816f1f213d8e18a8f62a003119432484889f7b197c7de4fff9f7a3ff610086230c4e0bf40b78fd69ff708047eb8ff98c5e0bf27fbc5e505dd3fd628c820c9fdb151c053855f1fda02f238bc47d0e2d3fce3338fce9fe319a42af4fef81ca038c0154fed83c63c427f5c1fb05dd3fa632e8fa08a97090c124854b04213f9e2688fe5806e3f8e1bc81bb1fc31a943794fdf82ea04627eeceff05753f6e3348fd49fb317ec2284fd583323f527b1c5e508ca19247b1466b81e20ae20d0c66b03423f52136c5f5026a09b417f4fd78402091a7eac2d91e893f4e303876b8d221daa7e8c19b09213f3e0ca84909f9b04cc229444b8bc6112a7b0c1871ec13f2e09e85fb08a51b8605382468d6b1ad43704f619ec23d467a881469f93029c7ca4fab9e8612227d0c19f0921112609485e307a211227cac547048d3e262a882469f0f179430346738ce61bba7bcc32d04e93db60ba81209ec7181c7abc74f0e650dae1aa836a9eab1cfc398405580a601540bf4f3983323d1279ac1610e8112963a584a49e5b151c1224f2b8daa1cea793c6cd05d93c96069857b04e93c6e007801b01cd3c4e0d68faa9dd700fc7934edf86b23d52393c59d0e4d3b761ac8f949db30d6c7c4406786da019a3bac64f1ed91dce0d88eea8ee311cc76c476f80623e1a2f6c5ed1e711db61ad8fa08ecb0d347b1476383463de23afc36d1ead1ade28986b68ebb05a4789475780663c6a3a9c4cf1e551d360d18f348e7300e4792472f89963cb20dac1a3036907fe0d381fe83fb069c0fe43a986e20ea2244c47109110e161b7838487170dbc1c541cb834a072a0e3c1a5038d07260d281c8874b0dc41d242af86a20aba155c35105550bae1a782ea8377068c0dd41b7834606da0dec1a30379099e0d482668e570d3476e4361869a0d821bec36d06f91b9e01a8ede86f30db41bc43d986e60f621c3c36f070d0e261b78388871b0dbc1c643d586e60f521ebc37307ad112e239844a8d2b1b9c34a46e58dce1b9236ac6e70da91b2637386c882c31ce40b0468f8e721a3a36cc7390e55003636c800c8d4b1b6435246818db21a02388c72f0e211ad63a686b48d831d5c360471b8eae1c6a3a7c7650ec51ca63b287288d9f1d94367473f8ede1cfa33bc76f0ced1c263b787088d9b1dbc36646c38ede1b0a3a5c74b0e9d1cb63a5872c8e4b1d2c39246d78e961b5a365c74b0d951c3e3a9870e8e071d4c38147218ebe1c82386c75f0e191a663ae86988cdb1d7433647158eba1c52310c7750c411d0e3b886208e831dcc310473f8eda1882252c74109491cf639f84a48d331cf425246978e8612920b0c69702c11a5634c81608d271a540b046778d260582006c677001919b6336800c8d17061c23884890e661d943458127028a1d8c2f286050e621dbc366828b05d90ba61a782e885db0d3c17642ef869e0bba224c4730891104e23a8412882b11d420a43b588ee0ed21d1c37107450e9e1b883a687430dc41d043db86e60f6a243c471090d120e2388482890b11c42424d83831a360a6e9c3571ba53e761aa8f9c86d706841b54f8388fa3e0a6a6c3571a993dd60d58f749ec3062c7b04f7f8a263dfa33dc57b0cf5) (ReplayFast.packedGroup 6 0x44040044b45968a002401b8b4a968b2d1400481b50996285c37e86a5036d285e16581b5001200bc5ab80370002437c6468c93142e32625a2c009005e00dc13d8b530596077c62c4a17875a0e220daca17168a06d250bc6750596285c0ef8c6b001209ec6264b45801219d401b8cb0836b2d1433a8009036a1a8c3788bc506fa32c25a2c6750596002410a82171775285e33a82cb21be332c00481b30c7a05ec1ad835516ca00bc5e28b4f19620efc6708cf5168a0eb450b8a9d0de61a9412681bc978b00240d9867521f12eee86c8c28968b0024017837c80132d1433a82cb21be2fa45ec8bbb09c62ed42648bbf178a0eb400485590cde1d1427e4b45968a304e5f48bb49423093c12c8a1096d3138c27e4b458cea0b2c86f8b4503be076c5d790f917b22eec1be86eb0e8e3e2c2da85b921ee2f725a2cbe916892d3612b825f14152d1633a82cb21be43e45dd8b45009a2da25a5d101059524162b78f9a8ceb0b2c0f1817702d2078408c82cb03c2078c0ee8b4b120a133c33a8b53169a440c14a90ce8ceb24140178b4b099e0b2c1ac835b09de075c0228675052a06ec351867f0de201a43af80b9193119d6482802f1696133c16581e118b2304c33a875e96d30df4379868100d202e45e24b4b96960b2c1ac835b09de075c00d800f03c207745da8c59196e44047798c3304f631641aa80e702a6024c638835f13492d2e165835903c2078c0ee9103120a13448768b4d16d23bcc5a5827b219d43b648284d106b20b2c1ad81dd03c6440c27781d7008a43b2482c35905960d6c0ee84ef03ae006c0078905176244160a980e6920b0b2c0f181dd168a437c5dd81e1175e18f40bd816906aa0d7c1df8bc5017a02e448283ad177d440e01b80311689440610a821721b2305a87fcc050371304e10a821721b2304a872c03121c943f626e8f74a1f723244c68253134931368788c4ca1b30d5c1ac835b041a436410546718cfe19c287cd0f9099613245da50f9996213445ec4a0d84be095c50650f7969e13648788bab06ae0d641ad85950b2612cc25c861303ae2ec400c8c5504262ea2879c03721e606ea86ad0d51471439e2eb8c838b72293262ac35705c628ca620c4b90b212d3e8788b4f176a30cc87b828104f632dc6388c590c2631525a7d0f121be2d3c5dd8bab18822ebc0ef8b45006201346418bdd17a61024872837e99072d3c8788bab18822ebc1ab835519062db41418bb1199f184c6394c83a1be2eec0ef8b45009a00c45ec84e302ee18e40888423179e2f4c1fe837f0dd219bc1c58411179631b62b78de898830d5c1aa827f04fa09e45ee8b6d1762184c0a98344969f0d5c1aa90f918820a04143827b18da13646678b4f18e708bc1a14c5585be164a5a7c03721be31cc62a8b7d0222321c0ef8b4f21ce0dfc1f685970ade320a667c03721be184c6398c5516fa32240888c8707fa0dfc87381df169d31b601b90df199e31b40ef8b69009a43b6872837c988343c486f8c5121da313487d8037188206e287dc35706aa08545f88c11043643446164c4189b21a8c34e86f10e8e0dfc7c585b50b2a15bc62083f1189143e601b90f121be0a2461b8c4d21f21a8c34e86f10e8e0dfc2c18f8aa1f306e4397821517e2304287bcbb521eb0a2461950f38d3a1d1c7c550f186ae0d641ad827104de12cc00d81d6a1df0d5c1ac8cb7174a30ca876c35706b230dc5d28ccea1d701f41094b57a1be0d641ad84df09c6075c02b8b56a1d31a8c378875ea1cf00bc2ef50e58de61a0403550e3805e0a243a643a58a260e92870c4c705164382798cf310371028623b80a102c12dc6060828716e143862b28586a1bf0d641ad90dd89ee01840eb50db80660a4c5b850d9896200640eb50d79fc206f21c2c4e30709434e20b8ff580b20e5a605c0770a260e9a604c56107b5161e2db84070b0d1ac61ab835901a615ec13b4005800600140ff86b104cd2fc61ab835b1fe92fb6520825314052e962b8827085970b2c5d28be989b608b47ba4043808613741168f0297cb08ac78142cba1a62f94165827b17d20b7c8698be505960a24605828117d90b2e1658bf097db2fb45a3c6130b250b2e1658c0903d62d1c01784d1219f30140dd4f1789aa1652604cc0909962fc401b874d180b1a8c378837c96e3037c78b874c85972fc4268803703761a8c34282cb16e2433c06f840b18093e2e2718f8a859700dc26881bb0d421b2c35186f103660b2c600c10f03d92ff620b8de885972fa4315863918020b2c60585d90b762932165cc0117d20b2c52685bf181213542ca856f17fa0fb41bf42cb97d218ac31c835b0b6a1774165850d21ab27fc12a8a4aa1a70d5c1ac827104de3cdc8308571017e2ff45b88c0b07f60a7c01984cf1eef3ddc0dd50d18c260d0a867c35706b202fc060826f17c9433618d8764a1970d3c2f2873ea193432451c830914654326187831b1509431e18480eb0b42098c16082ad0eca431636186daa187430c8628ad5078a246a862c3c70782244a861c91d15ae0f0c57c50c192a6293c18a8a32a17f00dc85ec67506f10f7e259839507bd42ee0d781ad04890f7e1ef8424a02315e480850b98b3e098c16182aaa16f35b4731829f1b7540fe0158fbb207d42d601981b49f43199c7d050b3833e199c78650b188ae178c324818720020c9c7ab50af8332))) (q (ReplayFast.packedGroup 6 0x138c5b98399170d25fe5908b2508b225fa655c47b08fe0eb45694ca588fa11fc27284e317ee0e6465f4b6d8946126c5b64c9f88fa11fc27284e319332fcc1cc8c90992711f423f8c030732331a646c47d08fe303c1cc8cd097b311f423d8bd898ef11f423f84e509c6301c1cc8cc898e7043c5af4c6b8a3214da62cc47915c106d622081b498ab15c4628c0cb04e900f601e8f02871301442738388989f0f8c7d1801b09663d6a626c71b0d25312611490fc986f01647ad4c2b88fa11fc5d54b9f88fa11ec6158d0706ee19ec5e283e31796313c5cf80bf1a460a2c68c840d196a13347034c2b9a3233942208c2b07e232d2615c47b15bd30a623c847b13022c8c22c8b26982b15c413a409f8032025204ec09d013e19b22e2c7550b89304623e847b177d2c5e23e847b08ae118458b4b3388fa11ec58d84551665301621987218e421baa5eec04b00cd2f6606683e897a7155429b4bc588fa11ec5e24bcb8ade3e8a5e2c0cd07c52efe1bb867a97770a7c0dd4bb184562ebe26d900a975701641c946098c9218220cac65d03292e8622b89789737066416e8f44972f06b40d581ee972b11c4230857f0eea2e467d785c2970319842ee4b7d85a60aea5bdd02f09f92dde170821096eb01440e44b658a322d925b6c3d900160e2a5b2c2f104212d4e2db8430968f17bc2264b4589c601341c44a1789c613fa500c2b104e527e62d990908d53031414082670d5206f24b0c03721311ac608d81eb0239071e1ab835521a10696045863f001206944b08c331702288401982870182305c4fc8a010466071a354c4930d35071e358869b0376126424a82650d52071a358c6bb09261ac2500c08b1402329431f8c3300120a9462c8a17196e174c5a34a17881a32aa500cb450c7e30cc1438a1693f318fc6198b81050e0d6c4fc8a01168b2884504cc17046600224fccb81080232aa4b0c1a5011618fc4b08b5312c228244fc8b65081610241f883fd17362e845c88b4517292d964b08a0913f22e5c1fc8405081e347468a8d011a1a2d1626a856f0b9e16524fcc9f9172e002427284d1006e10241f883fd17422e445ca856f168a2dec152827b03761a6c35d8233038d2d162e98f7293f3134401b8287018206ec351868513f204fc06d49f986ae0d544fc4a0994422dd42058c2492c328844b08b75144230441438a0906b60d5451d8a01049a26a2504ca2118220a1c2688037141128861118bf092c325840048a2116ee314414f8b4492c328845b284d1006e25825b2c289050e2e824b0cfe1042e06f20dac0c50ad20f6a0d2c08b0c7e25846388b7d006e1344616828703761a6c0da8c150d5e00240d2821704661adc63b4961811618fc4b0863f18660a04004835706b606d413c8c1685930a941644a09842a435a4b0c35712c22d945bb8281146a0b8c5044b6586ae0d5414c8a3514760c1418389a9012625524b0c96116a72ddc2058c48950f13642cb496192c228242058a86952f0c244d24a87836a3092517c5d30b2528260da8b7492c30a0462a46758dca1d6a045c63f175619d40458b6d17620a0c004835706b606d45d4827985c628ba045c63f176a09e433a8bb1175e2eac54b808b05c606d45d4408b976a04445e78b5317620d5c1ad835514122a1c18c831712c226fc045825311fd2d4e1fe8bd2952f0d5c33a8bb10c7e2eac0da8ba905c600241ad8a2f846627ea33ac63f17562ed413c8baf06ae0d5433a8b6d1457054c4fcc22f068119d633a89f894430d5c1aa8cce93f30d5c1aa89f9199e2f724fcc28b099a355a33ac67513f128160668ee08ceb0fe41f68b6d02222f3a13cc675175628145d8827900120a941ac835506be28aa502ca0513f32f2c5e9840b16da00fc4fc4a0587e22f4a4fcc1531e0119d65d5867516da27e400482a506ae0d641ad835504f22ec40a9834104462ea41198a0493f300241528359145d1ac60e3849d04c919d65d5827d00120a941ac835b036a2ea411989f88c7f19d45f486b106ae0d641ad835504de41841388021097215c41098ba916a631cc5e58bb516da0fe41ab863f06b60d5411783411df62f4c5df8441152e28840fd89e296a70d5c25c835b04262ea45ee8bcb176a2db41fc800917620a745a2c233142f0d6c50047638d76072233ac2610cea134426790ee8ceb285c3b186750d622d4c1fc840f168a34225a9cb53168a00dc7f081b9042a085c5f88c2a96a70a7c7f2467586ae0d6413886b117222d145d083f7097219d45ba8037042e42f25a7c6f107012d161ab835917491d8e50b8b810ec606d460b4763801200cc13086b1193e1d8c10a81b90d361abc0d282330d6e324a3b1cbf1182e085c3b190ee942f0d5c1ac90608ceb0d5c1ad90ea859700240e281ec836b0d5c1ad851921d5002616581b5042a43645a28bbb036a085c00441b5968a0b2c5a98009036a132c0d9867505962d9450b86fd0d4a2d3c0db4b65836a2d9400484cb03721a743a38b4a96cb2d1416590df16c92eee8788c1096cb43c461b4b53a1e230f25a5c4e316ad2d165a28009036a132c16590df16962d4c64684e303721a743a38c9916af156427e46718ce21a8a5a9cb4b168a00240da84cb180a00240da84cb036619d41658b4f03792d2e5a28b4b001206d4265837d0de61a941658b45001206d426581b30cea2d3c3a64b4b8596) (q (ReplayFast.packedGroup 6 0x30dc5fa84fb00ca012414684a11a11019661b8d151921011e61b8bf500ae001431d817d02f218dc1308047093e0ae40eb81db177a091c265827b00ca32341f780c1006606ec34d8bcb135a15a406fccbf06e209840d4807d01be088c24981a90d32099c2888b7687df2fd40ed8bbd099609840d4800509f634245e2807d135a15a406f8153044601cc83840df80fa32fc1b8863102e631d417d821d036e1a6c34c8511044e0842032c49f0c5218dc27d857d21cd011e61b8bee805b132c5ab90070375001627d84df09ca138c002867f186e0194684802d16b2011c086849e805b137c27284e3000a19fc61b8be90d7200b460f849f07de0a346468c750ae21cba032c4e509c6001433f802d17ea01240ed86b880930a4c0ef849e808f00b413d8c5c800b011c213806502f205ac0908047084e01940bc816b000a035c08d400589f60012023c4e309ca13ec64980df18ee138c2728049191a327c018802d1686138424a849d08de103c145837f0dd21bcc38a86870d022d6460889ad0186011a5acc47d08fe2d62024c4e309ca324c06f811116e6327c0188b4309c2125424e846f179626b41fc80c306fe1ba437987150d0e1a04023c3d907b60374094806d00d6060c0248047189a105206fc4e309ca00b40bc847d0c6e11fc27d849f07de323406f8be91a121ae413d8c3907320aec62acef317cd037e03280de987300b427184fb17d2342435c827b051a30e4250cd5718e90fbe016829518b900b664f84e309ca0fbc016840f07f23154646402d87de00d465286b909c6139401684df09412d0e23e847f16860e645a04ca5892a3f8a1f7c4e309ca0fbc649802d09f631de0888d0898bb2fa435c4c55979626b2250c1d909422fd260fcc2b17df077c5fa468398ea0e645f743ef948e138c27283ef191a2f2c62a89ac87df138c27284fb07de101c5f189ac805b138c272802d19261a0c4d68c1f18ab0fac63b4c1f97d21ae424a8fe5193d1a0e27d868317c72f146844b5998720e645f3468382f205ac01680d7023900b601680df0d0526b623e847f17fe0e6466246838d0613ec0da468389ca138c24f86290c6e13ec8738c8c81bf035c7d4402d805a30442718c2b198a043c5b989ad16b2030c24a80df0d061bbc60f4b5996b200cc35c4b5989ca138c61589ab83b62fd2016c4e509c626ac5b98c5517ea2f8c019802d0d72076c5ac4c5589be12825f1c9ab17c5307e1bf8c9e97c72dcc31b84e309ca18a427d8fa918562fd461c81db0d722dc475785d7179633144d6c3f9193d26ae27d8be90d2f043c0fb467f88fa11fc5ac83991691128623e847f0721127e23e847f18ba0e645f541ff800a307c0da8be9173e18ec0be847d08fe323426381ff0a32089c03e820f093e0e64124449f977a330c648803706fa40bc5ab41ff973e32346848be903fe2e7c5f48c8d098e2e9c5fb8bf517ce2f8c0d183710aca144c34b86a521c630ac5a441ff898e11f423f8399177a32fc61c8c1b03460dc42b285130d2e1a94871810d16b1001660f81b51a122fa45cf84df0942127c27284e30d723234652800517ea2f9c7ad8045003201645a4802f21c61a6c351867f00d202dc0ff8be300ee19b40628753978a2ffa0ffc03f0c6205cc28c822704223c3c0a982fa800b00fc5cf863102fa11f40b5817308fe0e640028519044e01f410882fb02a63c3c0ef80bc800b138c61c8289194a127424d8c1b00ee26ac63a82e3043607fc00286af0d361d4a4d5c47908f608bc0a98c77042e26ac4d684591279307e62a8d0905624184065863102e6307c69182fc983f34241138c1f20fd31566848be9021a07c2621c6bb0cf1307e03e803f019606c41588599097e073c01546b988fa11fc65a41b59a122fa45cf863102e62f1435c8bcd17862ee45eb84c907e20de43748715036a2eb462a85711de6307c6218cab045e41ba655c63102d605cc83f82fd0c26054c7b98f47069531a603e820e98873bcc158863b02fa092260fcd091de615c462a863b0c6205cc31b872f05fa1464113807d2072083a397c4d90c26165a35ccd09173e1ae43978c1f18d209ec1468c4b1aae322a60fccaf006e2f146818c770996044468783ed06fe1bac3a38b5719e51cbe35c8b9f099634243978cab192e00dc1f8837f0dd61d1c6528b5719a91cbe5cf84cb178a18a431b8ca3006e0df437986a51c0e1cbc08685dd18c609ec1468c4320a23212397cbc5173e332c397821d19091cbe5e28ccb042a00fc0be816b02a61cbc60f80bd1e1d381e5e2811118c609ec1468c43190a355e0658d2382a63b82655c441195534660bc86371de6043415d4cab88f211ec23f8adf15e22b4c1f88461193a2bdc1e0852b15e530d6583846116251ae668c8cab1a122e7c2658bc502f218dc64f8ca317e6348c15d8c5b1de630d42b480c5054a099435c86bd1e0a1a840e580010375348e0868b55005e012c8564cab9a122f1468c8ca308fe11f41cc8d19192e32446578c9d088232aa68ccb9f1a2b132c686c037219d34265f48b9f16e62dbc2658b85006e0df43758747171e2d5e2658b569a0f00dc1be4d01875a2b5a67ac27305fd1a4634886209657160c5954ce58a560d2a670d009037133461d68388999f139402581c89997132c0dc4cc78a32084265ac4e509c632c65d3839917792dce23e847f09ca) (ReplayFast.packedGroup 6 0x19142c3475789a242fa393c18721391a2e216872689d30c3c345449f89d2127a1fdc18707f50e7e268839e836b11640da4141806605023a9cb17166502861a980a08ea302bc84f474b86663fea224c45d08911cf623887748e5f134468341d38cd23d1207cc0f903a51cae0178cca8dfb03c45be46b9862a429235bc33520351a8e0c3900086db0db43b741a7834e1ada0d1c1a30ead1a6632b872a8d0f089c83f468588f63bea341c6830d0a213418387c88d0b0c2419087a88d0720f442f83150f5919fe10e82171c3519ee1a5813105fd19de264875e8cdb031c07345e78b66417a2dec4e909d61902164c27b0591161e2178b948acf167c15644e180fa01e412344a395e224641e18ad2894312d4256850e87bf006c07b83de893f145426984c2893b13c41ca41d383a60aea249c25d04be270a242c4851c9a0a7c6b2448585120a1c6c7446d88fe02a40bf443581d61684160826308263f1482743fb88b2121a024c42d00910fbe238847516690fa613182a087b7157c0f8854303ad0f662a484c287a7412c248816302ce114c1dac62f0dfd0ec604d83c50a760ed21cfc03721ad0e7603e821083ff19945cd41b582520272070c4290ee2407c242409d830e051a024c64f211d003614f828b1759002e27d81b50092003406b800b02f205ac0ef811c809f1d542e1404981ae0fbc006c4fb001a06d2023c5710b2100360278be9177200cc5e58ca3018601242658047000a325c64e800d16aa07fc016400d993a2f2c0068ca2809f011c5e5804f013a012401a80e082830a4c0dd40e189920dfc3758747169633b204ec4c909f62fa46848bc5179a00dc70381bb21d231ca027c4fb036a2fa401a8047099201241bf86eb0e8e1bbc39686f30d4a1a1c37487150016001427f84fd0b6a155426c80e10282013c2b885910bfa027414982990bbe315c0ef8b50813b2f0c5eb809d088211b20a0c4d91ee6184c11784b90a6d038606180e103762f0c5eb809d088230247b940dd8c9e3d4204ecbd702822eca027c04f175a0a64618404f850e0a0c5d9400b89f6013c6848bc517fe002c0da8c0f07ee2fca005c00b180613ec0278d0917d22e9c04e84cb17e60fec7f1409d813a303c14a811117d502760bc863702222fac15d827b18a9013e6038049008e2fcc1fd84c906fe1ba438a86f5009e2ffc1ce8bf708820f6c25183a1075a2fea006c04d06de001423e847b08fe0eb443d8b05160e2d141e986fd0dee00341cf873c809f01240058c0317e613241fd8bf308fa11ec1bb867b17ce11e421e8bcb1f4616d4607856105161d42005cbf3008e001427d84c907f6002c5f48d09174e068c3a9836f08220fb41bf86e90cde1c545b6838b0d3201342b185691692303c68c8be680170fec264804716820dbc002847908fa11bc23f804906fe1ba437986ef0cde1c54343874b0e4a002c1ce83e917fe10441ec83d710ce2b44575838b0ace179c04e804f01ba10d42de8129030e058433b87410e620ec424443e988fa11ec1bb867b17960fa21cec47d08f6030c0608bff177e2f9a005c3fb008e1324024837f0de61a1c374866f000a11e423e847b073a2ba4575838b08b2002c06e439d87f6011c264804906fe1bbc3a58411073a2ffa1fdc03717d22e9a1cec47d08f613ec1bb867b178a2f2c5f3839d1a110fa65f3839da1c2303a0ffc29317e6077c62d41d584024282024c04903aa00cc023800508fa11ec1ce8bf319760a7c1fd8ca307c63e8c05f8561192e07fc5aa81df197618a431b84fb0bae320c62d439d83aa132c06b804708f211f423d840f080a3eb468983770cf6314c14390f30b6a10f20ffc4cb03460dbc02681bb0d3619bc3368699073a2d120eac04903aa2ee42078be083ab07540ff840f03b2303a0ffc1d917e5075606b81ff03aa2fca0ffc0d7081e303c0eac1db1f5101260248bcb19462f2c2058d0280930fe41fa8cae808f011c5f4804881bf11f423d8c4e809311f423f8cb0808f011c33f84fb0366132c1f489ad0092323406f81ff03ed037e01780df053e0fec7bb404989f606d41f489ad00920fe40ea4049808e19fc017804916e22d62024c0470cfe037c86d849f0926174c01784cb1eee0a6482880488927011c06b83ef82f205ac08d43e987d22f2c64643e988fa11ec1bb867b16b20fa41f7840f03a90fbe023867f005e2dc21f4c4fb17c50dce19b861483ab11f423f8c98837b032c07340df818603041b989ad0af62d62024c47d08fe1a0a023cc2b198630ac2ac862909f618ec2af8bf501be011c23d81db177a01246848bc5135a332465f844114c607540ef8ef3093e09ec5ac404998562fd40ed8bbd00660124002802c81b706f4351868501b50dce23e847b017e030c1f489ac86e3054c82040df808e12d464683711856037a1b8c47d08f6158c2b289ad0cf62d6206fc9ab177a068c5fa8057191a131c02384b7096a12cc00284fb07de124c684803b17b20dc44d68cbf06e61a642898c1b00fa00ac05f80cb01be2d62249c9ab177a3234314863709f60a7c24990e7093d124e4d58bbd191a0a7c01984c703761a843a58587022e324a1f7c4c70d360fbc0198bba87df1a6c5fa84c7008e12cc27d8d0906e206ec01b8c9086e30a2414a8b59093e0ac42cc4047986e2fd402381db1779019614b8c82808f011c5ac8c1f093e)))) (q (q (ReplayFast.packedGroup 6 0x9ae0d781ad036241aa027c2410c6a2e6c027826b0a1a2e040ff82df054219ac4cc42a1809e09ac28686350c4e0b7c2ee84270bae07fc5cd82410a8215c42c5866b1c0a1dac46890fb1386310c16082a08a8309ac2a1854104821f843ef84c28f4303c41698119201607da360c07301e20b4c7cb404f8d82013c7d0826a8d832e6c36086fc8ee7061418c83608dfb31dc4e146c19fb609aa335c073197d09ae5ac89d8809f276c4e8894b009d055e0d681ab03d9013e4eb88d5133627442a18541173609040278157134a43ec3e787d10fca063413589a10b3e14ac1628587136109ae039818f0c7a18ec31a80f105a60ae47cf80f904d603943b98c9882af23544cd89d10a86150412086350d820afc1638b7d193e19ac3ee8261098609a429589bb0b0627344e084610bca3e3c0ab905a8d8323544cd89d11386310c29589dc8543263c12988ca809f23544cd89d10a8615045cd82410c6a013c4d290fb0fca065c03982a1057e0b144d080f10cd604641358ee0854324f460f852b1361013e2a185410c5e18d402782bf058e2df43358c9f01f21f744a086fd0986332c7768bf3024e26ea027c9c90542013c295894c809f160c3278463009e3dc2150c9c90b06150c2a0862f0c6a03c416986fd0572327c07c826113660a843d08941098624fc2b88eed06823952150c5830c9e118c06c8f7118061cd43ee86c10986332c15049b38696164c4e6894d06323952027cc030e6a013c4d949c9988631cc4a0499b9fb623524a5c42f13ad23565ac8b9b0c4e27d44f889e71faa266c46a89c9011a252a621c461189927263138fd5139210bc23189af18070b1c6014765830a0c843b28675192d154e25984b90aa523464e2899704a623423b5cc4311b105160a2876b1f1d26b624e8424927f26b449f893d060e268a4d6c3010a86150431789ad0fca32ac18c87a0995718f4317863b0c6a3ecc78981af036232aa49fc319060624fa665c301061a26ec4d6c26905f226b417d4cc582ea02f2655ccab057926764ce89ca9987058c1b44c5788ce315a639c64518e532fe7ba81f696b32e6c5dc8b58996b09046524c73830e31ca658c127061a3dba655c16d05fd329628a8536993f06b40d882b698e70c9c232858118e6121a224c4750892178c3948742993342ac0bf43d98a9a0f6264bc6450afe170a5cdcb9b0a8e2762649c9d313b610ac4e84ba79dfa3d4a3f2c7d10f9e130a031c1cf00c51f561bb83750fca27e43ea4b9b97722e9c0538b9b1f8132461bb837508391d761669047039a1d72646c9d70782273a3f9c7f10fe6130a3f5c7e90fd6130a35fc1af035a1afa641ca0b049a31d2505ca0b049e240a4cec8d704a6267263bc99504a6233a4ccc99911a52e0621d82df170102d605a817e98eb282c12c88de82af1d840ab8f2698e71cd439987550e9e170c30c8f8e98bb01fc1074c5b96062b9c2c18a4e809f167c0274c578c0a1dac0a24c558b0a2932627d02d1f0d0f6e05e80a507b5313618d8b729887267c12989cc9333271c12989989873193c24540fb81f60af2120c52917720902209c0eb082530de5bd854a9863094412e88da919b07340f742d185a2175a242c485119a30c46f846098e9e1822618c28b053e36d2473c25104ba239a60dcc1b04ba095c4cc4c1b91c6094446946ad8d5a2dd2120c241183601cc5084c1b9836276260fc46506422dca60dcc1f1836284260fcba7183701cc1204c0f82da0af209bc453089a04dc7cd44938cae3eac34c4241892609045084c098ca6122a466c4851a9d16266ac82171aa11296252858889272764120849304be233a249c24109262332120cc0909b6134c0f882411f81302660488c791ba231c46a899b93362722604c4a70952154c0548fc098070c645b9438d89ce0e325ffc0fb05751d8e3b1869a97f700dc87f4b7589ce2dd25fbc18517eb0c843b2469188e21a443934bf381b23ed25f7c7610c0513a632484e897d70e54057824297cf096c12e890e91cb289c127893691bb239412d825d04a223725f1ca29049e24e2508ca1104b60974481414d80f605325ecc12f02720d225decbbd04b609445054bbd943a09345534bbb827a0bfa5bdc0ab16f52ee63138fd4972316045c8848a965716045954b9582de2e541214a0391ea093c5014bb384b223d2508c91d04b22a9a346c6c10d19243632b8f5091cb2844486824d11c926e632285810b85027e007809e8df72df44dc82c1139505360a680948d5b1ab437d8f32975b045c081842296e306345b84ba78926233a5cdc49300e6233a1c5c66f07152e5617980810a952df616182c713652dee03e824296ef029c7e04b739b063d0c34c4b718cae401434c4b6d9f3201a25acc9c304aa26525aac04d00cd2d4612f88d6969f17a47aa4b4980420252463c8c704ae095446648c79326097c4634b45839a1bf22e2c59f0b892d0e02c8f9296833ebc24546bf814e090a133c2e104ce2d3c35f499b84a6266a59ac581058e39524e0cb3506360c0c4e04b3593760c3c4e64b33846600c40258ccf188601a258bc0b90cee01b601886f30d0201b2568c0590729001e27284fd0e8a1d2435d86f1000e0df2531cb7b06f926b6040820e9357132481846a98ad21aa243dd0bb207d219e23a9072909b10b484a47758c5e3be23b7c4bf1dbd038622a80e08b0f) (q (ReplayFast.packedGroup 6 0x348603c86fe8e2701a43408712870b11dc23a838499cf0df4602c6eb0dcf1c34606440588ea11c42028c050dcd32e633983d788e611d406183d68ad315a465c4c0d8ab20f225fdc0cd00552f7e333848c96d701341c3469f88ee11c439786ed079515a62b48bdf09a211dc238872f0cfa1bac38683cb04ba2fea1e7c3cf0e1e1a7a33ec47708e23bd22b4c47708e611c42b48d21099215641e4870b0e1a1bd4375837d00060e8c673456983d22dac01880b90ad201a40258c0d08ee11c41e5870d0dd619dc0ee8d208ad311dc238867d0e1e0f2a132c56904c93bee32f83649df313440dc4ef780964392211c4390845124e0c684929dcb151c6624d4580c23512280c5070a02130a6afcee503ad2b96572829f0512357a6a2c4f70729316e4ee89a70b02276a17ac2f520c92b966a2828b1b61230e8088270913b316c62a8a470b022b9244dc89b113a230c2c188229137315444d8581102d31562bf8c548ae715dc2b986409deb1cbc37683c892833e4c276894100c23c42771c6450bca3fdc77b86048ddb1c3c3764edf8ada15ac3204ecd8be20bfa633c5e308b61802175d08105d5319632484610b0a17947ab84828b4b319c632817e8b47134c28745338b4a168c26145258a4a14ca730c6610a4e168c2c585d69cbf0b5c76e4e4d85be07ba703c5a916892836329818b078e122a211c5a70845238650688e09b1f16f42874933a192363a46dc93311b513c681a82490aa213c2097c0e501c60d6c7dd817f025e3fba250c4a103ed37e685d802b1f76015c124424b835a092a031c06f00c536d61698ef09b1f2aac1818a949b0b116c6bdc3d11dad359607881189ab312cc2ca4d5789aa143c2598f169883136462085369aa712ec25685369a9f15bc1f04d2383da13bc2874bb38966143a565c1a1012602347f98d18926f24dc12c89f4946b2b2c51a89a9060626fa51ac317060a28d2565c9c51dea28ea4e5c9cb17ce2b2a520c9af134e270c18d89dc935f26bc51c831f149d26be18b83251555232646488eb935e290412e88ea935f096c5d948c9934a232412f89ae9a33346450889c29a33346450888ce9a33097c50889d88fbf1f7c3f0802a9a2b12cc4a04d13922a2b8c687c25f153d343625384b10a6d342622d857f1c112a5e1cb805d0dfd268e4e089a3152e26c2156c5170a6d057636f86db0d8a1b340ae82ac9a0f0cec7de45eb8a0614242f5400b80162e7a667c19b0876332e3318f0c998b143465fc6610abd32ae16e85948d1711543454ab78c9e2ada1efc5ab07bd3266017874c981317bc7e64bff8b662ffa577c33720f52b7656e8c0915f610a45774c0995ba10bc6044add95c22b942168adc991b016424e4c77956a259422c8ab298eb13446864c4f991a27621d2c077074931366d58d9b07ee368a621c4cd1be130262158aea88db05943f280bd08da25025f6c43d01e610925cdcefd024101b6036875e86232e6c4b189c306222a125eecaff058a29e25cdcb9b063a0c1c4de4b9b92860c144af4b919b0a0fdc6bd4b41954a2d045534b4d89a22f72155c59f05552d061e08a9c82871a3c0a142fd840204c419982fc944f1a8c7958ff68dab06fc03881f6808f136402346c98c9e2e42310c64f085a2d040244567869e167c16182630c421b2436a82ed8ace05760ae82ec9427289c12f8a12959b15fc217846120b52b1e1e18a9c937319d44dc46cf8d9e1ae20e5c05103952ade3288b9a828b0c9c0a24a29886e0472511c2991b0128365068a23156d289e50982531451288e1298a2291c323844834a259cc216dc73149279cbe3b3c2dc8ecc91c3249c12a88e092230634245490b92162442299c533098528760fb81ef00de075a4e6c63d0c7627347e181d6942b42a42c94a13959a095c50a4a0f89a22fea1c6c051071927f62c08583125524e63fe825310a523d63cb82550f05236e47a88da92672fb412f825713f923d647a825511d5242e47482551271238e4718a0f04be242a471c8e31265237e46f8b4d1439283e56382531449237e48e890304aa237a487c90f141e2b2c1298a26941f3b8c509490f921e24da035cf3100d5242e12b8a0e91c7238c12a890a921f3b8c4874bf3861e257a50eca1d04a62a9a5d6d007036d2e6e3228ac897030c345424b7d88ca313a32ac65506c12d6601b80331af12d3e3288360966b15c41394a7b81520eea4e6c05f1195272675882891c79146e28d821289e313c41c8476f81f21dba0b2c165198926ee1638a7a9367194432a8afe933708cc6a949999bf208cc706498f86362cd24a6c18506321dcc80e8142919718f4317863b0c4e232a4a5c8530f620c6440a407b80f601e40bf494180ba0e5249fc263209d24f65688bac8f4302040bf42418482013c3138fd50f422842465c4f503ad1e860398b770c4e3f541208bbd009d0f6e29583428483232c120863d0c5e18ec31a819700e60f6c78e87a087b7189c1208547032e01cc31e862f0c7618d47ba8f1d07b523560eb800f1e05232e3138fd5009e232c2a38c749197189c7ea804f049e093448147e582c640aa3eec029004e09b47d9467f8cfe371c10c8da08ed70c8c1948a428d1b426c174466b88e22d3c1fd41458bc6117c09481448a970ddc7ec88b08a830064057854a87d3049c2c180d907d21a340a142a1830e049c6048f2b05d1) (ReplayFast.packedGroup 6 0x18ec0be847d08fe1a1c12483991992013403380b919e5001623f8005199211f45d54005805a0e1c0058b9f000a32bc268872f0dd21bac35d874716ea094427e438799e632bc66f83ad0e5e1ba4337838903c6301a016c02d04cf085c613402d80fa0ed410a8caf005a2d94625402d805a347c1c38391042a0a7c1338cc6805b0ed468f82150c7605f40b58b99005a2e7c03e81530d0e410412481e3017900b610a807d000a331c1788caf19e6312c01b828900590ed610e8c8a870f030c0608386872315942b183879896304468141b98ec606e2176c2c304c61794322858117de1b0c36682ec86f311940c3905a8347116c3b840458e521c62001c0450006333c50a415f89da0e42022c47108ee011456a413ba0861812022c045209604ea0adc19d06c504ee239847115e2000c26c80450cba056c2da813b0b1e000a0adc4730346333c57a413b808a04ec32e8663076d04ee238813b000615bc02286270c460de209dc47315e1011609d804508e22b8209dc04508e60f4c56f40459fa2011209bc2c50ec9011609d85b50006164c022800308e611c423a8b2f0bde04dc2b7838682770114001857d0c3a11cc0af815b0c2e11d4238813b165e0fbc1da898314be03641e7830118ae2cdc2f7858b026d0f3e09d8475008a11c41da898314be03641f78473165e000c1e78b7f18da0f8c239847108ea2cbc5418ef3185e098c54d813d0bf60bea1f1ce050ae23f6462842dd85ba0d921e7c32706322cdc55f858b0b1a32ac1b243b5808a04ec2388475000611cc597818f079e0ed42cb856d08e211d409d804508e63f3459743dd8ade2a1a1e7c1330d0a31b4309815482770f4c09d42ad89da3fd209dc04508e611d409d4045855a11cc2388af1008a059c21b8f0c871f19d42e042ad808a05ec2378003055a3b7c0b7847107a640a41dc8375071e0edc2d386410bee136443784c2876f164c00142ad808a0edc1d14045808a0ab41dd8417070d0ab61568045808a11cc238848d15e1011602286fe80eb3b7c2b7856b02ee1082022c3b5000601d42b78635192215242a6804509850ed626c800280eb18d41da8420808b11c41e9886e8007000c022848d000601d40228623091e058c229404588ee11c456a8075008a15a42378471079e0ddc1f183dd10de2b841ec843108360e3c1cf84c3077a1bfc50d817b0152190448d845104ae2be2228c46f08e217b43308afd0afe2bea218c3d907710f8e23a847115d50f3e1c38074876b05b40ba83b508a10de637f816f08a104ee6678b3080eb068c001856908e61234331865d00e9000e239847100060de423a8b2f027615a4530858308722cea1e4c3b9077618d40ba842486f30de41d18003079211d4238841715d50f2e0cb846c87930e1c1bc43a387720eec317903c870f1134227862f20910de6001813b0ad211c423b8475161a10e41c38b148277000c2398471163a000c23b847116120114001813b08e20de41dc8375112a0e8a1bcc62f008a000c09d8471112a225c1ec83dd089904ee23a847115d6000e66784370ce60f4c21b8003008a15a423b8475160a11dc23a8b0f08de04ec2bf837916210e8e1dc86ff082e0e3c0b78451073f17cc2fb84c2870f160c5294379a14e19742f781690a56363a156c437034711cc2388af08277345c2048cb280eb2b7c57b857f15e9010627585ab0985000e0d18003195a32542b4847708e6010403a851109720e8433e849b0e0101d60d180030ad232b402083f3194210345c180cd192a0ab4022847708e20f3c60c83a90e021bdc386838507960f2464780b70aaa19f420b85370aee0f8c604813b208101060d18003192a0ab4022804100e90ab61168431176d01d66568c9508ee11cc23883cf18320ea438287010e5a1c3423483c90bfa2f4a020cc9508ee11cc2388511073e0e82001c4270ad2131c022847708e611c41d183791dea1ba437986ef0dd602dc33787150d4a1cb438683851e020f242aa800319ba01d465e8cd708d611a420b813f0bfa14dc68682ad0e16434c3398b5b02760e1c04a80411781000e0018568874710240018cdc834715a426384c5034632b41ff83a2898b329c0018cda879f11dc239839d18d23f2c1de8ad2874711dc23885b70989000e263847708e2339c23b847308e2000c1d1839f8dce1c0203ac215098e08b41178bc118f200dc14d8559079e01d41cf840f16b61a7c66d470b8972335c65e8cdb17fa2e221d4c47708e601dc28983a88d3f043c5c443cf88ee11c405c83cf0e55131623a847116a5011602284c509a632ca262c045098919f61f9840d19422ff45c145b78e461c3c60644c589b62edc2188c9489371bdc1c28c8e886311dc23984710ab20f2438587110dea1d241d0849b16ad01162b48431008901d623a8471080616dc03a837e8863136c262847708e23014218467388e611d457444318e5e0de42048bd4870f0a7c64c41a388ea11c420185b706f201d63908430808b15a402284d3098a2d9c68b840901723bd2022c56917b61a7c33e84d317b61cbc374866f0de61a9423b847503462e7403a804500b20e1c6664075898a00dc3398d05019a00ec39786e90dea12bc256847708e600ac03a83a319c5068e12e81a28ce70fdc3394bdb89a6136c5ed467386fe19cc780c47308ea158c1ea4ef588ee11c41e586ed06f1))) (q (ReplayFast.packedGroup 6 0x1e1a1d3cddf0a2601dc1bb8de70e0e0e9c3b2c4411bd51bc6378872e84cf0ddc1338ea71d2e1d94395886d08823ab23b2c8150eca21dc13384bf095a21e42c885811d611d961bb82671d4e12fc014876510d220544868e5905aa09cc4158e3d04c61ae41e88864921b099c0148017057e272c7359105057e047a420c02f09ce06e2133c267013a1ff44298029003e009400b88410fbe093c128878710ea14ac84b819d216621e443b81d310e20afc40a8c73011a1ec2420c267013a1ff4429808f0f0e095c7ed887484cf2fa41ae884104ce1f845078dc90d6e210413387e1011e1e1a133c37504b2096c3c388750ad22184133808d063a1ec2420c94b0d720c0448687e1011e21043c3490d84b2096c3c38875011a42cc3d8890d10e1252e014801f004a005c4a587b1012602343ef82590f0d252e09f82e110821e1c047835d0052007c01280170fbe0d1c12d852b10e9210612c825f0fc214bc43a46b7902a214c49c894b06360c0c43c86b7108128162568017011e3c0a4fdc4ad002e2f924e5c30106be214c332836493231abc7bf466393222192246c6630919264e16082c71056114443b41cb89ce072a4c8c3771aaa3ac46c583f91da924de16282c1149922f641d89f9115122de1e188610e4f0dd439044a181e61c9a04ec09d0942214a3d5c7ab0f9609943d344a189423f54195862704461b82250c19d095a005c78182db1fb60b6403984a0828f24dc0a387ca90df0c8c7b7470b84821b82237c32f0e1511ae237846a8f8f09d434f477f83260b6a34fc199059e03c434f82b88e4f0dd41bb8437083d1ae61bb88411fb221b2351c65f1e711a2641989f911410cc61988fbc836b1dfc4fc878e813b1e1c42981b50139122624488b70ca622f2244c64d0c9e22d219cc193067a3e720dac1b51ece12b425d8fdb0a6d06d619c832a813b02744294147939622e204ec025002e02543e381a11ffe1ca44fd8147013a06d4683884e836b1a8c3998f4f09121c9c0da8992813b1ca44fd875d024e264404e830d0d7211640da8f610d121b34831852f106d1ae61bb8d0711623f54311844c813b027422c88230e56206204ec09d09130c04195409d824e060c04e8f4f0e6612243218fd4828f1d740c18fff109220cc68388b910de051c34486cd0d72098c40d49fb8a5e27ec45a83c5110927ee1e183c711111f1e0128017012a3ffc3ae87a70f5627ec0ff87c693f7341c3e582650f49272e22c88b09327211c092905693233d8c351498d8cbe3f524c1c65f0662330c6a6486f9ffe21ba49bc93708be119445649378f82115c3de486f8eba21bc3e087a50f561e9c22b82650f7a1f1c82b816305b521be22f8465115a2124419881b20ae09940b182db116d215642a846708ca225a42ac7b708c21f023d0c0f3083d1d962d38c908b0b03642c28c568ec7191c2338fd28e570ddc5a347298aa20dd4843472386ee3b4c75683f71db51c862a283b88e3304cc82b470d8e322154386809304b21f8a38cd00f011a1e34049889904ba1f8a388cff30e1f024c6a9470d811a1e32385ceef1f7d1c0641789f9111d1bde0c7908c8ddb0c2456642eb8bca0baa141c283053611aa141c2831aa20a1469f428385060a746db46eb844a0d2a373c6ed07991b5e1678fb08d8710dc091443b8876198c0f285dc87232b941c8419f833e332a304c46517ea0c8430486dc8a2b145428b8640816b01ec05a45c18b820da22dbc5470b6d1aa66c58d4b0512358a352c23b2032331a34fc6251e891a162a784c30a32091a33ec6590bb90f4e1e98d4a8ceb145428c86e08ce718d431385dc8c7f162c2c684c28c3b0ce47c6461789c241c22fbc3c709d117ce4e5893717ce2d422f7c62f048915de28c857689fb12e427e45c182ce0922003c4c9000d16de32d855e8b67189431a855e8aef331c106807f049115ae05382488ad302a42a286fe8acb03cc2d384390841158e28c8227073915260c58c3881f716cc07d43918722376a288c1991ac913f61028ed8898b0c3c13190632136413a24dc5070a65123e25984ab0a1d11be144829b053e3572235c46b050e0a6471c446b9ae60a046b344518b52397a195c2d9215d051e0938315028d0b7633282dc84f300b45f482790862069213cc32b179e18fc6228c8704f2136401b84d106b61a1c61082e304361aa467e856f0b2d0cae5e7863f188a321c140803709a20d6c2fe81a50d0e06ec61086a105c6086c36b86a9065633f409f8a0484f334445e7863f188a0a24004835706b606943438c21086209e4643443186ae0d54515441b86760da2203c47d20290fbe2748a4c85d3049c17443e389b607da01dc03b17f50f4e1e9840d080237b21e9cdef080e37aa1e7c66906c90ede19d8efa876b2dbc0068be084cb0c3c176420b841601fc3d040c5818a09921ccc5050a16130a1c8c1b315ca38fc1438d7c8713132462143879d3e3b3c1fb8ec884cf39cc73e83ad1ced092e25884a90a1d071e0d7824a805b0d5c1ad8355005a071c5f88c17141208644c98991060626320e3c22d038e089c50441c7805a071c1138c16838f2ed41ab835b0c7e30cc171828113f500b6638822f18e2288460b802d042e304a016cc71144228240e38cb717d22ed40d2835706b20d6c4c6906121e900160028be917ad00166578a0f04ce00145b18caf09a2) (q (ReplayFast.packedGroup 6 0x1c9c38742a381261c443ce8d53116e22e213bc1a3097e12b42c7887706ea0ddc13b82a305c215fc3e5854b08ba3aa474883d1075a22a41e4888a85c30ddc7598eab08821ef4233854a854712fc256858f013221dc42788470afe116c7594277897e12b42c7809910ee0dd41bb8fd90746213c421857f1d25068e25f84ad0b1e068c44d8e9a834721dc0d182758afe21e20d1c4bf095a163c1bb8ec307e2068a109c86907a21ae20d1c3771d323b041fb8ec682b3193c241412b8b3e0b142e140dd897e00a41398aee8133026456580dc81330ce443b82ed0f6e15fc25f84ad0132163c1708029002e0ddc07382750f4a0c3c3d58e850d3e0d1206ec33905da02641708877097e00a406e87c10f6e056442982750f4a1a7c3d540dd86721c6406e8897115a116c09540dd8e320ce443b81a31126115c06e882f04ca205a0d1c71910ee0ce425f84ad0132163c1708029004a12ec1bb857f08c2056470480dd013a09dc1098e4b1c4e0b8c0a98e8a82b317940c686ec82570ce443b80dd1066099440d40dd90ee0ce432285e5069e099c1ba837713f21f8c0d180dd112e224c447812b054621f40ac86d30dc61d0429f8801013a0c2434c82ef057e07e481b41598e6e1c7436c84870906112c0ac83ad08290a8e13387290faa1c9c400878d1132283429e8f5483470dd41bb89f90fc621dc19c86450bca12fc25680990b1e0d3c2bf82a311421a2445681a307a21b647618eb90e820ecc38388850e4e22d2151c33910ee15fc1ba837713f20a8c32285e506f2227c095841b06262b34302818d0ec202743668feb0851106e133843d00ed0de63f1833910ee1a2c1bc830f10310de6345859d0afe19142f28acd0c0a062c0c687610f22027486587d5100a14fc4404339813221e2176c09910f20bb4233886485db0c5443b86450bca02641708267097e00a419c80dd113609d440b860505da1d9c41787550b860b1c34f8852867312fc25680990b1e179443b83150afe3b8c1338379027e0b8400f84b506ee0ce4742834506920d7404e82d90fee0dac0eb899b100d0ce609f882c81331cac408809881bb21dc1ba83770d650266295887706ea0ddc2448099113222d4457868b08aa22944fc8837085614e4289809d10a6202432f853f11121f541df879902ce0b6420d83390fde207c06e87c28a27099c1628b73060a14d43f7442b86ea0ddc34588a513f220dc2cf85e908e211541a782670cd61cfc3e187310e7a062c04687988133122404c8893115a099c21587bd030e118c7b887331e9e32c440c442b8856096c2894099813221c2070c3d108250266244887704ce02643c387d501c214ec29e887d0ffe1a2c22a809d0fa20b146c187350aae1712070c48901321e1c43b837506ee03841e086630d2a1ace2ce859f0e011a562f48473069e099c39f866b0e621edc488870d067a214a331c48901321e1c07083c10bd211cc1a7887704ce1a2c22a84830e621cfc2cd837506ee2fb4648886881c31f541a7887704ce21f434587d10b3e19ac04687b2813304ac2f48473069e21dc133818b078e283439880990b3a03843314099813221da331c73f0a7614f4331887c813311cc3598267141a1cec398818b06ea0ddc43688bd0e7e166c21280e90d2a026404d887e917b14ec29e887f8fa21ca4214486d84ce2834398859f0e7e14f43fe825f013920b6014801701cd204601280171f9e3fa4191c535012903761338c030646093c04e80dd1009202e405824f0ff9202e12c809c87f7193c1fd4803859e1fda3fcc31b058e1a623fbc4bf00521fda3b2c3770e7e432c2f187648fef1a7c7bc90ae8fe70ddc2f285e310223f6440c47eb86ee1cfc86585e30ff23f6440247cd897e12b425d84b50fe61f343f7468986ea0ddc2ce859f0d111f8e23a8473113d1f561ba8a7a8fa30dd41bb882d13f221fa0dac37506ee06d23e6c7cd06a614f43a0859d0b3e1f52246cfd9109d0126327826706ea0ddc2e180490b3e22f2214c37506ee1fdc4fc880284cf109c133842888573d9c42944298852109c215848d10e110ae434842b10ed10a621488688f1f0d341a9809d100d10a621488648ecb22b47ec88488e0f14ec29e88850e52201a35bc25f04ae027442981ff10151ace12f82570d6510ae21588648d67027440146638e5220021d3c8a51ebe1e3a15bc5e30c961812133c37506ee1e820fec5a9056d076e09882f680ef01dc502807704ce076c0f287e10f0e20544fd90af0d6e3944857899310a506560ff885280ef0e9c1808077097e00a425684bb096a1c1c3318195066e0cfc19e8c0904ea1f443f587e710a607f413d8b7308aa1f8a331c4bf095a165c56586631046205c40d84610e45198e13386b3021a198a383c4bf005212b400b80e70e0e165c3314707802e00a407386630c260e9a359c4bf00521acc14a827b1c923b1475882750e5e0b8417886e913223892359c4bf00521c1c72c82750e5e0b8417886e90d5e1aca383ce2f05123992359ce5d1efe38421d3c077074e283c73545138a6a1f9a1d3c077102a0a3414c8a0f04ce39640868d7883fb0ddc7238e450882390203bc02509760ddc6ef8de700ee36940fe82111fb21d943f341fd80ee089c6d240779bbe12fc01480770a260e9c35981fd1efe0b8413a823104ce007c25a82331b2a075c34f80731272) (ReplayFast.packedGroup 6 0x7b400e825300e61dea17ac01d035606b40d782f4861300740d681af13310b9626084af05ca208404987c906320bb417182df0b210b8e00e81ad035e0b8a172c09305c90bb6170801d035606b40d7830885cb0afc17782e505da023c297877b04be2072176c2e1035606bc00e81ad05da0c2614482f59b3208cc6c942ed97ee1b743a7864b05da180a172c2ef05be1e8c00e84c1095e06b40d7859105ca1f12177c31b06421e8a176c1b1035e17842f282f9011e14bc3c0825f10950a8e15182ef05be0bb2177c32b035600740d681ed172e0bb4286885b00e6095c3c141fd85aa07f2176c32b1026217c00e84c1095e06b40d7885d0b220b962c082e39c0208cc71042e1803a06c40d681af1c1608cc6fa42b7800631fa151c32b0fb609d419587db10be068c3d683271025084e10987da84eb024c341426b836206b40d782f905ee18b46074267824e161204bc1b1035a1b5a013c0f3084500763fd801d012e1afc133802707860a8c3cb4097803a1fec17081b1035a06bc35f90bb1e5a090c31a85390c4e18bc3cb809702de09ac17f8fd50ca61e0c13a825b0ef109d63c1818d0f021df42388275056e0b8c3cd877b0582124c230878a85c70cfc3bd87770582124c231878a856f0d440d881ad035e38d470d82b71bf909d6049827485c31fec1708851177242ea170c7fb04be0a8c4394027804e06b40d78f2d110d007600e87fb054622cc35f90bb0f26189c12f8fd510b10ade17282e7054e0aa479a42a3835a06bc79642a19d9a0d02133c01d0ff6009c15082670f250a8600e87fb004e0f1c1e2888284ef36cc6dd827d1a8d09d63c18781060e1dda133c3c10f11088e11188ab0f7e117444a422384461eec22a87b484471164231889084270c243eb41c7838e1e7c18387d6838f0c1418e87a881c31f6c42f83131079011640988210612203a013c0b30aa2071a00ecacb0ff61afc3c287fb2176189c0d781ad0486059c317816f1e1a109c229863504d606c417f801d0f5e20a42d0886b10c620fc070845d008a1dc200ec7fb217606b482a81af048618bc0b7801d02ea1304013845307ce084c44687b903061fec0d681af1e5a228c0d8824302de42ec31782ff108a1afc0118015012a1d8c29a88a6842718d44d641b588be0ada0d1c1b1035e0ccc0ed40dd827a03720cac2fb05ee147463441599e5e0df20a3c0170bea17e428040e788ba119c2318b3c81bb06c40d785fb05fd012611182f480531684070402584c60a8200fc4631961005e0248017212e214c00f87e104b6093443a8ee50ff9007e0478017809216d4014801f004a005c3c380dd0d6e096443a852f0fbd03760ca8048813b198428685d681331bd41d240778b520aea024c0770f62012404c85350fc102661338877013a21c404c86b907f61ccc7a7818710ca1174094886f102901de046809d04ce0dd41bb80e7028e01dc21e89f90092026429a80dd0fb1051e405878681cf0124012801706450276408804990f2039c43b81a308ee19142f18267097e12b42c7814710ca15fc22d8d1b18ce1d8404e8ebf07661cfc2cf80491db6056441540e781321ae2024c04910ca21dc2bf8865097e12b42c78029002e0ddc56580e71c1102761ba8ebc8093219443b857f0c8a01240d184770132099c1bb88490f1e1a247ec88ad0bc618143b387610eaa1d9464b853f100e0274163881a82b3056418081b51ed6214a0dac31b06422b2c3d2415986ea0ddc4fc843c809306d41338877028e2194024846102b21ccc3a7889b0c9e1fcc30041b584ce21dc0a38865009211840ac873b0dca1cd43aa889b013212fc01483770ff2214c0da8273042620947ec8831216211bc3d342138b3e0b0c64b41b584ce21dc0a38865009211840ac873b0dca1fe442984bf00520ddc0da8fd90f8d06d61338877028e2194024846102b21cec37287f910a60274399874f0e6e1cc444d864f034611dc0da86190c36187c2f187eb059e3f6c3fb88af04a21f9a0dac2cf03321814180832506ce19a440187cc8093226c4328147097e12b42c7809910ee099c1ba8377109e3f64458845502b21cd43aa804910460b0c41d89f91af622a20d1c86510ee068c2bf82131115068e0d181b50e5209d440387d50e4e1e5412b88b484eb06d44328147013221dc133864f042611840ac87330e9e319c35c42138e5220343ea87270f3a095c46041b5834621940a3809910ee099c1bb888b108622143228fd908c2056444087330e9e319a0d1c4a110ca051c25f84ad0b1e026443b837710f2084c2bf8eca828f219444d81b5097e12b42c78275028e0ddc0d18ed6828f02641bb814710aa12320d1c277034612fc256858f05460eb413a826707e21c8c1ba837705c610f213ac4bf095a163c04c8377094209d443c86b91b0a21a213ac27510ed0a8e1ba8377054610241fb8eb685470dd41bb82a2836b1c440da42a39d720fc475e41b58546226c38c81a3097e12b42c7887706ea0ddc170878f115a116c6848d8502a63b5c45081b505c70f2443042e18546226c0d184bf095a163c1ba84611d7a0eb417088608547023415141b5875e111c1e888790006099c1ba83770c8a319c3b487610e6e1cfc2cf868907860f046c181b510a63d7c1d389f9106d09de13b81a3097e12b42c7837506ee1c6444d8eb31d263aac220888105c3))))) (q (q (q (ReplayFast.packedGroup 6 0x116c19f83d108f2023404988d313e60cf44e3825f0a5627c225bc15307a112be19f847908f6024c4f6433f82ba11541e884af067e11ec4ea44af82ba1154230847b012627ba0aec47b02ba2b7a12ac18d085a1674223415d895e057404989e882bb0f4419f8301067a271423e89e1135211e425784b70cae0cdc4df85e9031a05744db863b0c6e12ec29589e704aa40e44cb44bb88fa27844d486570bd206340ae82d3136d12de4f2833f164d12be22b8c5887a311ec04984af07a212dc25d89e908ae278a25dc46108aa27ba25bc4af09760f4464084b708c21154314816b08f6299418b8369158912de0b584af09760f446408629096e115c52e831706d22aea25bc47b16460c9452b43d18976024c25e83d1096e32021e8c47908fa11ec4f589ed07a2279225bc4af097a12dc23c8325097e116c52c44bf88f211ec53044bd897605ac0b98155178a33b225dc4af02d605cc0aa8bc50126023423c84b50976321426084bf13ca12f459344c188f211ec4f68b3d064a298225fc47908b62bf225dc4af011a12d423c84bb15c112f61928a58897712d425b847908f611fc22d84a2896f11e423e847b166e2cf41e88b26896b11fc25a845508ae2c2c1e1892a896b11ec23f84b5078630d225ac92308c224c2257c16b02e605545e28093011a18c4314847908fe185429581c3218611ec6408cd5193a33b45e4844107e208744f1415d8b420b04131815d06c112b663d8c3b02a60a1c5c544a1978611045e643b588fa11ec5e28c111a9e0ed220fcd0b053e2f32006c00d17462dbc1448b78801b0034629828717c11076611821717a1104e2d0841284a71484294830881ef107407b841e849f256422f8a60812f0074127825304ae025c40e8fdb1025093e3bd80978f0a025c7ed801d04a62142070c29f1ab5025e3c2824f003a038412b80971069093e2508015003a038412b824f11761fb419d832d117e099442544a183fe038224fc4d50b2d126e26985368927373c1458dae816302c4015448d83162b32133c5e504cd1226265802f090f013405c8b6d1695120e26a856f0ba2165220ec41d0bce16ac139446f8c52189c0e2800902fe3b9c078832309c2075a233c6350c4e175a225c4ef035a13542e58f151dbe14741844447858e26e48664017802e1a12215c0170c7d10a600b90588847005c24d441b802e13f201dc01700750e6600b8398882b005c292439f802e0e7a020c01700810fee00b8df8825b005c09643f7802e17aa1f4c0171cc10f9e00b8532825f005c09743d9802e3f721e4c01717350ece00b83d8875f005c24f43a7802e21ea1d2c0171fdd0e8e00b8f408713005c2a74379802e1dd202ac01700a90dde00b902686eb005c2934367802e3b621a9c0171eb90ce600b8efe8647005c77e402b802e00aa184c01709850bd647388e485df005c1ad84e1174e41c2176c62f0abd05860c38160836b0c840da401f830e007a173c33520050a0e180828280eb11f403a4063815e018a092c4c102490b9601b8ef885c713441c442cf859e14420a0c4cb0281012603e80488007000c5c642e18006326a15ac00316b90aa60018cf6854f000c67842a380062fe213ac003187d09ae0018c608473000c60e423780062f1a11ac00319a5084e0018cea83f7000c67c41db800633020e3c00319dd06ae00b8231003a3eea0d1c2c307d105863248b7c824b16b43b740e986a2219a06ec64f1099011627989cc802b011429580dd011a005206ec015008a3d9c06e40e1803a0384129825710b5038647a801c81bb0494070801d0ef2095c3f6402381521bfa00ac1250046005404a80dd1fd2011206ec12501ba03a410c821705e903a600e80dd046a06c40d780451ba606ac0d687d70fd211c407487791eca1f6c0e3865705c20b9c03981ed05a60b7c3e987cf0ace1fc2074c01d04a60cac3ed40dd808a3ef406e8045003a03a43f488590a5a095445940e981ba068c04780dd03b6068c23881b1035e01146e9801d06a606ac0d687db0f3e071c0c68657024e37cc705823701d205843718361057e01cc0f640e9836206b407482a70fa60b4c15a41a3803a04940d187da83b703740d881af008a374c3eb81258a6a011206ec04501ba3d94022801d049a0944295885a81bb08540118015012901160118015008a0854092809501ba3e8425784bd008a085429b40dd824a0374109832b03b61eb4232885883b70114126801c824b0234022832b01c30074126824f0f05037606e804506560074070824d107903860708045003a06bc0fd8e1c81bb011400e824d036206bc17b813106561eb410980dd10ae117c135882702c6049417c86230bc2038400e8353035a124471b8e1d1bfe216415482390c921a42070c213008a085419581b1035e0c7c19480e103b61eb2109c045003a0cac126885e808b0cac0d881af054601143fa827504260c8417b81310f3d09d6022827505be130425787cf0b220bb41714275835a06ac0f680450546007403981a384a61de2022c2a3065600740d881ab035a06bc17281ed172e0c240d1804500e609d428680930d060be417b8ccf0c5e05bc37f90c31bf608cc7074275972e12bc25b852f0a1d068e195826b04e9011618482a3008a0c6c1608838808b0cac1518309104201140d182ee86130b8415182e506120bd413d81ab035a) (q (ReplayFast.packedGroup 6 0x11061a984358292039a20fc5a7087217621f9c41f07e6361c2048d7687e70fc41f98d7c883f2e446c6441da1ba0b5479144138102039a168c5a905a1100611e851a87d72ecc2c74005800a112a1f0c00511850bbe00282ee87a3001435240b5800a02d21e6c0050a290f0600286f6876b0014785420b800a082a1d1c0051b1d04be002812e80f7001403d439b800a15ca1c1c0051dbd0dbe0028d5e86a70014336433f800a3c7a16dc0050b790af60029010849f00141d14055800a0152111c005202507960028eea835300142f6417f800a13d20bec00506a505e60028f1c82e7001479d416b800a3c820aec0051e1104ee0028f06818f0014063412b800a1902073c00502fd037e09385e5027503761d6804d0e260f32005c005035a182c307852309ea0c22002c00b000903162b88a868143093c232845712ad00a6152827b0189003628c8613044a14da005c0df02ba002c0e2863702f203740b585d303ca137483c82bd02e6039c01481a9057e109c2be800d0c7605f423c847d08f611fc16c8c770492194409587590eb61c74372877312f625dc4b8897912a206340758413088602820f2c16b01be037408b815d001607140f840dd82d6037c0ae800b038a03745f4907681bb037c0ae800b038a18dc0b580dd08f211ec00682230c7611f47d48c2b09f210f4291842a82e7039c006847908f6257453f8459150105ae16d84bd01be05740f2800b038a18dc0bc82bb01ce05f40b581731952169408e8ef317d2311c5e8827b1fcd07960f2815d01be002c0e2833d97d207c20f2c0df03ca0b6c0ae800b038a18ec0be8249097a32a45e88a0f0d0e107216dc15d0c5218dc16f85dc82bb037c257847b08f2039c006862902d605747a28c7705b6039c0ae850d0c5205ac7a2863b02fa05e409081e300e6092447042db85b63c5c06f42db82ba039c06f80dd02fa05e40b581730b1600a40d482c7097a16920d4c0e7001a11e423d897e82bb037c26a85d10b2a12cc06e852b0b45039e07383f107d60fd406f8b8519520444087815d00162fa40e281f282bb12bc06f40e781be2f2c651840b07fa2e4c67f810f16be0cfc5cf800b1dee19da06ec00d01ce037461440e788f211ec073815d08aa116c4c5415d88f611e4073898708c2261206fc00d08f211ec06f815d03520b6c07384630a562ce216dc47b12cd06a622a845b08ba262c295898882bb037c23c847b02ba11742318af082bb037c0ae800d08f206a41e08968835311e423d847f12ea11544b9415d82ba33b45e28cfb081a12fa0aec3f319f5037e006862908f211ec06e8c290a6a14ac0ae897d01be25120aec629001a0374614852b0a6a11e423d8c5908b2278c58f80df84b63f5463b40dd801a11e423d80dd174225ea06ec47908f6119422f8b1c8053003423c847b14b2295c22c8954801b11e423f808d00520374260800d14b2294447783c319a9003601480dd19d2003414f8be917850376014800d179603741fa8cd881bb0f446248029011a0c0423c8613150e33545e18571096a12b452c402981ba00a406f808d0122057410a83d108fa11ec23f833d07c206a42558a5111de3c0c16d433d81ba00a406f808d08f611fc5f484a1160e248c16dc3c31791037601480df001a0f4423c847b14b22c7422080dd03522fa420f41a988fa11ec1f090670769037e00683d107ea13045e58c491799037601483d1179631242504029801a02340ae847908f6037c014846108b62984497829306de09645604029801a037c20083f5011a05741e8847901ba0e0c0148a6715920a4c16d4029860205e423c847d0c6e11ec19b833d15122b0455f8a3f05260a1c79e86d10e3600a40d48a70870710041fa817908f211f431b847b04b224d4479892d066e0a4c480843511f606a616982b9177e318a06ec00d01be100404683d1060211e423d847f08aa037449888f1067a0a4c48484a316e1037622a815d07a211ec23f80dd16260cf412c8aae81bb05741e1825908aa00341fa840d07a211f423d81a905260dbc55e80dd15860b7c252436f801a0fd416dc2d9073613020d4ca65067a28f206fc08d02ba0f440d480df035200340b5808d02ba0f4423c847d088211141b78383096e0cf452e892b163612d414f82930316188416d84ba896f11f423f8ab1155a28ec483829f05260a1c0c5809b078603a43108a6f15720b54252cc6f07372f2c631438387060964477438386020a4c14386990db61b3479e825912560cdc47f436f924a2c9c19e8382835300340468091010e05741e8847908f606a44928a59163a0a4c220836f0707096455a436f88fa11e458c847b163a0cbc54c84c515020b340928fa318c506a62fe800d02d602340ae847b08ae12d43a98a5712460a7c149818b0c4212ec12c82db1565037e23d892316460cf412c8ab2801b12dc0068b930986023423c847b08fe2e2c2208b1d160e248c1e18b8e801b130c25b809102ba085423c847d08f611fc6088d4f07c2037c5bc8ba30ac212ac5c381a91e060dbc5c5800d16de295452c8a5714a2133c22b838307361292261c4b708fa11ec2618b931a9e12fa261c3f1170912ee23c847b0975130625b84bf081a102c65d44bf974610245c244bd88f211f456e44bb964a2c8422b8b2c895f173c757433f978a3abc2e78d0b0812328a0aec15d095e) (ReplayFast.packedGroup 6 0x7946938dc71b9a02e42ac891d014e1b847ac8f4b017a07dc0fc8af9154e060415f821f0cae1ad41b041e5842a090404c8067077a35140f280691ba234a46f18ddd0062177c33b41e5877a085433a808d0dc23d647a5839d03ca3f2c12d8b41154a2a8c4b184591bc10bee2a380151f2a005c2b1813104450ac600a80a70562005a12cc259063e0c744c042b18a8e3f243f282230ac50a7e05382b084b32aec194896480bf01f402f9040843b0aec6a341e592d60c74553415b87561b9c33b40dd8a8e16dc7f889ae8143134c28c836880bf01f40f2814f00be093a04cc21d00ce085404c851902b6151c2b180dd01423c440bcc16f09d502862ae84d300fa158c2a3851906b6005411d84ef03c60de4184817907060af411185ad0846058c0b687e5026204f480681e508d614ac1de847b092202840f08e7f089a394a07aca9f04b2245206ec06702b6151c2af86230132158c06e8f1102de0bec0b3821500fa3ee40f88015007241c407a8428826b395414f8d6881bb056c03385470abe188c04c8555043a08541de8135075a34d47408e79005e02e406e8d451ce90eb626583ad1cd234c401784871a8a399a1d6c4cb006e13e42718d451ce234cc05c806c826b08ec03e856306b6005401c8057005604d417d80cf07a202ec1e0809486d30da429b415b80ce056c05380731f810dee19183d086d30d6c11e84ef04650c4625b8e82849b01f42b1907102620934158c2410491093601c81670356038c0aa42338a1e08361f3817c83930c8c1e041918cbe09042e0415b8656284208ac60f070503d606581548133085c10e80671f12386404c8fc91f2a3cb40b38d45201a385c33f83ad1226096454e409980ce0854040c70b00ce3e2410a867f00d3430c7b48d1880cf056c04c82150102056c0338f5f022a403c7b484890cfe14ac03482191a4a02e44628329124101a66938dcb0172231448d84651241019e04c848901ea1a1c25a80690432320c05b81eb1a4a07840338d9080d312240458687096a02640ad80f51b32320c05b81151a4e00c40f085031b26012c11980690cf21aec5ba83cb1b85020627a808082b7026424480f509a62ef410684b503d6056c0f0867f043234946c880b900cf012c033415b891203d404c8bbd03d6349c269820d1b3212d40f08dc71b2602e4119815a80cf00c403486810de6019c1bd8da7099a0fc46d584831b45056e025803100d219e434086bb0de6072424a875e822b02640f580f48133122410a8115016e1a1c04584b5049a02640ce8f5f1eca343433f846d032208646d48d251b3e056c6ce41919b9a349c6e28dc302b715640ad4099849a122434384b50116045404c82191b523494264803103e2122410c8d2501ea085433f87e5090e367427b90dd08da0ac40c88195062102665de8489049a349c34384b51b9a045405b8d991666364c33f84dd013109362448687096a045410a80bb0cfe09347af8f6506d23434313802315a2140410c8da91b3e36742ac8d00849b04542888bbd011a0932288c6870cfe122425a80f51b9a36642ac81df1b2608cc00345019b9a02646cc44fd9b8a0eb46e1424d89fa0c74126894e89fb258c295876a89f3132453144b59b8208646cd44898912085c10e80f50d0e19fc70a81eb03c234b46f980b91699083610a8519041a41f401084b518d502062ad907d0a3215dc04084ea89130cac3438c83042e087407a867f1c3e38545de84f903e2137424444f983be37cc2728b570de21d2225ac2cd04820d5432f84b51305122610b821d0cfe387c69684891c2d13d6277801520fa14642698019010208341848eed0bea0bea07ac68701e9056e01880dc82b30a5c6e740f581ea05646e084fd016e056c27a81ed1a4e00c45de85551b8e13746e180dd1b8913d603984fc8133370c6e284c916960eb404c874482b303d410b8e1509a213f40ad815903da34b45de84f909bb15a46a2415989fa056c07a821709ba078c33f8bbd1be6385401b84d109ea385c70c815919a113f68578c8289f302dc5aa8e1689bb07dc03981158656320a07ac11502b6086410e8687175203d41af8015042a090426e8bbd0aba12b415e83831c6228e227ac5691685137626e811489e705fc0eb4115822a0f3c07a835f14150d960968154822b086410e868711ba0dac1b1836502ce189c6d086ff2185041608a810501cd13ae00a850309a61574111830889bb01cc0fb40f581ea087410c86871b2d131609680e68987032c01540f59b72085c3438e0c80ef305413880f500ed130604b809506463ca225dc6fb134226941628a4c87870f0c46744afa0ba10b2256c50304a5113625d8ad9095e0b14256439f873e113225fc293216903b607680d4897b15c41cc804685770a4c14b8de480ef01dc15d84eb0a1d11ee47b847b14850f0e1e189ce88a718cc22943c38786275a25dcaa5126e29da25bc29f1ae112d615e8272895f23e41e18a72895b2b1c481414786ae051c09544a5827200aa251c6a9053e0a1c72444a189420a4c13d8d60894335b41438e2c885b276c4e9842d13ad124e09c8135005511fe2da8c55085e118476d447d82ce3f7a23dc25f04b229a429789b085f319ec17c447985aa40da231c197014e039a22ec46b0926350a225c65d1e1911160cd80f31451110e02f805b01cd034e069857b1401))) (q (ReplayFast.packedGroup 6 0x41404042538092001c269817300ce08540e982531faa0b64313865f18d6091c055837108f9094e0248173142109461ad825083a70124003817300ce0854463835503fe09420a8c07b06e1044e0cc81d280933f6c10a806702e6001c2ad825309c20dc4089855d09a6025c286850302a201240b3817501660bfc08c81e30072088c796831d07f50bfe281850d0ab6157426981e104463cb4104814d008210f2024c35b1f2a005c0248407087905461ad855d1fe612440a8852b0dd5094e7ed8378847f043c1b241518a06156c2ae809702c605441a4852b04a60d1c15e82fe82273f6c003855b02e6025c033821506f213841b88375047e044c1b4437982e6320a11fc4c10072047a082c23f02090dd635881750646092403881e1023d0c76104831d06110da608f81e11e22059c0ba86b08327064c0e94365822207b21a4c5090a0618b41fb814d068d0bee17981ec85eb134c10f4173800e019c10a817306aa425c7ed825085630ac417f42b387061642127c4d7201505ce1598007042a05cc0f082410ad62ef20b9c19700e6001c033821505ea05cc0f681c500120bec0e780a7049e1c2a17dc2b317790bd6039847d1f810bce277836e85670854033808d19c9003628c8c6b001a0f9c30885d884a3134c2d18d0d0c2218341d141c98bea17e41cc417389ae3df20a6c357025605cc0e440839cae16e4752400785e6020c0038fdb1905020e0418007042a053403981ff118d087e1e6853683af17ec5dd414d842a001c17988c700ce0bec10a80830072408410a8d0d000e0bcc12880670106231c01c82d90d0e0bd404b81ef00ae075c0a6807906e204947b983650b02087c2c4829305760acc6f8855915c50bce0398082859f31a42548f7c81070b3c7ed80070106320a176caab147216045544089951e29dc1798a4881070234167852b059e0bb4003868700ce08541a4819d0a52020c04487e504ba3fc405e82ff0fba02940d8802a85db019c167821519c9097631182ec84a32f8c12e825111d10bc6253836e859f0bc44c682ce86cb30c450142cf859e001c10a83651a1a0da2167c2f1059a019c5d882ce86d307dc0fa84db11a90d9616c82f085a3199416842cd859a07da17cc2d903e90bc60038bbc826f167c09b42efa1b2059c62e84b106dd0a2e14f812a82f336fc6d6828b1a8103de79b80f6800f05e47ed800685670acc6eb840d1bb50ace205840f1bdd001e003817900ce08541ed40d388160fca00ec3f3081e3822003c179000e3cb40e88f9502de151c118801d06b6034c32d8ecd057a0dd2069c179000e3cb40e88f950156151c118801d01a601c41fd826d04a5034e0bc80071e5a07447ca805b015605d40b38231003a019c10a834b074a11f408d82df05de034c7c48f2d1a8a151c118801d0566094c2ba8bec85df001c0bc8f2d0462007410a81d106f20be2158c517039317d4184400782f214ac0bc8fdb000d03d620385af0611001e17782152046001a01ac59f05861b22003c21500ce0d0c1a582ef00e2072472681ef20aa01bc1038231003a0e94178836502f2151c15981170aaa157c31282b109be164c07a8369090a0e4427c8007006e00d469e436988f6293423f8a488563164c08b8ad1127a03d456e82b109460f4a1b2c067042a02341a543298316123430c858685df2fa4177431d87be10f2177c1791fb60bba179c26515f50bbe0bc852b03e2019c10a834b068602440e442b38cce157a158c3d31b122d64265874d0d3a1d1c5b48ebb1afe103c2068eac82f305e403384db1ef90a7e2d885ad0611096e118801d06b6081c179832301cd053601c814d1faa0664237421f8b26087c12d41c98462007411d82070391088e2bb8244830314641844179842a05e414f81ff1a3105e60bc821504820a7c68c822303021d7415882c3056607bc0e782ee85f718447ea42ef86d608c400e8067042a00e427086170e720cbc17785630166430c10b42b3842a0932158ca7904ba23e214fc07302f1085e6dd82171c1d096e6df82171c25093616c8d188447247c12e8afe843f087c111892904ba2ca2111c22304ba2cac52d422393fa23ba10fcc55043e24ec12e8b3e843f160c62a8a6904ba23da10cc2f306810646118801d06b61844291853107360c220bcc1f705b205e20c0ca4b04ba23b20bcc21516ee34620adc60d0c2204aa06eca6d05862aa2033cbe900cd02ee1ad832308c502e60b4817b01790286080810b01cd0206106853680d3071400482bd05660f34184406780ce0854040829f00d22dec050824d00a6090a034c067010202e403485471e5a3c4428c81790ac501a605c84d3042a019c040829f20aa01a468c867f032231aa05cc08103e102660b7816702a90206040805700ce085412084e10132028601c8015012a063c1d283648133138401c83fb06b6005410a80bb06f61b82040c09900ce037426984ef0102157415883bd128202846938dc709fa02e448940a18aba019c2a3835b09de00541298383073614ac2698099042a0864050900f05f605bc11d8223189a28d2050c0670a8e138404c82152082352412c81e1079d020606e8067002a0854050808081bb02640c0855501ba349c6e08dc71b9a00c405c84c9090e370c0ad8d4481bb019c06e818083cb07943b5896283cb0c7c18e896e8303026403382150482) (q (ReplayFast.packedGroup 6 0x10962538d5886230c4421240d18ae2034223fcb8112c503d62138197057e0b6400680f5017a02a40038c4e871301b426884cd1bd90a1600389a680db0a14036838884ef128413b40f5800e03d214cc947053103de2f380f688b7001c4ce4441839a415220dc44111ad0a06140841a82570904463835b02551106003905313e9035604b802b01aa02521fdc00711a10ace26c82b287ef0ce414a827f18a236ca1faca0f1ad50e2669d8d2f051234aa1bdc4cb175a13fa14ec29d07ee299c22d8a6081ab04b406a41478a0e051a09ad08302690dc62e78f1684e709cc4e042ef82de0bba19ec37506f506c60d884c2830306bc0c040778ae201da0a3c661028d0c960d884bc80d306c40344317807e1102185c35106e10a761fd8a58853327cc4f6845f12910a46003899f11b2095c4fb40179a1a0c3c00b4273862e0c2c1928a8a81a309cc13880d11f210a3e0d58389048d05666df8a0f1cb504d609a833d051e05646a1428f85220a3c6a84135826a0a646df829d1a810c4631283108777249c51285bb0b7e3b4219ec293051a0a546b9408381063a8a0e9c4b303a60cf20efc3f5149507660ec81e103be0b4c1de844d07720eec02d88ca874f073c1d3440d91da292c12b89fe85c710341718ddb098e376223dce6d1fce372a069c0d315a111be101829a88db02c437f446b88ee424a231ca131215110e7c48442872713c405780b307250d9e1b3826d053511760e7812e8887110c6a284a717d5116616c88de881f17441f5c4d307d50ffe305860f07450fce01687570115055e16c815686df0dbc0f8429b8356090a0abc29b199e14d42c9822f053614d4667822d042a0ffc04981568537089c14d420d835e074411e820c8537024c0478535045e08b41f98a2f0222116414d842887e7023c29a822f045a08540ab83f30a6a08541ee88df1f12430c2078e7d1cd20fb473d43f382ae0fcc20784599f12237a207d0c3081d11561c8859488a728cc51c830712a5113e81a8f1921b911360f882d321b9110e7c48d4506ce3454121442d838a0022193c1ab048d0c36860830d17e625ba186c327061a2a52214c8ed1472097c52540b1815a02c2211c30312bd0fd647683c714910a6e861829a87e70fd41f943ff913a0ffa20dcdc11c660a247374413a0c216642bc908a881f39a43ab8dc6881b0b8c26784cb1d690ffe6e78a0f1cdd0fee52e845714ad0fde22a846114c90fd61fa83fd07fe39ba1face89081239aa1f9ce871d16100c73641338266113a1f7ca0f1c7d0c4631686350c72015a14dc3110536379414e8d4687d30e947cf411383ea14bc0f684d702260034805847d1e220f7e00386fc858b0c8c7cf40dd81ba0b121edc07f08250b165268a2d058a28e2009c01316910f46048808706450aee03d904083cb079415d415787a2055a024cbf100920e720afca9702bd0c56290839b06290f660b38f6c85b70b6c184417d8b96171c0be8383093d04d609a8db887a718d483443d187a22aac1938962861f12e418743d186360c644b74321a19224cc527429b8536288a188c3111b8d0a164e48dd485030a1414d82811c7d0a166ed82851b610a0e141845c84b309644f489c506422512145c60f0c160a2a069c4a71f8d007600e83f3081a034a1e7c5f105b50f2e5278a33144e254a1d6c4cb19c105ce59a857101a2033c0b982708757001c507439f8cb2175a1c8c55307050aee15d89c285170d64145430f895614da167c3b3077d0a7e14f834880bf436402f400b8a62002a133c30f04cd005e1ba8016825f063c097422984520b3a177c23b05dd0dde1bb84ac871f42ec214437b8952106a1b3c37506cd0de61ad846280c703bc0314377801a025a1bac6bf012d05fe0e2817e86e311d48264369864e16120d1c30d03450d960c3860886a70c3c632429985320a6c6b74339810242da15cc2b9193e0ce2069c3f501a63aaa1a4cc9f07b1037606e82c1137504e6010813919e90bfe4a982ff12d902260448afc868f2aa42178a9e867b0e6c1cf4315868e3e0a17fc95f12de09944ad42cd960625b41f78a92803b382400e8fb707e50036297800c82af254c51c8321149d01164e189db058e269a006c04500e6055c0068509032e3f0405180a708fa00fc7ba852106ed00360228073001a07da12ec5a70cf9085e2a1846707d2184c00a419d83de408c0fa40f593860bfc10b405781ea04aa022c315038a002415f8007008a065c02b82df03be07841698fc104ba16cc05384f321ba196c333808d04a60d22022c3150cd206740ef81d903c20b347f687e5008a3fc202bc1c50012015c3f28442862b14ac7ed82df057e001c18a82d31f4213ec4eb89db136a27744e189a7156e167c2c0838f0ff10c56039833c809f001c330804e82c30c540b04349928627744eb8c1f13850d1e31680f4863b3ba44d3404f809e157a17fc9430632269a15dc9dd0642250a150c4271e9a10b2129c427095d0946150834a843b3f641f281d682ff00240bf421793862dc44eb41d382e2114a0a3c3e7028d05ce1ab80e6820b00fc1a94067864600ac063811c80931474095400d89b63dd2003c049000e134c0b9809700ce085412981e903d6078c0e99055172a094428281ff001a091431a8627196a184c66785d92186043c10b88eb0103087415d82951b0100361ad8519001a) (ReplayFast.packedGroup 6 0x1bc038802a82a315bc5fe414d882e2412000c4e3142e0eb43a28001071500260048316827300240b5413786ba024a04ac03f012a053c0048434825713540be407789aa01da090c35b0419046e1ba828e8227002415d40c78012054205ec4d90515024e0368092813f003c2af4093832e237a045c2c111f101f616f85da80eb0f2c04440699a4607da02bcaa5078e2a9a01ec03d1bc613246e8403d8996134475140238a9a0ee427684f700460ef402b8069118e00f416c81ee807b129c01e82f9118d01a61de854d00460ee427680571fe20f7a02bc52f0a9a0ee401183bd08b213dc27688df03de08ac195404197d2354400380408087055c68c4041941e35f200ec27b029500660f7817f1439003e0af800f0032003404b80210022156c2368f9306ee01a4286855d003a0e6c020862d17d90106034800f003a148428684d30ab615740af800d012e015c21e401d801a025c01080110ab611b4295852f001a0d5c1aa807d068606ec63e400f801e14bc034850d02be0034290843d01e6027c045400f86ee14ac290852f00d2143428184d30ab615740af800d012e10f405e818f01e6010403a814d001e006c0378211064e007408881490012010c092401d9faa0694159839b003a0fea045c52f00eb003404b850309a60c24034855b0aba02f403a90410a5606940e9839b07060af400e8fd504b20d2c141829d08f501d6006809706120e940d2839b057a024a034c55d1fa1010e791806917fd00b626c806109ee0e5c20c839521be06b42e683cd061215b42b884070aa21072004c009018e022a004c1b3005a18ac0b480091e1900b6218804300ea34740638007005a0fcc2018279001300240e2823e80eb0d541ad8075005a031c045862b008618cc30a806d000e238c23184610ead031e03a835b06aa01b411688c680eb18f4315855f02be00240e2810f0222044a021c04300ea04dc00481c5180101d608d81210c6618ac31c835500da01d4286812a80eb046c13c84d50c7a18ac21285950a1e01d40634137823605dc31581690c7204442e8848304f210847868adc823700240e2811b04f204440f7411b8116048400481c5027207cc09b83591de605c40168bf102360ff40bd411b86ae0d641aa8a75151a3f9c51a811a82f7322410d8c2482e32fc40b8835502a6094209cc009038a04340f741218c7204e40888279024217442418d571f06031a090c139021a048209bc11104f200b404584d100120fcc1fe813716c104e600481c503de0b2c087806f00da025c016821501160b9435086cb06b23bcc31e817b0c5605a431c8f0d027234841df803b032904e613c806d001218e409c41959f060ab209ccb4320ba2b7406385b5218630f41648c5e823b136408a83fe816b134c68680b50a1d035616f811f03d2176a03ec27300fa290c4d88305146d01f62fe89a306260c7c518405b831e016c03e82df023a01b404b83d080fb0b7c1ab813100fa0cfc0c7805b01c6039403c814680fb01f480b818f06ae04c402d80e301ca051c03680971de2035419981950a1a07241878138832b176c7c28f81027101f60c783570262016c07180e500fa051e036809700aa0f2206ac13108260bda049c09101a9016e049806d012e016c1208521028e32fa02dc06d031e016c0988155065e02ee0498d18816b17542e482f480b7039409883570142038c0d5806d012e02c40a98101031e024c05a819500b611442098599097202ea0d7cfd70ed9057e297820f0a0606bc2ae855b06ee0e6c1c18bdf02be1c84105420f835e15742ad84d3001a025c18a837684170034063800707860e1c4e841e782ce05d408e41bb800e0f0a0d7c35b06aa00340cbc52f07bd0596267802f052a06ea0a5c00717d20fbc6db406b89960136026806a827716a41cf4137809601aa05ec1e70179048621681f0822b196c26a860b0a3e156c08a82da8237098c61641059b7a0eac72c40f58c96181a064c4d30465031e2868add084e2f7a05ec1dd03d2044a02fc23b00bd01ae017806a8177040407280e3031e06bc05d801900fe04bc06340bb8422083c0d583c081730c241e7839c816f276446783c713ad02a656783c51229029e1a8834d14d9028e4b588c504be258a047c9a713ba26d413289bc80db02340364073829604ea036c073017201cc5bb80730146065c05e80a300da023c07a800d032e0b6477080cd1e3604140548f930f4200fc07f807b0362079c05b82df091e092c78b8c69023643541408137071101b6039806d032e028c05e406d81ea028c090801505be0b64360808f032e003407f8ee1007e041403d80c90176435403690fd084a0dba036c0a31dc200fc0de80cd05be02dc5d780a705c601b43d08137800e324a090c2d901461b0404781970236086407a80ff020a0de4177822903e1046e16c80f51dc2032c064825081eb028c0cb81650235029e053844c817b059409040a588a611fc18c84228147023c039819701ea02f405c8f490fca028c05282df08fa00fc0d88e05024a093c7ba82f103e9049617d81f681eb065c006813701ea02f405c8f490fca028c23e803f049e06f40f682f3024a1a7c1b8824b18ba0944003831c826f03d40fb8197017a2ebc23e40f585b20b4c213819701ea429c00389d1136a270c4ed8943026e2772063c101035e031c05084a50415)))) (q (q (ReplayFast.packedGroup 6 0x63c7a68060806301bc010803080c301bc565843d15ba36d4043403183ea40d407980e301ca01b404b80611a8a02c4018406f80da01bc04b80fd025e024a043c0dd01710216036809708b90156036809700c604ba010c08501c6039400781ab0042055c02a40858042052407180e501f2063c0508085028d015630e80928043093c005814901ca003c071818f00da025c1e8808701ce01540d58021012a126a010c2df00420492077c0ef0231041600384be820709fc14b8d3e808301040a5827d01c103fe70181cb1d1d022e476808b12050076628801c81e32c044908257143d03b60ab861c818b001c20d407b8a0a04aa015c4ef005600140494059865a0cec17f404580b2001c4ed89dd001a233c5658fdb13ae2904022832913a101660038c5b13ba250c7ed89c3008a03141b289d68093175403d85c900910006208800080571354015404f80b2013a009c06d0042004c59a40738222030c0af810901fe04340368fdb05be03b444e859300e603c42978a4081e33a0c7468d37162e39ba039c0e301ca042403981ab012503b629781128187055c036824c817b247c57f825f155102e65f481048133003c2d14095896212a4015401d852a0072048c4d307c501ee0e4817680a72fa46a0800707e9013e02983be806f0cf414f4023852602f200cc0c301b5002e5f480b9006e1364309860b0c1e14d403680970016162c011802105be05fc04c801901c6039408d400b806e184c0c780b909b2183c29a806d012e002c16980f1206e026403d80e301ca025429580b10415002e01b86130172405c29a806d012e002c02780ed039e024404ccfa71f4a02640b5409187a204ba027c00b006e1364305860f00da025c0818018801702e401b84d90c26182c307806d012e0244005804f020704540ae400b8c1e14ac00581d903a5024680b80370c2614d4036809701da073c0818fa5013202440d2410381fe04ba076cc370a8205d40978098817300dc26c86130c1e14d403680970d0e158c28c8aef0ae2060405c81d1009e07ba001c0030d25031e001874280f3000c39f405d82221a5a027c1f10206043404c816b03e100de29a8036808706c415c403780da00dc7b3852b118d00de29a8037031e01b404b8131202e0cdc103804302aa1d441d240378ac6090411181d1009e063c01b806d012e088c12381cf02de05d4055812f07d205540388611064e06ec0c880ec809f063c01b806d012e03c481b8b45208a16b42d8820d0086105466340438be20dca01bc06d0a563d9c021403181ca0692011c50d0a5e013a004c4d502b60c22001c009038e000c01181fb09aa13b42e7802b801e143a011c03103b5000e01881db00462fa4004802b038e08dc154826b05c20a9c02e8213006e0fc40018fe70eae0a3403681010216085406382b680bb00240e382e103f605440a68003017e102c86d402b85c2008c5f48009038e08dc154802b000600dc109841707ca09d41438c748057002408881c68047008c15a81170055008e13582b500560aa41708be90062076c11b810f0006050434d87150422084c869841700462eaa01bc3f919720db2015c1c70013002420282e080130b8401b8003019a00ac004814f1dc100ae0368097019a00fc0188079005601740ed400982f205b4004417983f615bc09d8de8806f086c01b821308ea11c41f6843308e611d438f87250e2a1bbc10c83d480630b8410782b5006205e2107c20f0cde1ba410f420f841e0e1410b421f85c21cbc10dcbe9046d05e60bc86f90cde1c0c374847708e60df424b83a10469086624c837e842f0a8c0f182a884230fe41eb420f88ee11d41c641fb83f6083c2398471047208d417082a70752102438286f50e5a1ba4234838112c217fc001823717620ada107c0070d0e089c23b8473077a277c7e5856282f311dc23a8b6a81b700cc06d416b80da025c038806f034904763098015023903860bc80e100820a1c0a540e1851203820a3c16b028d02d60b580b4823b05ac08e420d82d60f6a08ac16b022903260b580c8817305ac05c420b82d61152039c16b00e504960b58124825705ac09541f382d6087a0e9c16b0721019e0b58066814305ac05041bb82d60f820d4c16b079905de0b583b482bb05ac1d1407b82d601ea0adc16b070504ee0b5871680ab05ac02a40f982d60572073c16b01cd03163338fd0800b05ac11e8004817b0a54020409d800e2654467825713b1002e0b5800a804303e416e802102d6027416b85a9018a0e7c03680970352085c05e40c58a1a04ea04ec09d018a381209dc0f905ba008204ec0f905ba0b5c2d4809d004103e60ff81bb02d607fc07884511c0a0b5c2d4806d012e184c0ad813b02ee09a407c81e30682021c1f4413b85ae04ec16881bb8696016c1a1402180da381c4634011802200820d9c33302e1027e334809e835f073481b8203069106960b5818f09890086010846e832f0e9c1c7419586722e9413b417f82d6134c2e585c70a0a0f34215821e82fb01b468c411980de04620bdc20106cd02a6054817d02f601b41fd852f015105ee7ed80a980da05fc361819515c605ec054417f95c6343c0bf40f588be178c36e874f01e906560bf8a1904ae2b8a0bfc06d122905f63338547013d05ee1c9908882ef0ebc233417184020bdc0b781ae82d70d6c1aa809282d3) (q (ReplayFast.packedGroup 6 0x10ac0204013837e07040e68036801f14bc2958030801b28e45368265155100167ed80051faa197c0d082d903320cac0ff8007001a02744d380b713ae233c4ee89db016611047c4818b011e26d412d803500e20a82006c0051faa197c321832b0602068416c81ff0c3a0cb4007801308823e2402c81f9002a007400c8b01160629f454a83c7001a009200ec1df00e9006600a818700322a445498a6b078e003401a401989d205840069084802b23e448f88ed11fa0994490401383fe03c42068013002a13a40c38465210a160406f400f95f2246c04482570882286a002cfd50cbe068416c832b03fe430c002861d065a003c078840d002600542748af91236095c50d4015918a25ac12b894e80272a4447e8257140d003e86182d90c3a197c19680870c8608c43ae80590112061c006848b0e6a1cc43628709001e24845808a7d15b6293c54a83b1058642e449f86ac801f061c0078a79145a29ac2fb88f8801f122c398859f006a2914525846b146500362178a75151a291c1328ae6800b06848618fd50cbe189416c819903fe001c04e89a713ae233c4ee89db18b61d740c589b5058600d473182a101a6094a000c0050a5e0004002800d009e395c2218225044239a46e8853504020a341af830d01da28e2006cbe9000a0034117832a801b013c00081ef21ba40d47918dd100da003c009800d121d004e02785b520a2020a007c04f1ba2395c0368e69051a236a006c04f1cae000403688db052a3a9430983dd005a113a000c0050a5e00340008092801b003416c8e56801b0afc1b580050c3a0edc0078007215e3f540ff832d0c4a004c6e8801503c601cc247800d1c063b7400e8271036e38ec34d82a50d7603fa00ac2bf010e164c041401384560012007c00f1d1e34e40278e5700263744017867100bd004e1168004801f00040028093009e01bc0fb4001800a08b41188e8f00da025c0038dd100c6004c751803d00d634e40278e57001e35d4087813900763a7c74e85bf0001003e7518005000e050434d86af001d004e6e882311d1e001c00680131cae07840f58e031a72012c42040139ba200340318e8f000e0afc009804d1a71004e6e8800d046201b404b8005000e00e40f18e030022139c0288323037200a401981071ae9003e1138e23034e3a52006c4cf009100165f4806d001a004c0078005009e07dc72b8ea3021e3a7c2df8014801b001400682411fe2157c32d81e5069639a200ac0150be5004e0078005009e07dc0068e5700f6001c00c85b51ba23a8c74784e306f60a5413d8ea5002638ea00cc03f035a090427b903515a211b40668564801f013c72b8dd11aea0a4c142400d800a013c72b8007027e00846ba8be91ba200f400682930032036c74e80c10af638ea006c005009e395c0328021031e03bc6ba8241198a0034007800b027e01ec0d6800703ee374401e80710526006406d812d1d3a02fc0b4906d1f36020c09d80ab08b501960be800f801600140278e571d46064c7c6877f061e310419780831d4a2934032809107ed00160338e23000a01ec0ee8dd103c2395c0f18d3900be1a6c37a84ef001e06b40038ea100d2126c74a8c0b087e01fc04680b5012a067c14c407f800e2764463829106d6115c60d4069801e090429180c880cf0014343405f82ca01260048ea4800b01ec0f1806d03c20904002824702ce05d423e80670225001603d800f0092082400283310935012603d81e300da07740f0800f035a090402f839d023e12a40248068800b073403681e11cae07746e8800f000e12ec4648005052a3a9203dc2410132409404f82450492059c0ba80af00fe013c014d055046201b404b8dd11c06395c0f68b431d1e2dd435586bb0d7a1a6c0828d75007e01ec01d8e3b00523a7204fc09900da003c04e4099809e0672048cbaf1ae9021e1668afa810b08040eb407b819606c4106829a80e7199432f83ea80472a9c1e28902803b0074011404183760102033c0211f3d013e061852f018614ac01880c28087196416f8439004e1594005841f04ba15bc2c6807b0766323424e8f1b023d005e19a876c802b0b643518087002a005c2a2809e802f06647a2862506c6005c043801500e60214652804f18d63e2418781ff01322e5c0388043059e019c7fa8bd90275010e0f380ad0086402c50e408780e63f6c686401583fe026400a80731fb6310200ac07300da048c0ff8fdb002902160ff807309b2134c294806d0246005400380b707760ef40624073845e42ba00bc09103fe3f5433480731faa19a432f8091023e06641ec8f7b1e7e402c00b812480e742bc115806880df08ac8574015a186001c1dd89da80131354007807307d6171c2e581f3045e01b4007807307d6172c2e385cf00de13540f98009044207740f482dd07b2090c0494009801e01cc1f585cb0a0a171c0d48015001201bc16e8325010a021c2a88092810f430c7278428810b003c0398ccf07d501ce007811d0a6a184c00a817e80df003c2e8811d081d01862f28edd1f62166c13086cf018d00de81b8203006d015612183d3048901060708041052a040a022cacb154900c61208cc500890086010800b00e5008601081530655008601880210126015403e80e501c619cc0cb81c31c9a07dc07e808480ab040421c839300a900c6018806102020154049406180de) (ReplayFast.packedGroup 6 0x34640038097040240cc54e8023002207840ee850b03920bf405184291a260364004803f037a124c158400980a600240404011809e004c0038005012634648198a9d0a7608042218001039e005c53680a7012e016c36a80270146124c5508d1303aa1684555864708920874551400185be001468c80110852001c0499055153a008c2da801714da08c40f781c1037e05ec5428263000200547218df709ca132435389aa802b001400b80070126415454e80231a3200440f781c1037e05ec2148a85002a2a9404b833d07ce41845d2839f01aa2aac21383531a2500560028d19002207bc0e08093012e0cf41f3843b03e9004600280931a32142c0039055153a008c2148011007e05ec54280210146333c55284e90a6a2aaa008c2df000a024c68c833d012e0e640088007002a2a14100826d048605a423e4015800a006c05184290126001c82a8a9d002e29b44818013002a049c0c1853b0136191c2f285f706162a942228aa08037001421480931a32025c0039055153a008c0088017003a06540df81e90589005e00280931c0e0014003801b002e1204022401b8026001405e864d000e028c00d8a85069e004c00380050126110454e853b039a0b4c01280611555006e0028d190036024a00bc005017a024c68c8017000a001c4818aa50316024c0e68d1900162aac00e8a85064217945668d12803b08042f782fc802f005c00dc2012075005e00280a30852001c552801312062a142fb8015804a2aaa009c007000a2a9a003c35d1a3204dc21480070026006c00a8201088611e447c808b007a248418d90cd0dbe1b8c362868f00b6009c0518d13122e41d4827891904c2021200ac01300362474003835d085204dc47e8303002a110c23c88f90116195436f86c5127e009c48b4015802623f41ae81f9002a23e40458017003706340c2891b1596231200bc35d0852098c1818013123a005c32a89210db6002c36682e90145005609b8e07000d004e003835d085204dc0c4825f0076004c014801503f2381c1ae8a790582005c01c8b00802f098c160830305d6433200ac35d0852004c014825f0312001c09b84431f1211e456b8a7901360b0400a896b00162c048638032802b29e41318127006d004e12f800706ba10a468c8137040200bc23c8012800f0d7468c8137000e00540e68017040200bc1218245060205bc7fc4017826e0d7400a81cd000e097c0c48429017a0b1c0148303169e1b6c36680171602006c02a80fb03f22bb47fb825512d62b2c57c401b86ba10a405e82c7000e062412f8017160200a41818b4f0db61b341308f2500623cf44b5813315e5005e1ae801c802b001c12f818906ba10a405e82c7026e08c453c801500520c0c1318265169e2c0436f86db0016013c36286cd014642e449f82e900361ab40fc84431c550056003825f06ba10a468c8137005e004e01e831b1601001e1ae8429017a0b1c4d98d19026e001c00a803d12420c6c00981b3010a028c48c80f50ee5004e027835d017a001c21481371a320b1c00a803d1242005c0298047131e0ccc00980a2807b075419a85f102c605bc0b88ffd02e6185200ac35d017a001c00b8429058e005401cc00b009e028c029801381b2344a003c35d08520b1c68c8137012e001c0e682d3206e004c10088cd1f62009403b89210b02056200bc03f01ae0d7468c81370852037401e801704be178431788f9032e032c020835d017a167c12f89b31a3204dc1a687730db601e401c853b11fa40cc489401793660d7405e803f01ae346409b842901ba00f412f88f9002e098406590610356080417e8243014607143b990c50555005e47c835d0852346409b80170083231400581b30029005e1ae80bd1a3204dc0c2803911fa021400b8919028a248201ec35d085202f406b8d19026e247453c803d008200bc01482651602002c01c80a2807b247401f835d1a3204dc00d80cb20c225ac0d5874a807700fc1ae8429123a346409b803b019606ac0cb8635007a4184017874b0632028a01ec2d5035d00ee09b803b039a07f201dc35d123a04dc68c8429008200bc0148a7904c600ec093803c80830c041818171152100ee16f835d085229e41608e29007600f6010896a80770d7448e802f005210a453c82c101ae062404b813f068a010c576893f02861b1a01cc127058226cc4a6401b84c2097c5ee8a7913660d7405e8137012e10a479b83190ee600bc36f802904e209bc3628127127e12cc25c84ab0036033c0168aed072a0c42018c261060e049c1ae825f21461b3436d8bf7006202f41638a4a8063292c09b82c11c0e29e2017c35d1a32097c0c481370402110c01880a3005e11e453c803915e604f404281d50852098458082c10c960d8436f86c5209e00ca01cc35d0062028c68c825f031204dc094803902e20cd42148b010c96178c1b48d1280730d7401880a30252097c68c8137040200bc23c8a7920662b5c04d84430312098421482c1006f03a4019c02715d900c61ae80ba805f097c52589b306ba02f409b8d190402110c12f8189058e1dcc36f86dd0d8a1d3c027903714f200bc58082e70be20cd4313801701a21852017c59f058e160422381b5084e2bcc042826101ee413c57640038d8a000a016d0551f1207140fc868d055500a6542825f15210096002800f003b14d468c40198cb2))) (q (ReplayFast.packedGroup 3 0x2b2c06e8a6d150a02940068263024e2aac016844b153a10dc04d80e91541000e0c18093078a2a74054903303462a12000c2df0002001405d4001800a001c0048a850002071400b8a6d014e240c04980a30306049c008800304c628e2008c0051a3208840028d19002e024c00081d10012004410282030852100404b80150856006402e807c802b001421480071206028c0c18009150a004c555864704ce344a008c0050a1600040ee800700122a1405181271206060c0e2801714da029c68c80930852098c0018205005604841a281348007110c7c48027153a2a8404d85a101d6000c1574009800a024c00081cf03a2) (q (ReplayFast.packedGroup 2 0x3c0028001017a001c00b8a6d12063464049842900062a9402b818b0012109c01a854915561ccc005803d1e9e028c542801f1a250026003800500062a94000801701ba013c1a380b88007001400380010126346400b80dd0852240c05e8acb0146002401e82ed002629b4001804f0b26398a004c1830336) (ReplayFast.packedGroup 0 0xda))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22530 : (runProg 6 (evenMask 217) (s22530,get4 s22530 0) p22530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h36 h70 h76 h84 h88 h90 h100 h102 h106 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u118 (R u102 (R u70 Z1960 70) 102) 118)
  have u104 := (R u118 (R u102 (R u70 Z1966 70) 102) 118)
  have u98 := (R u118 (R u102 (R u70 Z1969 70) 102) 118)
  have u110 := (R u118 (R u102 (R u70 Z1970 70) 102) 118)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22530 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4344 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1051,(R (R Z5424 u90 90) u106 106),Z1051,Z1051⟩,⟨Z2149,Z6274,Z2149,Z2149⟩,⟨(R Z3198 u54 54),Z7352,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u65 Z237 65),Z4632,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1293,(R Z5634 u106 106),Z1293,Z1293⟩,⟨Z2454,(R Z6508 u104 104),Z2454,Z2454⟩,⟨Z3359,(R Z7715 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z595 76),Z4845,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1500,(R (R Z5787 u36 36) u100 100),Z1500,Z1500⟩,⟨Z2678,(R Z6658 u110 110),Z2678,Z2678⟩,Z3663⟩,⟨⟨Z758,(R Z5177 u106 106),Z758,Z758⟩,⟨(R Z1737 u38 38),(R Z6130 u98 98),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2978,(R Z7157 u104 104),Z2978,Z2978⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4418 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u118 Z1109 118),(R Z5489 u106 106),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2238,Z6330,Z2238,Z2238⟩,⟨(R u63 Z3247 63),Z7443,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4680,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1311,(R (R Z5711 u36 36) u100 100),Z1311,Z1311⟩,⟨(R u49 Z2517 49),(R Z6547 u98 98),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3493,(R (R (R Z7750 u98 98) u104 104) u110 110),Z3493,Z3493⟩⟩,⟨⟨(R u76 Z616 76),(R (R Z4867 u36 36) u100 100),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1516,(R Z5845 u106 106),Z1516,Z1516⟩,⟨(R u118 (R u102 Z2782 102) 118),Z6707,(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩,Z3726⟩,⟨⟨(R u79 Z794 79),(R Z5327 u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1892 u38 38),Z6166,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z3037 63),(R Z7195 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4128⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4476 u36 36) u100 100),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1174,(R Z5539 u90 90),Z1174,Z1174⟩,⟨Z2300,Z6426,Z2300,Z2300⟩,⟨(R u127 Z3263 127),(R Z7607 u101 101),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4728,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1395,Z5743,Z1395,Z1395⟩,⟨(R u113 Z2538 113),(R Z6575 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3566,(R (R Z7804 u101 101) u110 110),Z3566,Z3566⟩⟩,⟨⟨Z690,Z5077,Z690,Z690⟩,⟨(R Z1547 u90 90),Z5890,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u127 Z2834 127),Z7041,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3771⟩,⟨⟨(R u84 Z903 84),Z5362,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2038,(R Z6203 u101 101),Z2038,Z2038⟩,⟨Z3093,(R Z7238 u98 98),Z3093,Z3093⟩,Z4176⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4560 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1235,(R Z5577 u90 90),Z1235,Z1235⟩,⟨Z2360,(R Z6467 u104 104),Z2360,Z2360⟩,⟨(R u127 Z3295 127),(R Z7670 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z484,(R Z4806 u106 106),Z484,Z484⟩,⟨Z1447,(R (R (R Z5770 u36 36) u100 100) u106 106),Z1447,Z1447⟩,⟨(R u49 Z2596 49),(R Z6618 u101 101),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3617⟩,⟨⟨(R u15 Z741 15),(R Z5131 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1629,(R Z6014 u110 110),Z1629,Z1629⟩,⟨Z2912,(R Z7100 u104 104),Z2912,Z2912⟩,Z3873⟩,⟨⟨(R u84 Z1005 84),(R Z5397 u106 106),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z2130 u106 106),Z6232,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3124,(R (R Z7274 u104 104) u110 110),Z3124,Z3124⟩,(R (R Z4276 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4360,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1064,(R Z5447 u106 106),Z1064,Z1064⟩,⟨Z2153,Z6282,Z2153,Z2153⟩,⟨(R Z3203 u54 54),Z7387,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z4640,(R u102 (R u70 Z286 70) 102),(R u102 (R u70 Z286 70) 102)⟩,⟨Z1297,Z5659,Z1297,Z1297⟩,⟨Z2478,(R Z6518 u110 110),Z2478,Z2478⟩,⟨Z3451,Z7726,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z603 76),Z4854,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1504,(R Z5819 u106 106),Z1504,Z1504⟩,⟨(R u84 Z2686 84),Z6670,(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3680⟩,⟨⟨(R u15 Z766 15),Z5187,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1788 u36 36),(R Z6139 u101 101),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2990,Z7164,Z2990,Z2990⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4430 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1119 70),Z5507,(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2243,Z6338,Z2243,Z2243⟩,⟨(R u127 Z3251 127),Z7567,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4692,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1356,(R (R Z5715 u36 36) u100 100),Z1356,Z1356⟩,⟨(R u113 Z2526 113),(R Z6552 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3500,(R (R Z7755 u98 98) u110 110),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z622 15),(R Z4887 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1520,(R Z5850 u106 106),Z1520,Z1520⟩,⟨(R u118 (R u102 Z2791 102) 118),(R Z6757 u104 104),(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5333 u90 90) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,Z6174,Z1897,Z1897⟩,⟨(R u127 Z3051 127),Z7199,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4500,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1180 u88 88),(R (R (R Z5547 u36 36) u90 90) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2318,(R Z6434 u110 110),Z2318,Z2318⟩,⟨(R u63 Z3267 63),Z7626,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4785 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1418 u12 12) u20 20),Z5749,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u49 Z2544 49),(R Z6588 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3579,(R Z7818 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u70 Z702 70),Z5084,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R Z1551 u90 90),Z5968,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u127 Z2846 127),Z7047,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3799⟩,⟨⟨(R Z940 u20 20),Z5370,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6208 u104 104),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3105,Z7243,Z3105,Z3105⟩,Z4186⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4568 u36 36) u100 100),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1274,(R Z5585 u90 90),Z1274,Z1274⟩,⟨(R Z2369 u38 38),(R Z6480 u110 110),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3299 127),(R (R Z7690 u98 98) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z512,Z4812,Z512,Z512⟩,⟨Z1468,(R (R Z5774 u36 36) u100 100),Z1468,Z1468⟩,⟨(R u113 Z2621 113),(R Z6628 u101 101),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3632⟩,⟨⟨(R u79 Z745 79),(R (R Z5153 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1656 u88 88),Z6026,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2932 49),Z7107,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3878⟩,⟨⟨(R u84 Z1012 84),(R Z5402 u106 106),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2135,Z6246,Z2135,Z2135⟩,⟨(R u63 Z3140 63),(R Z7279 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4376 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1074,Z5461,Z1074,Z1074⟩,⟨Z2191,Z6298,Z2191,Z2191⟩,⟨(R u118 Z3218 118),Z7429,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),(R Z4654 u106 106),(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨Z1301,(R (R Z5669 u36 36) u100 100),Z1301,Z1301⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6536 u98 98),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3458,(R (R Z7737 u98 98) u110 110),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z607 76),Z4858,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1508,Z5827,Z1508,Z1508⟩,⟨Z2700,Z6686,Z2700,Z2700⟩,Z3694⟩,⟨⟨(R u79 Z786 79),Z5315,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1812 u100 100),Z6146,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z3013 u90 90),Z7173,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4452,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,(R Z5521 u90 90),Z1129,Z1129⟩,⟨(R Z2263 u36 36),Z6408,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3255 127),Z7577,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4708,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,(R Z5732 u106 106),Z1369,Z1369⟩,⟨(R u113 Z2530 113),(R Z6558 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3521,(R Z7762 u98 98),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z647 79),Z4897,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1530,Z5855,Z1530,Z1530⟩,⟨(R u118 (R u102 Z2796 102) 118),(R Z6829 u98 98),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,Z3758⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5339 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1983,Z6190,Z1983,Z1983⟩,⟨(R u127 Z3062 127),(R Z7217 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4152 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4514 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1186 24),(R (R Z5559 u90 90) u106 106),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R Z2344 u110 110),Z6446,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3271 63),Z7638,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4792 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1427,(R (R Z5762 u36 36) u100 100),Z1427,Z1427⟩,⟨(R u49 Z2551 49),Z6600,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3593,(R Z7831 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u70 Z711 70),(R Z5095 u106 106),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5988,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2852 127),Z7052,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3848⟩,⟨⟨(R u84 Z950 84),(R (R (R Z5375 u36 36) u100 100) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2084,Z6216,Z2084,Z2084⟩,⟨Z3112,(R (R Z7250 u98 98) u104 104),Z3112,Z3112⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z4576 u36 36) u100 100),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z1283 u90 90),Z5604,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6494 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3320,(R Z7698 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4821 u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1478,(R (R Z5779 u36 36) u100 100),Z1478,Z1478⟩,⟨(R u113 Z2632 113),(R (R Z6639 u104 104) u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3639⟩,⟨⟨(R u79 Z749 79),(R Z5165 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6106,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2947 113),(R Z7121 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3882⟩,⟨⟨(R (R u84 Z1019 84) u88 88),Z5412,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z2141,(R Z6254 u98 98),Z2141,Z2141⟩,⟨(R u127 Z3154 127),Z7291,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4404 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1078 24),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2223,(R Z6311 u98 98),Z2223,Z2223⟩,⟨(R u63 Z3237 63),(R Z7436 u101 101),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4664 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1305,(R Z5689 u106 106),Z1305,Z1305⟩,⟨(R u49 Z2511 49),(R (R Z6542 u98 98) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3467,(R (R (R Z7744 u98 98) u101 101) u110 110),Z3467,Z3467⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4863 u36 36) u100 100),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1512,(R Z5839 u106 106),Z1512,Z1512⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6692 u110 110),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3718⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5323,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1817,(R Z6156 u110 110),Z1817,Z1817⟩,⟨(R (R Z3017 u90 90) u106 106),Z7191,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z4040⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4466,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1142,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1142,Z1142⟩,⟨(R u76 Z2278 76),Z6416,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3259 127),Z7587,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u24 Z372 24),Z4720,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1390,(R Z5736 u106 106),Z1390,Z1390⟩,⟨(R u113 Z2534 113),(R Z6567 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3555,Z7786,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z658 79),Z4902,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1540,Z5863,Z1540,Z1540⟩,⟨Z2806,(R (R Z6841 u98 98) u104 104),Z2806,Z2806⟩,Z3763⟩,⟨⟨(R Z887 u20 20),Z5350,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z2024 u101 101) u104 104),(R Z6196 u98 98),(R (R Z2024 u101 101) u104 104),(R (R Z2024 u101 101) u104 104)⟩,⟨Z3086,Z7227,Z3086,Z3086⟩,Z4166⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4538,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1196 24),(R (R Z5568 u90 90) u106 106),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2352,(R Z6454 u98 98),Z2352,Z2352⟩,⟨(R u127 Z3291 127),(R Z7647 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z478,Z4798,Z478,Z478⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5766 u36 36) u100 100),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6608 u101 101),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3613,(R Z7843 u110 110),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z727 15),(R Z5111 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5996,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u24 Z2878 24),Z7081,(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3863⟩,⟨⟨(R u84 Z998 84),(R (R Z5379 u36 36) u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2107,Z6222,Z2107,Z2107⟩,⟨Z3120,(R Z7254 u98 98),Z3120,Z3120⟩,Z4268⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4588 u36 36) u100 100),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1289,(R (R Z5614 u36 36) u100 100),Z1289,Z1289⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6503 u101 101),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3351,(R Z7709 u101 101),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4828 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1495,(R (R Z5783 u36 36) u100 100),Z1495,Z1495⟩,⟨Z2645,(R Z6651 u104 104),Z2645,Z2645⟩,Z3645⟩,⟨⟨(R u79 Z753 79),(R Z5173 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6120,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2956 113),(R Z7132 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3986⟩,⟨⟨Z1023,(R Z5418 u90 90),Z1023,Z1023⟩,⟨Z2145,(R Z6267 u104 104),Z2145,Z2145⟩,⟨(R u127 Z3165 127),Z7332,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4348,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1052,(R Z5428 u90 90),Z1052,Z1052⟩,⟨Z2150,Z6276,Z2150,Z2150⟩,⟨(R Z3199 u54 54),(R (R Z7355 u98 98) u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z4634,(R u102 (R u70 Z277 70) 102),(R u102 (R u70 Z277 70) 102)⟩,⟨Z1294,Z5639,Z1294,Z1294⟩,⟨Z2475,Z6510,Z2475,Z2475⟩,⟨Z3417,(R Z7717 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4849 u36 36) u100 100),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1501,(R (R Z5788 u36 36) u100 100),Z1501,Z1501⟩,⟨(R u84 Z2680 84),(R Z6660 u110 110),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3665⟩,⟨⟨(R u15 Z760 15),Z5179,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1782,(R Z6131 u98 98),Z1782,Z1782⟩,⟨Z2981,Z7158,Z2981,Z2981⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4420 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u70 Z1110 70),(R Z5491 u106 106),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2240,Z6332,Z2240,Z2240⟩,⟨(R u127 Z3248 127),(R (R Z7446 u98 98) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4682,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1341,(R (R Z5712 u36 36) u100 100),Z1341,Z1341⟩,⟨(R u49 Z2518 49),(R Z6548 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3495,(R (R Z7751 u98 98) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u76 Z617 76),(R Z4884 u106 106),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1517,(R Z5846 u106 106),Z1517,Z1517⟩,⟨(R u118 (R u102 Z2787 102) 118),Z6708,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,Z3727⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5328 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1893 u38 38),Z6168,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3045 127),Z7196,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4134 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4484,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1176 u88 88),(R Z5541 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2302,Z6428,Z2302,Z2302⟩,⟨Z3264,(R Z7615 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u1 Z415 1),Z4732,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1398,Z5745,Z1398,Z1398⟩,⟨(R u113 Z2540 113),(R Z6576 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3572,(R Z7807 u101 101),Z3572,Z3572⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z5078 u36 36) u100 100),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R Z1548 u90 90),Z5918,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u127 Z2837 127),Z7042,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3774⟩,⟨⟨(R Z915 u90 90),(R (R Z5363 u36 36) u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2039,(R Z6204 u101 101),Z2039,Z2039⟩,⟨Z3094,Z7239,Z3094,Z3094⟩,Z4180⟩⟩,⟨⟨⟨Z139,(R (R (R Z4562 u36 36) u100 100) u106 106),Z139,Z139⟩,⟨Z1236,(R Z5578 u90 90),Z1236,Z1236⟩,⟨Z2361,Z6472,Z2361,Z2361⟩,⟨(R u127 Z3296 127),(R Z7672 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4809,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1452,(R (R (R Z5771 u36 36) u100 100) u106 106),Z1452,Z1452⟩,⟨(R u49 Z2597 49),(R Z6619 u101 101),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3618⟩,⟨⟨(R u79 Z742 79),(R (R Z5138 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1653 u88 88),(R Z6016 u110 110),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2920 49),Z7102,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3874⟩,⟨⟨(R u84 Z1006 84),(R Z5398 u106 106),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2131 u106 106),Z6236,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3127 63),(R Z7275 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4288 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4364,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1070,(R (R Z5454 u36 36) u100 100),Z1070,Z1070⟩,⟨Z2154,Z6290,Z2154,Z2154⟩,⟨(R u118 Z3208 118),Z7412,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u70 Z287 70),Z4648,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1298,Z5662,Z1298,Z1298⟩,⟨Z2479,(R Z6520 u110 110),Z2479,Z2479⟩,⟨Z3452,(R Z7729 u110 110),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z604 76),Z4855,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1505,(R Z5822 u106 106),Z1505,Z1505⟩,⟨(R u84 Z2688 84),Z6672,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3689⟩,⟨⟨(R u15 Z767 15),Z5189,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1789 u36 36),(R Z6140 u101 101),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2992,Z7166,Z2992,Z2992⟩,(R Z4022 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4432 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u118 Z1120 118),(R Z5510 u90 90),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2245,Z6346,Z2245,Z2245⟩,⟨(R u127 Z3252 127),Z7569,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4694,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1363,(R (R Z5716 u36 36) u100 100),Z1363,Z1363⟩,⟨(R u113 Z2527 113),(R (R Z6554 u98 98) u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3503,(R Z7758 u98 98),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z634 15),(R Z4888 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1525,(R Z5851 u106 106),Z1525,Z1525⟩,⟨(R u118 (R u102 Z2793 102) 118),Z6759,(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩,Z3739⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5335 u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1977,Z6182,Z1977,Z1977⟩,⟨(R u127 Z3056 127),Z7201,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4144⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4502,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1181,(R (R (R Z5548 u36 36) u90 90) u100 100),Z1181,Z1181⟩,⟨Z2319,(R Z6436 u110 110),Z2319,Z2319⟩,⟨(R u63 Z3268 63),(R Z7629 u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4786,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5750,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R u49 Z2545 49),Z6590,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3585,(R Z7822 u104 104),Z3585,Z3585⟩⟩,⟨⟨Z703,Z5085,Z703,Z703⟩,⟨(R Z1552 u90 90),Z5978,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u127 Z2847 127),Z7048,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3823⟩,⟨⟨(R Z941 u20 20),Z5371,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6210,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3108,(R Z7244 u110 110),Z3108,Z3108⟩,Z4188⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R Z4570 u36 36) u100 100),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1277,(R (R Z5588 u36 36) u100 100),Z1277,Z1277⟩,⟨(R Z2370 u38 38),Z6482,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3300 127),(R Z7692 u98 98),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4815 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1469,(R (R Z5775 u36 36) u100 100),Z1469,Z1469⟩,⟨(R u113 Z2622 113),(R Z6631 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3633⟩,⟨⟨(R u79 Z746 79),(R (R Z5154 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1657 u88 88),Z6027,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2940 113),(R Z7108 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3879⟩,⟨⟨(R u84 Z1016 84),Z5404,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2137,Z6248,Z2137,Z2137⟩,⟨(R u127 Z3151 127),(R Z7283 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4378 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1075,Z5462,Z1075,Z1075⟩,⟨Z2212,Z6302,Z2212,Z2212⟩,⟨(R u118 Z3221 118),Z7433,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),(R Z4656 u106 106),(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1302,(R (R Z5670 u36 36) u100 100),Z1302,Z1302⟩,⟨(R Z2505 u104 104),(R (R Z6538 u98 98) u101 101),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3460,(R Z7740 u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4860 u36 36) u100 100),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1509,Z5831,Z1509,Z1509⟩,⟨(R u49 Z2719 49),Z6688,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3696⟩,⟨⟨(R u79 Z787 79),Z5316,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1813 u100 100),Z6148,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z3014 u90 90) u106 106),Z7177,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z4034⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4456,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1130 24),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6410 u98 98),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u127 Z3256 127),(R Z7578 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4710,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1382,(R Z5733 u106 106),Z1382,Z1382⟩,⟨(R u113 Z2531 113),(R Z6559 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3524,(R (R Z7765 u98 98) u110 110),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z648 79),Z4898,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1534,Z5856,Z1534,Z1534⟩,⟨(R u118 Z2797 118),Z6830,(R u118 Z2797 118),(R u118 Z2797 118)⟩,Z3759⟩,⟨⟨Z864,Z5341,Z864,Z864⟩,⟨Z1989,Z6192,Z1989,Z1989⟩,⟨(R u127 Z3063 127),(R Z7220 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4160⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4516 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1190 24),(R Z5562 u90 90),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R (R Z2345 u101 101) u110 110),Z6448,(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,⟨(R u63 Z3272 63),(R Z7639 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4795,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5763 u36 36) u100 100),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R Z6603 u101 101) u104 104),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3595,(R Z7833 u110 110),Z3595,Z3595⟩⟩,⟨⟨(R u70 Z714 70),(R (R (R Z5105 u36 36) u90 90) u100 100),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5990 u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2855,(R Z7058 u98 98),Z2855,Z2855⟩,Z3854⟩,⟨⟨(R u84 Z951 84),(R (R Z5376 u36 36) u100 100),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2095,(R Z6218 u110 110),Z2095,Z2095⟩,⟨Z3113,(R Z7251 u98 98),Z3113,Z3113⟩,Z4262⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z4578 u36 36) u100 100),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z1285 u90 90),(R (R Z5609 u36 36) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6498,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,Z7700,Z3324,Z3324⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4822 u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1481,(R (R Z5780 u36 36) u100 100),Z1481,Z1481⟩,⟨(R u113 Z2633 113),(R (R Z6640 u104 104) u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3641⟩,⟨⟨(R u79 Z750 79),Z5167,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6108,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2952 113),Z7127,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3885⟩,⟨⟨(R u84 Z1020 84),Z5414,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2142,(R Z6256 u98 98),Z2142,Z2142⟩,⟨(R u127 Z3162 127),Z7296,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4408 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1081,(R (R Z5469 u36 36) u100 100),Z1081,Z1081⟩,⟨Z2229,Z6316,Z2229,Z2229⟩,⟨(R u63 Z3238 63),(R Z7437 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4668 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1306,Z5694,Z1306,Z1306⟩,⟨(R u49 Z2514 49),(R (R Z6543 u98 98) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3488,(R (R Z7747 u98 98) u101 101),Z3488,Z3488⟩⟩,⟨⟨(R u76 Z613 76),(R (R Z4864 u36 36) u100 100),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1513,(R Z5842 u106 106),Z1513,Z1513⟩,⟨(R u113 Z2739 113),(R Z6697 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3719⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5324,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1885,Z6158,Z1885,Z1885⟩,⟨Z3018,(R Z7192 u98 98),Z3018,Z3018⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4468,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1167,(R (R Z5535 u90 90) u106 106),Z1167,Z1167⟩,⟨(R u76 Z2287 76),(R Z6420 u101 101),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3260 127),(R (R Z7590 u98 98) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u70 Z390 70),Z4722,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1392,(R Z5737 u106 106),Z1392,Z1392⟩,⟨(R u113 Z2535 113),(R Z6568 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3557,Z7790,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z659 79),Z4903,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1541,Z5864,Z1541,Z1541⟩,⟨(R u63 Z2814 63),Z6877,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3764⟩,⟨⟨(R Z888 u20 20),Z5352,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z2025 u101 101) u104 104),Z6198,(R (R Z2025 u101 101) u104 104),(R (R Z2025 u101 101) u104 104)⟩,⟨Z3087,(R Z7231 u104 104),Z3087,Z3087⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4542,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1197 24),(R (R Z5569 u90 90) u106 106),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2354,(R Z6456 u98 98),Z2354,Z2354⟩,⟨(R u127 Z3292 127),(R Z7651 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4799 u90 90),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u84 Z1438 84),(R (R Z5767 u36 36) u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6611 u101 101),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3614,(R Z7845 u110 110),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5117 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5999 u101 101),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u118 Z2886 118),Z7095,(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3864⟩,⟨⟨(R u84 Z999 84),(R (R Z5380 u36 36) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2108,Z6223,Z2108,Z2108⟩,⟨Z3121,(R Z7256 u98 98),Z3121,Z3121⟩,Z4270⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4621 u106 106),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1290,(R (R Z5615 u36 36) u100 100),Z1290,Z1290⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6504 u101 101),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3352,(R Z7712 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z557 79),Z4834,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1496,(R (R Z5784 u36 36) u100 100),Z1496,Z1496⟩,⟨Z2647,(R Z6652 u104 104),Z2647,Z2647⟩,Z3649⟩,⟨⟨(R u79 Z754 79),(R Z5174 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6122,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2958 113),(R (R Z7133 u98 98) u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z3994 u90 90)⟩,⟨⟨Z1025,(R Z5419 u90 90),Z1025,Z1025⟩,⟨Z2146,(R Z6268 u104 104),Z2146,Z2146⟩,⟨(R u127 Z3166 127),(R Z7336 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4330 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4352,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1053,(R Z5436 u106 106),Z1053,Z1053⟩,⟨Z2151,(R Z6278 u110 110),Z2151,Z2151⟩,⟨Z3200,(R Z7356 u98 98),Z3200,Z3200⟩⟩,⟨⟨(R u70 Z281 70),Z4636,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1295,(R (R Z5653 u36 36) u100 100),Z1295,Z1295⟩,⟨Z2476,Z6512,Z2476,Z2476⟩,⟨Z3418,Z7722,Z3418,Z3418⟩⟩,⟨⟨(R u76 Z600 76),Z4851,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1502,(R Z5817 u106 106),Z1502,Z1502⟩,⟨(R u84 Z2682 84),Z6663,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3666⟩,⟨⟨(R u15 Z761 15),Z5183,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1786 u36 36),(R Z6132 u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2984,(R Z7159 u110 110),Z2984,Z2984⟩,(R (R Z4010 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4424,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u118 Z1111 118),Z5503,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2241,(R Z6334 u110 110),Z2241,Z2241⟩,⟨(R u127 Z3249 127),Z7482,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4684,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1343,(R (R Z5713 u36 36) u100 100),Z1343,Z1343⟩,⟨(R u49 Z2524 49),(R Z6550 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3496,(R (R Z7753 u98 98) u104 104),Z3496,Z3496⟩⟩,⟨⟨Z618,(R Z4885 u106 106),Z618,Z618⟩,⟨Z1518,(R Z5848 u106 106),Z1518,Z1518⟩,⟨(R u118 Z2788 118),Z6749,(R u118 Z2788 118),(R u118 Z2788 118)⟩,Z3729⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5329 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1894 u38 38),Z6170,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3049 127),Z7197,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4136 u90 90)⟩⟩,⟨⟨⟨Z88,Z4490,Z88,Z88⟩,⟨(R Z1177 u88 88),(R (R (R Z5543 u36 36) u90 90) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2304,Z6430,Z2304,Z2304⟩,⟨(R u63 Z3265 63),Z7618,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4758 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1401,Z5746,Z1401,Z1401⟩,⟨Z2541,Z6580,Z2541,Z2541⟩,⟨Z3575,(R Z7811 u101 101),Z3575,Z3575⟩⟩,⟨⟨Z694,(R Z5081 u106 106),Z694,Z694⟩,⟨(R Z1549 u90 90),Z5962,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u127 Z2840 127),(R Z7043 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3793⟩,⟨⟨Z917,(R Z5366 u106 106),Z917,Z917⟩,⟨Z2040,(R Z6206 u104 104),Z2040,Z2040⟩,⟨Z3096,(R Z7240 u101 101),Z3096,Z3096⟩,Z4182⟩⟩,⟨⟨⟨Z141,(R (R (R Z4564 u36 36) u100 100) u106 106),Z141,Z141⟩,⟨Z1259,(R Z5580 u90 90),Z1259,Z1259⟩,⟨Z2364,Z6474,Z2364,Z2364⟩,⟨(R u127 Z3297 127),Z7681,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4810,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1464,(R (R (R Z5772 u36 36) u100 100) u106 106),Z1464,Z1464⟩,⟨(R u49 Z2598 49),(R Z6620 u101 101),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3619⟩,⟨⟨(R u79 Z743 79),(R Z5141 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1654 u88 88),Z6018,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2921 49),Z7104,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3875⟩,⟨⟨(R u84 Z1010 84),(R Z5399 u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z2133 u106 106),Z6242,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3128 63),(R Z7277 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4368,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1071,(R Z5457 u106 106),Z1071,Z1071⟩,⟨Z2155,Z6291,Z2155,Z2155⟩,⟨(R u118 Z3212 118),Z7423,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),(R Z4650 u106 106),(R u102 (R u70 Z288 70) 102),(R u102 (R u70 Z288 70) 102)⟩,⟨Z1299,(R (R (R Z5665 u36 36) u100 100) u106 106),Z1299,Z1299⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6534 u98 98),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3454,Z7731,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z605 76),Z4856,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1506,Z5824,Z1506,Z1506⟩,⟨(R u84 Z2691 84),(R Z6674 u110 110),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3690⟩,⟨⟨(R u15 Z768 15),(R Z5313 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1791,(R Z6143 u104 104),Z1791,Z1791⟩,⟨Z3002,(R Z7169 u110 110),Z3002,Z3002⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4440,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u118 (R u70 Z1121 70) 118),(R (R (R Z5511 u36 36) u90 90) u100 100),(R u118 (R u70 Z1121 70) 118),(R u118 (R u70 Z1121 70) 118)⟩,⟨Z2248,Z6406,Z2248,Z2248⟩,⟨(R u127 Z3253 127),(R Z7571 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4696,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,(R Z5725 u106 106),Z1364,Z1364⟩,⟨(R u113 Z2528 113),(R (R Z6555 u98 98) u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3505,(R (R Z7759 u98 98) u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z645 79),Z4890,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1528,(R Z5852 u106 106),Z1528,Z1528⟩,⟨(R u118 Z2794 118),Z6782,(R u118 Z2794 118),(R u118 Z2794 118)⟩,Z3746⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5336 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1978,Z6184,Z1978,Z1978⟩,⟨(R u127 Z3057 127),Z7215,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4510,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1184 24),(R (R (R Z5549 u36 36) u90 90) u100 100),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R (R Z2342 u101 101) u110 110),Z6438,(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,⟨(R u63 Z3269 63),Z7631,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4788,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1425 84),Z5751,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u49 Z2549 49),Z6591,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3589,(R Z7824 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u70 Z705 70),Z5087,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5982,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2849 127),(R Z7049 u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3830⟩,⟨⟨(R u84 Z948 84),Z5372,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6212,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3109,Z7245,Z3109,Z3109⟩,Z4256⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),(R (R Z4572 u36 36) u100 100),(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1280,(R (R Z5598 u36 36) u100 100),Z1280,Z1280⟩,⟨(R Z2373 u38 38),Z6490,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3317,(R (R Z7693 u98 98) u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1470,(R (R Z5776 u36 36) u100 100),Z1470,Z1470⟩,⟨(R u113 Z2623 113),(R Z6632 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3635⟩,⟨⟨(R u79 Z747 79),(R (R Z5155 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6102,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2943 113),(R Z7111 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3880⟩,⟨⟨(R (R u84 Z1017 84) u88 88),Z5408,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2138,Z6250,Z2138,Z2138⟩,⟨(R u127 Z3152 127),Z7286,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,Z5463,Z1076,Z1076⟩,⟨Z2214,Z6306,Z2214,Z2214⟩,⟨(R Z3226 u110 110),(R Z7434 u98 98),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u70 Z294 70),(R Z4658 u106 106),(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1303,(R (R Z5671 u36 36) u100 100),Z1303,Z1303⟩,⟨(R u49 Z2509 49),(R (R Z6539 u98 98) u101 101),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3463,(R (R (R Z7741 u98 98) u101 101) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u76 Z609 76),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1510,Z5833,Z1510,Z1510⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6690 u110 110),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3697⟩,⟨⟨(R u79 Z788 79),(R (R Z5317 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1814 u100 100),Z6150,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7183,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z4036⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4458,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1133 24),(R (R Z5525 u90 90) u106 106),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6412 u98 98),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u127 Z3257 127),(R Z7581 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z349,Z4712,Z349,Z349⟩,⟨Z1388,(R Z5734 u106 106),Z1388,Z1388⟩,⟨(R u113 Z2532 113),(R Z6560 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3531,(R Z7767 u98 98),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z656 79),Z4900,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1535,Z5858,Z1535,Z1535⟩,⟨(R u118 (R u102 Z2799 102) 118),Z6836,(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩,Z3760⟩,⟨⟨(R Z885 u20 20),(R (R Z5342 u36 36) u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2002,(R Z6194 u98 98),Z2002,Z2002⟩,⟨Z3071,Z7224,Z3071,Z3071⟩,(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4528 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1191 24),(R (R Z5566 u90 90) u106 106),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2349,Z6450,Z2349,Z2349⟩,⟨(R u63 Z3273 63),Z7642,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z455,Z4796,Z455,Z455⟩,⟨(R u84 Z1429 84),(R (R Z5764 u36 36) u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2569 113),(R (R Z6604 u101 101) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3596,Z7836,Z3596,Z3596⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z5108 u90 90) u106 106),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5992 u98 98),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2859,Z7062,Z2859,Z2859⟩,Z3860⟩,⟨⟨(R u84 Z952 84),(R (R Z5377 u36 36) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2104,(R Z6219 u110 110),Z2104,Z2104⟩,⟨Z3114,(R Z7252 u98 98),Z3114,Z3114⟩,Z4264⟩⟩,⟨⟨⟨Z194,(R (R Z4580 u36 36) u100 100),Z194,Z194⟩,⟨(R Z1286 u90 90),(R (R (R Z5610 u36 36) u100 100) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6500,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3326,Z7702,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z550 79),(R Z4823 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1482,(R (R Z5781 u36 36) u100 100),Z1482,Z1482⟩,⟨(R u113 Z2635 113),(R Z6642 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3642⟩,⟨⟨(R u79 Z751 79),Z5168,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6110,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2953 113),(R (R Z7130 u98 98) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3886⟩,⟨⟨(R (R u84 Z1021 84) u88 88),Z5415,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2143,Z6260,Z2143,Z2143⟩,⟨(R u127 Z3163 127),Z7321,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4410 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1087 24),(R (R Z5470 u36 36) u100 100),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2236,(R Z6323 u104 104),Z2236,Z2236⟩,⟨(R u63 Z3239 63),(R Z7440 u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4672 u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1307,(R (R Z5709 u36 36) u100 100),Z1307,Z1307⟩,⟨(R u49 Z2515 49),(R (R Z6544 u98 98) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3489,(R (R Z7748 u98 98) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z614 76),(R (R Z4865 u36 36) u100 100),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1514,(R Z5843 u106 106),Z1514,Z1514⟩,⟨(R u113 Z2744 113),(R Z6698 u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3722⟩,⟨⟨(R u79 Z792 79),Z5325,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1887,Z6159,Z1887,Z1887⟩,⟨(R u63 Z3024 63),Z7193,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4470,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1168,(R Z5537 u90 90),Z1168,Z1168⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z6422 u104 104),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3261 127),(R Z7592 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4724,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1393,Z5738,Z1393,Z1393⟩,⟨(R u113 Z2536 113),(R Z6571 u101 101),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3559,(R Z7793 u110 110),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z660 79),(R Z5074 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1542,Z5865,Z1542,Z1542⟩,⟨(R u63 Z2815 63),Z7037,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3765⟩,⟨⟨Z889,(R (R Z5353 u36 36) u100 100),Z889,Z889⟩,⟨(R (R Z2027 u101 101) u104 104),Z6200,(R (R Z2027 u101 101) u104 104),(R (R Z2027 u101 101) u104 104)⟩,⟨Z3088,Z7233,Z3088,Z3088⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4546,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1198 24),(R (R Z5571 u90 90) u106 106),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2355,Z6460,Z2355,Z2355⟩,⟨(R u127 Z3293 127),(R Z7662 u101 101),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4802,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u76 Z1439 76),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2576 113),(R (R Z6615 u101 101) u110 110),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3615⟩,⟨⟨(R u15 Z731 15),(R Z5120 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1606,(R Z6003 u104 104),Z1606,Z1606⟩,⟨(R u118 Z2896 118),Z7096,(R u118 Z2896 118),(R u118 Z2896 118)⟩,Z3866⟩,⟨⟨(R u84 Z1000 84),(R (R Z5381 u36 36) u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2121,Z6230,Z2121,Z2121⟩,⟨Z3122,(R Z7258 u104 104),Z3122,Z3122⟩,Z4272⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4624 u106 106),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1291,(R (R Z5616 u36 36) u100 100),Z1291,Z1291⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6506 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3353,(R Z7713 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4839 u36 36) u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1497,(R (R Z5785 u36 36) u100 100),Z1497,Z1497⟩,⟨(R (R Z2670 u20 20) u36 36),Z6654,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3651⟩,⟨⟨(R u79 Z755 79),(R Z5175 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6126,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2965,(R Z7136 u98 98),Z2965,Z2965⟩,Z3998⟩,⟨⟨Z1046,(R Z5420 u90 90),Z1046,Z1046⟩,⟨Z2147,Z6270,Z2147,Z2147⟩,⟨Z3177,(R Z7346 u104 104),Z3177,Z3177⟩,(R (R Z4332 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4356,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1063,(R (R Z5444 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2152,(R Z6280 u110 110),Z2152,Z2152⟩,⟨(R Z3201 u54 54),(R Z7361 u98 98),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z4638,(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨Z1296,(R Z5656 u106 106),Z1296,Z1296⟩,⟨Z2477,Z6514,Z2477,Z2477⟩,⟨Z3420,(R Z7723 u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u76 Z602 76),(R Z4852 u106 106),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1503,(R Z5818 u106 106),Z1503,Z1503⟩,⟨Z2684,Z6664,Z2684,Z2684⟩,Z3668⟩,⟨⟨(R u15 Z762 15),Z5186,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1787 u36 36),Z6136,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2989,Z7162,Z2989,Z2989⟩,(R (R Z4012 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4426,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u118 (R u70 Z1112 70) 118),Z5506,(R u118 (R u70 Z1112 70) 118),(R u118 (R u70 Z1112 70) 118)⟩,⟨Z2242,(R Z6336 u110 110),Z2242,Z2242⟩,⟨(R u127 Z3250 127),(R Z7485 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4690,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1355,(R (R Z5714 u36 36) u100 100),Z1355,Z1355⟩,⟨(R u113 Z2525 113),(R Z6551 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3498,(R Z7754 u98 98),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z621 15),(R Z4886 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1519,(R Z5849 u106 106),Z1519,Z1519⟩,⟨(R u118 Z2790 118),Z6753,(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5330 u36 36) u90 90) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),Z6172,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3050 127),(R Z7198 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4140⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4496,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1179 u88 88),(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2312,Z6432,Z2312,Z2312⟩,⟨(R u63 Z3266 63),(R Z7623 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4784,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,Z5747,Z1407,Z1407⟩,⟨(R u49 Z2543 49),Z6584,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3578,(R (R Z7814 u101 101) u110 110),Z3578,Z3578⟩⟩,⟨⟨(R Z695 u6 6),Z5083,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1550,Z5966,Z1550,Z1550⟩,⟨(R u127 Z2841 127),(R Z7046 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3794⟩,⟨⟨(R Z939 u20 20),Z5369,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2050,(R Z6207 u104 104),Z2050,Z2050⟩,⟨Z3099,(R Z7241 u104 104),Z3099,Z3099⟩,Z4184⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4565 u36 36) u100 100),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1260,(R Z5583 u90 90),Z1260,Z1260⟩,⟨Z2367,Z6476,Z2367,Z2367⟩,⟨(R u127 Z3298 127),(R Z7688 u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4811,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1465,(R (R (R Z5773 u36 36) u100 100) u106 106),Z1465,Z1465⟩,⟨(R u49 Z2610 49),(R Z6627 u101 101),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3620⟩,⟨⟨(R u79 Z744 79),(R (R Z5152 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1655,Z6019,Z1655,Z1655⟩,⟨(R u49 Z2926 49),Z7106,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3876⟩,⟨⟨(R u84 Z1011 84),(R Z5400 u106 106),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z2134 u106 106),Z6244,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3136 63),Z7278,(R u63 Z3136 63),(R u63 Z3136 63)⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4374 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1072,Z5460,Z1072,Z1072⟩,⟨Z2156,Z6292,Z2156,Z2156⟩,⟨(R u118 Z3214 118),(R Z7427 u104 104),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),(R Z4652 u106 106),(R u102 (R u70 Z289 70) 102),(R u102 (R u70 Z289 70) 102)⟩,⟨Z1300,(R (R Z5668 u36 36) u100 100),Z1300,Z1300⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z6535 u98 98),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3456,(R (R Z7734 u98 98) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z606 76),Z4857,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1507,Z5826,Z1507,Z1507⟩,⟨(R Z2694 u100 100),(R Z6676 u110 110),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3691⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5314,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1808,(R Z6144 u104 104),Z1808,Z1808⟩,⟨(R Z3012 u106 106),Z7171,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4444 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u118 (R u70 Z1122 70) 118),(R (R Z5514 u90 90) u106 106),(R u118 (R u70 Z1122 70) 118),(R u118 (R u70 Z1122 70) 118)⟩,⟨Z2254,Z6407,Z2254,Z2254⟩,⟨(R u127 Z3254 127),Z7573,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4700,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1367,Z5727,Z1367,Z1367⟩,⟨(R u113 Z2529 113),(R (R Z6556 u98 98) u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3517,(R Z7760 u98 98),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z646 79),Z4894,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1529,Z5853,Z1529,Z1529⟩,⟨(R u118 (R u102 Z2795 102) 118),Z6813,(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5337 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1980,Z6186,Z1980,Z1980⟩,⟨(R u127 Z3061 127),Z7216,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4150 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4512,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1185 24),(R (R (R Z5550 u36 36) u90 90) u100 100),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R (R Z2343 u101 101) u110 110),Z6440,(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,⟨(R u63 Z3270 63),(R Z7636 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4789 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1426 76),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2550 49),Z6598,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3591,(R Z7826 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z5092 u36 36) u100 100),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5986,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2850 127),Z7050,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3847⟩,⟨⟨(R u84 Z949 84),(R (R Z5374 u36 36) u100 100),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2055 u36 36),Z6214,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3111,Z7247,Z3111,Z3111⟩,(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),(R (R Z4574 u36 36) u100 100),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R Z1282 u90 90),(R Z5601 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2401,Z6492,Z2401,Z2401⟩,⟨Z3318,(R Z7696 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4819 u90 90) u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1471,(R (R Z5777 u36 36) u100 100),Z1471,Z1471⟩,⟨(R u113 Z2624 113),(R Z6635 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3637⟩,⟨⟨(R u79 Z748 79),(R (R Z5156 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6104,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2946 113),Z7117,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3881⟩,⟨⟨(R (R u84 Z1018 84) u88 88),Z5411,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z2139,Z6252,Z2139,Z2139⟩,⟨(R u127 Z3153 127),(R Z7289 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4396 u90 90) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1077 24),(R (R Z5465 u36 36) u100 100),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2217,(R Z6310 u98 98),Z2217,Z2217⟩,⟨(R u63 Z3235 63),Z7435,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z300,(R Z4660 u106 106),Z300,Z300⟩,⟨Z1304,(R Z5688 u106 106),Z1304,Z1304⟩,⟨(R u49 Z2510 49),(R (R Z6540 u98 98) u101 101),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3465,(R (R Z7743 u98 98) u101 101),Z3465,Z3465⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4862 u36 36) u100 100),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1511,(R Z5838 u106 106),Z1511,Z1511⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6691 u110 110),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3703⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5320 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1815 u100 100),(R Z6154 u110 110),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7190,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4460,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1135 24),(R Z5531 u90 90),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u76 Z2275 76),Z6414,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3258 127),(R Z7584 u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z353,Z4716,Z353,Z353⟩,⟨Z1389,(R Z5735 u106 106),Z1389,Z1389⟩,⟨(R u113 Z2533 113),(R Z6566 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3553,(R Z7783 u110 110),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z657 79),Z4901,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1536,Z5859,Z1536,Z1536⟩,⟨(R u118 Z2801 118),Z6838,(R u118 Z2801 118),(R u118 Z2801 118)⟩,Z3762⟩,⟨⟨(R Z886 u20 20),(R Z5345 u106 106),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z2022,(R Z6195 u98 98),Z2022,Z2022⟩,⟨Z3085,Z7226,Z3085,Z3085⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4534,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1192 24),(R (R Z5567 u90 90) u106 106),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2351,Z6452,Z2351,Z2351⟩,⟨(R u63 Z3274 63),(R (R Z7645 u98 98) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z459,Z4797,Z459,Z459⟩,⟨(R u76 Z1430 76),(R (R Z5765 u36 36) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2571 113),(R Z6607 u101 101),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3602,(R Z7839 u110 110),Z3602,Z3602⟩⟩,⟨⟨(R u15 Z726 15),(R Z5110 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5994,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u24 Z2866 24),Z7067,(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3861⟩,⟨⟨Z969,(R (R Z5378 u36 36) u100 100),Z969,Z969⟩,⟨Z2105,(R Z6220 u110 110),Z2105,Z2105⟩,⟨Z3119,(R (R Z7253 u98 98) u110 110),Z3119,Z3119⟩,Z4266⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4584 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1287,(R (R Z5613 u36 36) u100 100),Z1287,Z1287⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6502 u101 101),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3327,(R Z7707 u101 101),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z551 79),(R Z4825 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1494,(R (R Z5782 u36 36) u100 100),Z1494,Z1494⟩,⟨(R u113 Z2636 113),(R Z6643 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3644⟩,⟨⟨(R u79 Z752 79),(R Z5172 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6118,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2955 113),(R Z7131 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3978⟩,⟨⟨(R (R u84 Z1022 84) u88 88),Z5416,(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨Z2144,(R Z6264 u101 101),Z2144,Z2144⟩,⟨(R u127 Z3164 127),(R Z7325 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4412 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1101 u6 6) u54 54),(R (R Z5472 u36 36) u100 100),(R (R Z1101 u6 6) u54 54),(R (R Z1101 u6 6) u54 54)⟩,⟨Z2237,Z6328,Z2237,Z2237⟩,⟨(R u63 Z3240 63),Z7441,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4676,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1308,(R (R (R Z5710 u36 36) u100 100) u106 106),Z1308,Z1308⟩,⟨(R u49 Z2516 49),(R Z6546 u98 98),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3491,(R (R Z7749 u98 98) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4866 u36 36) u100 100),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1515,(R Z5844 u106 106),Z1515,Z1515⟩,⟨(R u118 Z2781 118),(R Z6700 u110 110),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3725⟩,⟨⟨(R u79 Z793 79),Z5326,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1891,Z6160,Z1891,Z1891⟩,⟨(R u63 Z3025 63),(R Z7194 u101 101),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4126⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4474 u36 36) u100 100),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1171,(R Z5538 u90 90),Z1171,Z1171⟩,⟨Z2295,(R Z6423 u104 104),Z2295,Z2295⟩,⟨(R u127 Z3262 127),(R Z7596 u98 98),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z406,Z4726,Z406,Z406⟩,⟨Z1394,Z5739,Z1394,Z1394⟩,⟨(R u113 Z2537 113),(R Z6572 u101 101),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3560,(R (R Z7802 u101 101) u104 104),Z3560,Z3560⟩⟩,⟨⟨Z671,Z5076,Z671,Z671⟩,⟨Z1546,Z5872,Z1546,Z1546⟩,⟨(R u63 Z2826 63),Z7040,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3767⟩,⟨⟨(R u84 Z902 84),(R Z5356 u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z2028 u104 104),(R Z6202 u101 101),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3091,Z7237,Z3091,Z3091⟩,Z4174⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4550,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1202 24),(R Z5573 u90 90),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2358,(R Z6466 u104 104),Z2358,Z2358⟩,⟨(R u127 Z3294 127),(R Z7668 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4803 u36 36) u100 100),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R (R Z5769 u36 36) u100 100) u106 106),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2594,(R (R Z6616 u101 101) u110 110),Z2594,Z2594⟩,Z3616⟩,⟨⟨(R u15 Z734 15),(R (R Z5128 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u24 Z1617 24),Z6008,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7097 u98 98),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3868⟩,⟨⟨(R u84 Z1004 84),Z5392,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2125,Z6231,Z2125,Z2125⟩,⟨Z3123,(R Z7267 u101 101),Z3123,Z3123⟩,(R (R Z4274 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4628,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1292,(R Z5633 u106 106),Z1292,Z1292⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6507 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3357,(R (R Z7714 u104 104) u110 110),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z594 76),(R Z4842 u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1499,(R (R Z5786 u36 36) u100 100),Z1499,Z1499⟩,⟨(R (R Z2671 u20 20) u36 36),Z6656,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3661⟩,⟨⟨(R u79 Z757 79),(R Z5176 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1736 u36 36),Z6127,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2977,Z7140,Z2977,Z2977⟩,Z4000⟩,⟨⟨Z1048,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1048,Z1048⟩,⟨Z2148,Z6272,Z2148,Z2148⟩,⟨Z3196,(R Z7349 u110 110),Z3196,Z3196⟩,Z4340⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22530 ok22530)
