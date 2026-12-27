import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s35015 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293453) (lf 7748542315054057996300) (lf 155653)) (node (lf 1564827) (lf 10939433004) (lf 1044936275599753272) (lf 1564827)) (node (lf 1581217) (lf 9150395794262824747036) (lf 1581217) (lf 1581217)) (node (lf 66527500754985) (lf 666609717040283660) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2751668233) (lf 3211577) (lf 7748515297854340235284) (lf 2751668233)) (node (lf 32438747504683) (lf 131952334995532) (lf 1062964968028831826) (lf 32438747504683)) (node (lf 42336231399437) (lf 1116994970222805032) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132323242088) (lf 108858027212870) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013723795) (lf 3440987) (lf 7305793448880598712356) (lf 12013723795)) (node (lf 29140480991253) (lf 864790088797028368) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 138546787287084) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 6272640657369000624136) (lf 7986667575) (lf 7986667575))) (node (node (lf 6789122479188201341064) (lf 13086851088) (lf 8560172049193664806954) (lf 6789122479188201341064)) (node (lf 66524816023593) (lf 7084360455804573614104) (lf 66524816023593) (lf 66524816023593)) (node (lf 2105565) (lf 927847081589702720) (lf 2105565) (lf 2105565)) (node (lf 141304224719085) (lf 6789068428839538032652) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335435) (lf 3490073) (lf 8707854071681992327180) (lf 1335435)) (node (lf 1335331) (lf 95668450983982) (lf 909834882774548548) (lf 1335331)) (node (lf 13222035588) (lf 1116978477548535836) (lf 13222035588) (lf 13222035588)) (node (lf 7315742795) (lf 765693306889125908) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476787339) (lf 3227973) (lf 8117513229723985657876) (lf 11476787339)) (node (lf 59926403964941) (lf 138551552344148) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893198023) (lf 117653516222504) (lf 13893198023) (lf 13893198023)) (node (lf 1974509) (lf 129749620613208) (lf 1974509) (lf 1974509))) (node (node (lf 83418980840616371656237060) (lf 3244397) (lf 945846087607533604) (lf 83418980840616371656237060)) (node (lf 134702322573461) (lf 117653516156944) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106603545) (lf 963865983540953134) (lf 48934106603545) (lf 48934106603545)) (node (lf 66527500640313) (lf 7748434226463977652232) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111115) (lf 107212584943640) (lf 8707691962986127622194) (lf 14698111115)) (node (lf 1116998273120780468) (lf 8855301930079440338968) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1925351) (lf 9298239982621621616704) (lf 1925351) (lf 1925351)) (node (lf 1007711) (lf 7453223273088327909388) (lf 1007711) (lf 1007711)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 6789149498030877360148) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 981891933230809140) (lf 9003002007648207601732) (lf 88255274414891845003001860)) (node (lf 8486466157489704943750) (lf 113254932512808) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930605) (lf 90166329540644) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9463480452) (lf 3195211) (lf 7305658340891777351716) (lf 9463480452)) (node (lf 131403384938639) (lf 83567984181264) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438020456222074355730) (lf 1080959575597105196) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880243) (lf 630578720528236552) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838675991) (lf 3408249) (lf 7231952430489609371686) (lf 5838675991)) (node (lf 93696104730989123407757334) (lf 6715317487938654404632) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 8855301945472603127860) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315284664) (lf 8560172030501967134728) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537361549) (lf 107212853313564) (lf 8560199075189475590194) (lf 10537361549)) (node (lf 138001260109979) (lf 9150666008041444212760) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693637) (lf 1117012562409111628) (lf 7315693637) (lf 7315693637)) (node (lf 1153058960071049406) (lf 8560054939110678544396) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 4765048839) (lf 3457325) (lf 7748434233061047418900) (lf 4765048839)) (node (lf 1035923583015338118) (lf 1135014320964337722) (lf 9003056051943247773766) (lf 1035923583015338118)) (node (lf 50032947060747) (lf 927840484519739432) (lf 50032947060747) (lf 50032947060747)) (node (lf 7584211023) (lf 1098983324385181746) (lf 7584211023) (lf 7584211023))) (node (node (lf 927837190347636870) (lf 3195219) (lf 6789203550022498926628) (lf 927837190347636870)) (node (lf 63225878470707) (lf 117653515862032) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995624981) (lf 102260219002924) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676543674628493180980) (lf 8559955857719852957704) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 48929945329673) (lf 3383707) (lf 9002956955159259398182) (lf 48929945329673)) (node (lf 31339772813353) (lf 783709901133545496) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398229021) (lf 9298276004821570879540) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846119099) (lf 8707809033486695284744) (lf 16846119099) (lf 16846119099))) (node (node (lf 270351) (lf 113260637044776) (lf 882806687940509752) (lf 270351)) (node (lf 138550948823196) (lf 864776894657429532) (lf 138550948823196) (lf 138550948823196)) (node (lf 1892455) (lf 630578720997998600) (lf 1892455) (lf 1892455)) (node (lf 17248952513) (lf 9002839847275296391180) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 548883) (lf 3440913) (lf 8707773006888699510796) (lf 548883)) (node (lf 2214830105) (lf 119857706909740) (lf 9003002001051137835064) (lf 2214830105)) (node (lf 565315) (lf 9150404801462079504412) (lf 565315) (lf 565315)) (node (lf 8121032745) (lf 882782499154460684) (lf 8121032745) (lf 8121032745))) (node (node (lf 83572078723204) (lf 3440955) (lf 8707745989688981749780) (lf 83572078723204)) (node (lf 90068884478223274941366282) (lf 113262784577614) (lf 8707908153360427843666) (lf 90068884478223274941366282)) (node (lf 59929625468997) (lf 1080969471201902632) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657395039200723048) (lf 1098987168514957382) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14161436819) (lf 3244381) (lf 8560172045895129923620) (lf 14161436819)) (node (lf 64325255864357) (lf 1116991671687872528) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215052822) (lf 1080983764853276716) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130743) (lf 747672310840082440) (lf 16712130743) (lf 16712130743))) (node (node (lf 828750302635278472) (lf 119857706909712) (lf 9002902914162754109482) (lf 828750302635278472)) (node (lf 94300641436780481642561560) (lf 8855247886883911794712) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 843877) (lf 1080969471202000960) (lf 843877) (lf 843877)) (node (lf 17249050845) (lf 7748299120674179547148) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 7158066364012550996100) (lf 3440925) (lf 6125057704176870785044) (lf 7158066364012550996100)) (node (lf 417827) (lf 107214061338670) (lf 9002920942854914785348) (lf 417827)) (node (lf 1630279) (lf 1080949679992766492) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 909808494965243924) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 3162439) (lf 990873288056700948) (lf 13624500363)) (node (lf 1351139264859242508) (lf 1135024766928781398) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 13893165199) (lf 138546787287080) (lf 13893165199) (lf 13893165199)) (node (lf 2105585) (lf 1062977062656868447) (lf 2105585) (lf 2105585))) (node (node (lf 86321931657349) (lf 3375473) (lf 1062939679261392932) (lf 86321931657349)) (node (lf 134702591025317) (lf 138546787221520) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901717) (lf 1135002771931168814) (lf 8120901717) (lf 8120901717)) (node (lf 113643491687329514818043960) (lf 9002812823478508863496) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 15944730714125) (lf 89620666974236) (lf 7748515314347014651954) (lf 15944730714125)) (node (lf 1116998273120764056) (lf 981868287690899480) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1990891) (lf 1117005965339246668) (lf 1990891) (lf 1990891)) (node (lf 909375) (lf 9002749775282748817420) (lf 909375) (lf 909375)))) (node (node (node (lf 10000375941) (lf 3309863) (lf 747678907909849108) (lf 10000375941)) (node (lf 125355399856260) (lf 837769597188259894) (lf 7748542346939895201862) (lf 125355399856260)) (node (lf 7047159879) (lf 131948911886376) (lf 7047159879) (lf 7047159879)) (node (lf 110016824868412175078228012) (lf 1062939679261450276) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1171471) (lf 3342667) (lf 8117315080136474017828) (lf 1171471)) (node (lf 16107700398) (lf 85764859985936) (lf 16107700398) (lf 16107700398)) (node (lf 133605361344659) (lf 98961147199532) (lf 133605361344659) (lf 133605361344659)) (node (lf 2007157) (lf 9002641686692668473352) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 3506553) (lf 9002839861568947552294) (lf 10268893319)) (node (lf 101717107859607) (lf 8855139800492854706200) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855819) (lf 1080962874132234292) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 7748524298456525225992) (lf 2056315) (lf 2056315))) (node (node (lf 10805813397) (lf 1080953531236483100) (lf 9002956961756329164850) (lf 10805813397)) (node (lf 12953542813) (lf 864776894657396764) (lf 12953542813) (lf 12953542813)) (node (lf 6778560549) (lf 1135043453861691468) (lf 6778560549) (lf 6778560549)) (node (lf 8658067521) (lf 7231925394598193938444) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355786375) (lf 3457327) (lf 9002812830075578630164) (lf 13355786375)) (node (lf 22542605918217) (lf 927848738507571264) (lf 8560235117180634153034) (lf 22542605918217)) (node (lf 99740291233316286277107722) (lf 1080962874132037672) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194343) (lf 105015709204536) (lf 16175194343) (lf 16175194343))) (node (node (lf 1224996691971784716) (lf 3342675) (lf 7748434241857140441124) (lf 1224996691971784716)) (node (lf 100617462112403) (lf 98959536521232) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133264076869) (lf 1080969471201902636) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104933028069) (lf 6272631650169745866760) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 84628054144109948558278664) (lf 131952334995523) (lf 8707908129171172032550) (lf 84628054144109948558278664)) (node (lf 35737953558553) (lf 83567984345112) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718556701) (lf 8855301946572114755638) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366109) (lf 1062924286098604040) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778267) (lf 138551552344104) (lf 9002893914660080746552) (lf 778267)) (node (lf 516151) (lf 963856087935975452) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 765686709819359240) (lf 6912794663) (lf 6912794663)) (node (lf 3195139) (lf 882782498684698636) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 8560235083095773691916) (lf 1204357)) (node (lf 4362346521) (lf 136350381572140) (lf 7453376426261984362564) (lf 4362346521)) (node (lf 1614019) (lf 7896071240443822080028) (lf 1614019) (lf 1614019)) (node (lf 1117024664621465828) (lf 945832893937762316) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 2885787659) (lf 3375425) (lf 8560181044298291658772) (lf 2885787659)) (node (lf 129205167055019) (lf 1080977173353726030) (lf 1098999263142838360) (lf 129205167055019)) (node (lf 12249124504285601153092) (lf 117653516156968) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175194349) (lf 1044946177043005514) (lf 16175194349) (lf 16175194349))) (node (node (lf 46731190542357) (lf 3318163) (lf 891802892078989348) (lf 46731190542357)) (node (lf 11363716797751741415444) (lf 1116992771199516688) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 135804116066455) (lf 810743596075876398) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 9002758780282980319240) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107144219) (lf 136350381572112) (lf 1098971775352111146) (lf 6107144219)) (node (lf 106115288719513) (lf 819738700165857304) (lf 106115288719513) (lf 106115288719513)) (node (lf 942183) (lf 981890277923520576) (lf 942183) (lf 942183)) (node (lf 16980484317) (lf 8707529812508821061644) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 7231862348601457147924) (lf 2483101701)) (node (lf 1466531) (lf 1116988376039227438) (lf 8707809066472044118084) (lf 1466531)) (node (lf 98531217821735768159698950) (lf 9150666010240467468316) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943787) (lf 1044916484390510612) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740957921293) (lf 3342663) (lf 9003001981259928535060) (lf 24740957921293)) (node (lf 11142328850567594819598) (lf 1135039060579942512) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1966286) (lf 1135026961187029032) (lf 1966286) (lf 1966286)) (node (lf 7986896947) (lf 6051162634893771505672) (lf 7986896947) (lf 7986896947))) (node (node (lf 6641530511650192507012) (lf 3482023) (lf 9003056033251550101540) (lf 6641530511650192507012)) (node (lf 16443154581) (lf 138546787287056) (lf 16443154581) (lf 16443154581)) (node (lf 12691900403601495457816) (lf 7084387492795500675124) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 136905775554745) (lf 8560117987306438590472) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127537679366701088780) (lf 783715955829489692) (lf 8707746006181656166450) (lf 85837127537679366701088780)) (node (lf 11585104751532957843482) (lf 927825091759816728) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990819) (lf 131948912214092) (lf 1990819) (lf 1990819)) (node (lf 2105583) (lf 8560036924712169029644) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221666949) (lf 3457321) (lf 6789167512429386874900) (lf 13221666949)) (node (lf 30239724216359) (lf 1135007172595253302) (lf 8560235114981610897478) (lf 30239724216359)) (node (lf 5973254153) (lf 95662612267048) (lf 5973254153) (lf 5973254153)) (node (lf 1135039063399416036) (lf 990883183862710310) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301739535) (lf 3490125) (lf 6567806592340562624548) (lf 5301739535)) (node (lf 1966272) (lf 85767544340496) (lf 1966272) (lf 1966272)) (node (lf 1089990970752647314) (lf 1080962874132037676) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867061) (lf 6567707497755597504520) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429642899) (lf 3375485) (lf 8560172046994641551398) (lf 14429642899)) (node (lf 135801968320663) (lf 819738698689347608) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126020867820241050) (lf 1080962874132299828) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8255135803) (lf 9002902895471056437256) (lf 8255135803) (lf 8255135803))) (node (node (lf 14832378013) (lf 13086588968) (lf 1098976173398622258) (lf 14832378013)) (node (lf 16980074653) (lf 981870486713860124) (lf 16980074653) (lf 16980074653)) (node (lf 15638241445) (lf 9298122896727891165262) (lf 15638241445) (lf 15638241445)) (node (lf 17249050873) (lf 9002812825677532119052) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355901063) (lf 3309875) (lf 7748461254658811691028) (lf 13355901063)) (node (lf 57727112241161) (lf 1080971125838446656) (lf 1062960569982320714) (lf 57727112241161)) (node (lf 129206509461643) (lf 100060658843688) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943791) (lf 945863680263340100) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812111379) (lf 3359063) (lf 9002812838871671652388) (lf 1812111379)) (node (lf 8929061901273753084066) (lf 113254932512784) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48933972254741) (lf 131948912148524) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298276040563618513076) (lf 7305649318299359805448) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 84628054252200188107194376) (lf 10939105296) (lf 9002812842170206535722) (lf 84628054252200188107194376)) (node (lf 66524279136281) (lf 981868287690637336) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492372788973043740) (lf 1080963973643927606) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 14020102025499227553884) (lf 9003001974662858768392) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 778255) (lf 100066497314860) (lf 909828285704781880) (lf 778255)) (node (lf 1564855) (lf 1134992876326191132) (lf 1564855) (lf 1564855)) (node (lf 15638257831) (lf 891787499385962504) (lf 15638257831) (lf 15638257831)) (node (lf 3260675) (lf 9002893890470824935436) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 1044912086343942156) (lf 1204359)) (node (lf 1319069) (lf 819750800632234030) (lf 8560181070686570725444) (lf 1319069)) (node (lf 1613893) (lf 85767544733724) (lf 1613893) (lf 1613893)) (node (lf 136355549880550) (lf 1044912086343999500) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 9597722763) (lf 3506497) (lf 8560199058696801173524) (lf 9597722763)) (node (lf 1053944578863022218) (lf 117660831105108) (lf 8707908158857985982556) (lf 1053944578863022218)) (node (lf 1695823) (lf 138546787221544) (lf 1695823) (lf 1695823)) (node (lf 16175177961) (lf 115455096979538) (lf 16175177961) (lf 16175177961))) (node (node (lf 83417800140907063963435012) (lf 3309923) (lf 909817290588504100) (lf 83417800140907063963435012)) (node (lf 12148170917) (lf 963875879145439248) (lf 12148170917) (lf 12148170917)) (node (lf 135254360244374) (lf 864786791067549742) (lf 135254360244374) (lf 135254360244374)) (node (lf 66528440393833) (lf 9002776794681489833992) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12550643867) (lf 819744752580083736) (lf 7231952437086679138354) (lf 12550643867)) (node (lf 136902151184565) (lf 837753098675372056) (lf 136902151184565) (lf 136902151184565)) (node (lf 1925349) (lf 8043744292016778559552) (lf 1925349) (lf 1925349)) (node (lf 1056879) (lf 6567779557548658819084) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630618117) (lf 3178789) (lf 738671708655091732) (lf 4630618117)) (node (lf 55528357437477) (lf 107214463926324) (lf 1062957271447437380) (lf 55528357437477)) (node (lf 1035945575865442498) (lf 100059182366760) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9224444023324234301610) (lf 882795693293994020) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000834017446539126980612) (lf 3457353) (lf 6272640672762163413028) (lf 81000834017446539126980612)) (node (lf 11745419407) (lf 83565836697616) (lf 11745419407) (lf 11745419407)) (node (lf 102158438020456222141603906) (lf 810743593928343596) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846332147) (lf 7231754255613330292744) (lf 16846332147) (lf 16846332147))) (node (node (lf 810733704834072708) (lf 3277173) (lf 8707628905994274553894) (lf 810733704834072708)) (node (lf 31339772796967) (lf 702645107438092312) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 7600923348458071916596) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641238713) (lf 7453367386077380771848) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10478164982626875768844) (lf 837759151358033948) (lf 8560181060790966075442) (lf 10478164982626875768844)) (node (lf 12550758555) (lf 1116976278525345816) (lf 12550758555) (lf 12550758555)) (node (lf 7852597349) (lf 1080981565829988428) (lf 7852597349) (lf 7852597349)) (node (lf 2056383) (lf 7231889365801174908940) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2617319431) (lf 3309867) (lf 6789203541226405904404) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 927848738104918074) (lf 1098987168514900038) (lf 88859811120682653817520134)) (node (lf 1477237858288320520) (lf 819754091852234792) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 138554573168868) (lf 990885382885965866) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 13892706443) (lf 3440975) (lf 7748398213060121411620) (lf 13892706443)) (node (lf 63225610018867) (lf 100059182333968) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327403610195) (lf 100060658843692) (lf 64327403610195) (lf 64327403610195)) (node (lf 112434676557187077582389332) (lf 7453151213295266594824) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7896026202252887867526) (lf 3473789) (lf 9002902911963730853926) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 83568521183256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398294605) (lf 9150566944242804670516) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980598971) (lf 8707773004689676255240) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832345229) (lf 105564055535656) (lf 9003074055346641010738) (lf 14832345229)) (node (lf 105565599989916) (lf 783712100156801052) (lf 105565599989916) (lf 105565599989916)) (node (lf 16443547845) (lf 1117012562409111636) (lf 16443547845) (lf 16443547845)) (node (lf 17249018097) (lf 828739303156154380) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1677795335) (lf 3408183) (lf 8707691946493453205524) (lf 1677795335)) (node (lf 57728185999369) (lf 5637767203) (lf 8707908148962381332554) (lf 57728185999369)) (node (lf 1053962173196812426) (lf 1135007169977434152) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8855513644349823500462) (lf 1062957271447494724) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10134659219) (lf 3211609) (lf 828752497295687716) (lf 10134659219)) (node (lf 1482805) (lf 136347495268368) (lf 1482805) (lf 1482805)) (node (lf 64327672045589) (lf 117653516222508) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982748852) (lf 8117306057544056471560) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 88520954912905) (lf 100066497314832) (lf 8707691958588081111082) (lf 88520954912905)) (node (lf 31339638497305) (lf 6641611576436974796824) (lf 31339638497305) (lf 31339638497305)) (node (lf 138553297944732) (lf 864793388674187322) (lf 138553297944732) (lf 138553297944732)) (node (lf 139105067245789) (lf 6051198665889813790732) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319055) (lf 10939367468) (lf 945857082723811384) (lf 1319055)) (node (lf 1441222253865320504) (lf 7084360458003596869660) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16577781927) (lf 990866691188293640) (lf 16577781927) (lf 16577781927)) (node (lf 3326211) (lf 8117459182130410602508) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90119) (lf 3326221) (lf 909804096448970764) (lf 90119)) (node (lf 1237135) (lf 13086916652) (lf 1062950674377670712) (lf 1237135)) (node (lf 2105537) (lf 9297969746852769595420) (lf 2105537) (lf 2105537)) (node (lf 8121098345) (lf 738667311078342668) (lf 8121098345) (lf 8121098345))) (node (node (lf 83572078723204) (lf 3277113) (lf 882786896731209748) (lf 83572078723204)) (node (lf 32438613270539) (lf 131954482479180) (lf 1098993765584666706) (lf 32438613270539)) (node (lf 59929625469003) (lf 105558217064488) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132323242088) (lf 990900776048754758) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161207443) (lf 3473755) (lf 7453367401470543560740) (lf 14161207443)) (node (lf 64324987412517) (lf 98961147199504) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106587207) (lf 1080981565829988396) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130803) (lf 6789149491433807593480) (lf 16712130803) (lf 16712130803))) (node (node (lf 720660063086346376) (lf 113260637044752) (lf 8707746001783609655338) (lf 720660063086346376)) (node (lf 66524816023577) (lf 810731500911099928) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810593) (lf 105558754033728) (lf 1810593) (lf 1810593)) (node (lf 141304224719069) (lf 7231790286609372577804) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597579) (lf 3522841) (lf 8707908114877520871436) (lf 1597579)) (node (lf 303139) (lf 927837191689322542) (lf 8117477227315245695044) (lf 303139)) (node (lf 125357547602052) (lf 1134992876326453276) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742763) (lf 801722103908155412) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624270987) (lf 3260741) (lf 8560235087493820203028) (lf 13624270987)) (node (lf 59926403915789) (lf 981902379597906006) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714443) (lf 119852807913512) (lf 16040714443) (lf 16040714443)) (node (lf 17248952553) (lf 134148203995224) (lf 17248952553) (lf 17248952553))) (node (node (lf 86321931657363) (lf 3260781) (lf 8560235096289913225252) (lf 86321931657363)) (node (lf 12416622757) (lf 119852807847952) (lf 12416622757) (lf 12416622757)) (node (lf 8120901719) (lf 981880382318870574) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950943320) (lf 801715506368626696) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14698373275) (lf 963859940656201752) (lf 9002839868166017318962) (lf 14698373275)) (node (lf 9150449853405433594008) (lf 9150449835259330035736) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1990887) (lf 113255335444556) (lf 1990887) (lf 1990887)) (node (lf 974959) (lf 738667310608580620) (lf 974959) (lf 974959)))) (node (node (node (lf 10000343173) (lf 3326245) (lf 7231871355800711905300) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 1080962877555081268) (lf 8707908145663846449220) (lf 88255274414894044026257412)) (node (lf 5973270597) (lf 5637505064) (lf 5973270597) (lf 5973270597)) (node (lf 62129722466349) (lf 990882084351082532) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10470137994) (lf 3244363) (lf 7453232293481722200100) (lf 10470137994)) (node (lf 8781505959233624260750) (lf 83568521052176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361377491) (lf 819754091852234796) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 8117197971152999383048) (lf 16846315731) (lf 16846315731))) (node (node (lf 3691175955) (lf 3424633) (lf 828753596807315494) (lf 3691175955)) (node (lf 101717107957927) (lf 7084252369413516525592) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139083) (lf 9150449850652492824628) (lf 138003542139083) (lf 138003542139083)) (node (lf 1121531563521933496) (lf 8707745983091911983112) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121506572230797) (lf 927848736091652124) (lf 9002920932959310135346) (lf 121506572230797)) (node (lf 138001260044443) (lf 85764860084252) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693605) (lf 1135026961187029068) (lf 7315693605) (lf 7315693605)) (node (lf 2105473) (lf 8707628891700623392780) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9597689991) (lf 3506477) (lf 801722103438393364) (lf 9597689991)) (node (lf 1035927981061849222) (lf 105564055633984) (lf 9003074066341757288518) (lf 1035927981061849222)) (node (lf 99740291233317385855918146) (lf 98961684070440) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584210991) (lf 882806686598291512) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035172900632860393480) (lf 3227987) (lf 7231925407792333471780) (lf 10035172900632860393480)) (node (lf 92487031301390908245950482) (lf 131948911853584) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158341) (lf 1080966172666970156) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187076642734132) (lf 8707529810309797806088) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 48932092846101) (lf 3408255) (lf 1044926379995103270) (lf 48932092846101)) (node (lf 31339772813337) (lf 810731499300421656) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605853) (lf 864791189114060854) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 9002956938666584981512) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778273) (lf 113262784528424) (lf 8117450199120411656248) (lf 778273)) (node (lf 138551351476380) (lf 85767007600668) (lf 138551351476380) (lf 138551351476380)) (node (lf 7449944167) (lf 666607518017028104) (lf 7449944167) (lf 7449944167)) (node (lf 2105537) (lf 7305793435686459179020) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 9002920912068589207564) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 119859854393388) (lf 8707908139066776682552) (lf 2214830097)) (node (lf 581699) (lf 837755297698627612) (lf 581699) (lf 581699)) (node (lf 108807751488355205487820840) (lf 891789696731439116) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10201669766) (lf 3473723) (lf 9002893894868871446548) (lf 10201669766)) (node (lf 90068884532266470469812234) (lf 963883583041880142) (lf 9003074072938827055186) (lf 90068884532266470469812234)) (node (lf 51132458639373) (lf 1116998268757737512) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657395039200706664) (lf 945866978798223434) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 7748434236364146507923) (lf 3277149) (lf 8707745998485074772004) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 1135006070465789968) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164807) (lf 1117024657037197356) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 8117315064743311228936) (lf 16577880279) (lf 16577880279))) (node (node (lf 828750302635262088) (lf 119859854393360) (lf 8560199070791429079082) (lf 828750302635262088)) (node (lf 106115288719541) (lf 9150395792063801491480) (lf 106115288719541) (lf 106115288719541)) (node (lf 876645) (lf 1116998268757835840) (lf 876645) (lf 876645)) (node (lf 139104664527069) (lf 666609716570521612) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1089541) (lf 3473693) (lf 6272631656766815633428) (lf 1089541)) (node (lf 1351843) (lf 963865988708352046) (lf 945863679793578052) (lf 1351843)) (node (lf 5839118407) (lf 1116978477548601372) (lf 5839118407) (lf 5839118407)) (node (lf 15906726091) (lf 945837291984273428) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 3211591) (lf 1044916484390453268) (lf 7453250302387237781643)) (node (lf 1433647) (lf 1080983768276009050) (lf 1433647) (lf 1433647)) (node (lf 16040714383) (lf 1080981565829988392) (lf 16040714383) (lf 16040714383)) (node (lf 1990771) (lf 1099005860212703327) (lf 1990771) (lf 1990771))) (node (node (lf 99516339658901) (lf 3408241) (lf 1098968476817227812) (lf 99516339658901)) (node (lf 134702591025301) (lf 981897974504865808) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973385241) (lf 7084369478396991160372) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445145505848) (lf 7231952413996934955016) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 18143888187405) (lf 107212853018652) (lf 882803389405626418) (lf 18143888187405)) (node (lf 1531963) (lf 1080947480969445400) (lf 1531963) (lf 1531963)) (node (lf 1925315) (lf 1135020364117164108) (lf 1925315) (lf 1925315)) (node (lf 115457138689183988937637950) (lf 6272640659568023879692) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11074117765) (lf 3326247) (lf 8560036929110215540756) (lf 11074117765)) (node (lf 1026919682161262724) (lf 927841589735833654) (lf 8560199086184591867974) (lf 1026919682161262724)) (node (lf 5973270537) (lf 136347495268392) (lf 5973270537) (lf 5973270537)) (node (lf 139104396091627) (lf 1098968476817285156) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140973579) (lf 3375437) (lf 8560036937906308562980) (lf 1140973579)) (node (lf 1966254) (lf 810733698323546128) (lf 1966254) (lf 1966254)) (node (lf 1089990970954113218) (lf 927840484519739436) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867123) (lf 6051198663690790535176) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282175639) (lf 3539321) (lf 7305793449980110340134) (lf 12282175639)) (node (lf 135802102669479) (lf 9150287705672744402968) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 1116991671688069172) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615723) (lf 891787498916200456) (lf 8389615723) (lf 8389615723))) (node (node (lf 121506840682645) (lf 1080971123422527516) (lf 990889780731117618) (lf 121506840682645)) (node (lf 16980123835) (lf 85767007567900) (lf 16980123835) (lf 16980123835)) (node (lf 15906709733) (lf 963883575726997582) (lf 15906709733) (lf 15906709733)) (node (lf 8658034801) (lf 7305712370893166362636) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208351879) (lf 3506479) (lf 7231952420594004721684) (lf 11208351879)) (node (lf 57727112241189) (lf 107215269298240) (lf 8707809069770579001418) (lf 57727112241189)) (node (lf 99740291233317385788735498) (lf 1116991671687872552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 1062950674377728056) (lf 16175194319) (lf 16175194319))) (node (node (lf 1224996691971784712) (lf 3391829) (lf 801730899531415588) (lf 1224996691971784712)) (node (lf 102816619585683) (lf 100059182366736) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672078421) (lf 1116998268757737516) (lf 64327672078421) (lf 64327672078421)) (node (lf 139104933028021) (lf 6567779555349635563528) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 84628054252200188107210772) (lf 89620666875920) (lf 9003056034351061729318) (lf 84628054252200188107210772)) (node (lf 66524816023607) (lf 927825091356885016) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718491165) (lf 9150449851752004452406) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792889672658419804) (lf 1098953083654438920) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 188431) (lf 95668450738220) (lf 891813887195267128) (lf 188431)) (node (lf 516143) (lf 981870486713892892) (lf 516143) (lf 516143)) (node (lf 16040927463) (lf 801715506838388744) (lf 16040927463) (lf 16040927463)) (node (lf 3219847) (lf 8117450174931155845132) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 8707809035685718540300) (lf 1335429)) (node (lf 4362346513) (lf 138549404860460) (lf 7748524331441874059332) (lf 4362346513)) (node (lf 1630403) (lf 8043645193033766928412) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465828) (lf 76972190007308) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5033271307) (lf 3408193) (lf 9002902902068126203924) (lf 5033271307)) (node (lf 837765199679471754) (lf 1117005968225271886) (lf 1062977062656868440) (lf 837765199679471754)) (node (lf 12249052438445024641036) (lf 119852807847976) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175194345) (lf 1044946171204460618) (lf 16175194345) (lf 16175194345))) (node (node (lf 46732801155093) (lf 3514795) (lf 8560181053094384680996) (lf 46732801155093)) (node (lf 12416622771) (lf 102259682131984) (lf 12416622771) (lf 12416622771)) (node (lf 135254360342726) (lf 9150395804158429397038) (lf 135254360342726) (lf 135254360342726)) (node (lf 16577650871) (lf 6789167505832317108232) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107389979) (lf 138551552344080) (lf 8707908131370195288106) (lf 6107389979)) (node (lf 136902151184567) (lf 819738700702728216) (lf 136902151184567) (lf 136902151184567)) (node (lf 942187) (lf 1080969471202066496) (lf 942187) (lf 942187)) (node (lf 9445872513900345131228) (lf 9002677717688710758412) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630585349) (lf 3408159) (lf 7305649324896429572116) (lf 4630585349)) (node (lf 1351717) (lf 1135002774548742190) (lf 9002956971651933814852) (lf 1351717)) (node (lf 127008023109831) (lf 9298275991627431346204) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 1062930883168428052) (lf 16846250187) (lf 16846250187))) (node (node (lf 42333143965709) (lf 3375433) (lf 8707908119275567382548) (lf 42333143965709)) (node (lf 11745452199) (lf 1135043458626453624) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1117024657037197352) (lf 1728595) (lf 1728595)) (node (lf 8255332403) (lf 6124949611188743929864) (lf 8255332403) (lf 8255332403))) (node (node (lf 702645114753925252) (lf 3506545) (lf 9003074047650059616292) (lf 702645114753925252)) (node (lf 134702322458773) (lf 981902372551442448) (lf 134702322458773) (lf 134702322458773)) (node (lf 1794139) (lf 837768492375031860) (lf 1794139) (lf 1794139)) (node (lf 136905775456441) (lf 8707691939896383438856) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10478164982626875818004) (lf 810737553593761820) (lf 9002893911361545863218) (lf 10478164982626875818004)) (node (lf 12550824107) (lf 963853888913047576) (lf 12550824107) (lf 12550824107)) (node (lf 8929278100447367282850) (lf 136347495596108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105535) (lf 8707610877302113878028) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221798021) (lf 3522857) (lf 765693306419363860) (lf 13221798021)) (node (lf 30239321546759) (lf 1135014320695902262) (lf 8707809067571555745862) (lf 30239321546759)) (node (lf 7046995977) (lf 95663149137960) (lf 7046995977) (lf 7046995977)) (node (lf 131957302051044) (lf 1062940778773078054) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 3154239495) (lf 3539277) (lf 6789167521225479897124) (lf 3154239495)) (node (lf 1466419) (lf 1116978477548142608) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 1116991671687872556) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528305913909) (lf 6789068426640514777096) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159239) (lf 3391869) (lf 9002893904764476096550) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 837753097467265048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020867820175514) (lf 1116991671688134708) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 16980599027) (lf 7748542312855034740744) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537312397) (lf 95668450738216) (lf 8560280139982768406578) (lf 10537312397)) (node (lf 12953493661) (lf 1080949679992406044) (lf 12953493661) (lf 12953493661)) (node (lf 16443613413) (lf 981902372551442516) (lf 16443613413) (lf 16443613413)) (node (lf 17249050865) (lf 7231952416195958210572) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13356032135) (lf 3326259) (lf 828743701202665492) (lf 13356032135)) (node (lf 31338833158153) (lf 1135014321366990912) (lf 1098989367538155594) (lf 31338833158153)) (node (lf 1053962173398212802) (lf 100061195714600) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911055) (lf 107758515585092) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422724115) (lf 3408215) (lf 7231952429390097743908) (lf 3422724115)) (node (lf 8929043885775664726162) (lf 5637505040) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610133) (lf 136347495530540) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135043461982863540) (lf 7453223270889304653832) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 84122774184073) (lf 13086588944) (lf 7231952432688632627242) (lf 84122774184073)) (node (lf 35737953542185) (lf 1080947480969183256) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353243) (lf 1116992771199762486) (lf 16980353243) (lf 16980353243)) (node (lf 14020088513050675347548) (lf 8707908112678497615880) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 86441664369572614215221262) (lf 102265520603180) (lf 8560199078488010473528) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 6641611578635998052380) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 909801897895477256) (lf 16040911047) (lf 16040911047)) (node (lf 3285391) (lf 7453376395475658784780) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3408153) (lf 1062926485121859596) (lf 1335431)) (node (lf 12953329817) (lf 878301994572759086) (lf 8707755023276515573828) (lf 12953329817)) (node (lf 5704884293) (lf 963856087936237596) (lf 5704884293) (lf 5704884293)) (node (lf 136355549880548) (lf 1062926485121916940) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 10403029131) (lf 3522881) (lf 8707773011286746021908) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 119859854393428) (lf 9003074085033454960744) (lf 8633913991695749628042)) (node (lf 12322848423038629232654) (lf 113255335444520) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175177961) (lf 1044950569250971730) (lf 16175177961) (lf 16175177961))) (node (node (lf 83418980840616371656237074) (lf 3342691) (lf 8560199067492894195748) (lf 83418980840616371656237074)) (node (lf 12148170901) (lf 1116998268757737488) (lf 12148170901) (lf 12148170901)) (node (lf 1108003719927611542) (lf 864786791604420654) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 66528306077785) (lf 7231925392399170682888) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698127515) (lf 837759151089598488) (lf 7305739413381651562546) (lf 14698127515)) (node (lf 136901614280857) (lf 837753099212242968) (lf 136901614280857) (lf 136901614280857)) (node (lf 1990885) (lf 9150548936441364922432) (lf 1990885) (lf 1990885)) (node (lf 1056863) (lf 6789140486433576091660) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 8560027921910960783380) (lf 2483200005)) (node (lf 29139809902597) (lf 927848737702264884) (lf 1098986069003272260) (lf 29139809902597)) (node (lf 963883583311200390) (lf 102258474057768) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1941613) (lf 891802892548751396) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017453136196747268) (lf 3490121) (lf 6567788577942053109796) (lf 81000834017453136196747268)) (node (lf 16040452263) (lf 810731499300257808) (lf 16040452263) (lf 16040452263)) (node (lf 102157552558725185994768402) (lf 95662612267052) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662547) (lf 7305541231908302716936) (lf 16443662547) (lf 16443662547))) (node (node (lf 810733705035423876) (lf 3309941) (lf 6789203551122010554406) (lf 810733705035423876)) (node (lf 31339772796951) (lf 702645107706527768) (lf 31339772796951) (lf 31339772796951)) (node (lf 104576584825608357357895706) (lf 864790090139303988) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956185273) (lf 7748515291257270468616) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86322065875085) (lf 878304192388087836) (lf 9002902918560800620594) (lf 86322065875085)) (node (lf 16845856939) (lf 1134990677303263256) (lf 16845856939) (lf 16845856939)) (node (lf 7047258181) (lf 1117010363385823308) (lf 7047258181) (lf 7047258181)) (node (lf 2023663) (lf 7305676342096147333132) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4764803079) (lf 3326251) (lf 7231925398996240449556) (lf 4764803079)) (node (lf 100617059360903) (lf 107214866645050) (lf 8560280150977884684358) (lf 100617059360903)) (node (lf 1477237858288304136) (lf 837768490630152232) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 1957999) (lf 882803389875388466) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 3490127) (lf 765702102512386084) (lf 11745222791)) (node (lf 32439150206995) (lf 105557411561488) (lf 32439150206995) (lf 32439150206995)) (node (lf 48933972369429) (lf 100061195714604) (lf 48933972369429) (lf 48933972369429)) (node (lf 112434676557187077582389300) (lf 7748299118475156291592) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1253401) (lf 3506557) (lf 7748542329347709157414) (lf 1253401)) (node (lf 9076653868811560468630) (lf 1080947480969150488) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605909) (lf 9298140896832749518900) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315707) (lf 9002920909869565952008) (lf 16846315707) (lf 16846315707))) (node (node (lf 8117288054694580748428) (lf 107215269134376) (lf 7305793459875714990136) (lf 8117288054694580748428)) (node (lf 138551351525556) (lf 810733698323677212) (lf 138551351525556) (lf 138551351525556)) (node (lf 16443547813) (lf 1117024657037197396) (lf 16443547813) (lf 16443547813)) (node (lf 2105593) (lf 8117396131735627300876) (lf 2105593) (lf 2105593)))) (node (node (node (lf 22541666230281) (lf 3424567) (lf 9002839851673342902292) (lf 22541666230281)) (node (lf 10920940896786378440712) (lf 13086916684) (lf 9003056054142271029322) (lf 10920940896786378440712)) (node (lf 8634058124478159274122) (lf 102259682132008) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 1098986069003329604) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 3342681) (lf 8560118002699601379364) (lf 10403094675)) (node (lf 31339638579237) (lf 138546786959376) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 119852807913516) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 8560027915313891016712) (lf 2023543) (lf 2023543))) (node (node (lf 101715631349909) (lf 102265520603152) (lf 9002839863767970807850) (lf 101715631349909)) (node (lf 66524279119913) (lf 783709903146827800) (lf 66524279119913) (lf 66524279119913)) (node (lf 778331) (lf 7896071256936496496698) (lf 778331) (lf 778331)) (node (lf 16980599029) (lf 6124985642184786214924) (lf 16980599029) (lf 16980599029))) (node (node (lf 1564833) (lf 13086851116) (lf 8117513249515194957880) (lf 1564833)) (node (lf 11806492703664705568800) (lf 810733699934355484) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15503777959) (lf 1044909887320743944) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 8560181039900245147660) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3375377) (lf 8117477196528920117260) (lf 155655)) (node (lf 1564823) (lf 117658683621420) (lf 1098979471933505592) (lf 1564823)) (node (lf 12953526433) (lf 7084369465202851627036) (lf 12953526433) (lf 12953526433)) (node (lf 66528037642281) (lf 747674510333100044) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 83572078723204) (lf 3359035) (lf 8117450179329202356244) (lf 83572078723204)) (node (lf 58827831877675) (lf 138549404860492) (lf 8707854110164899299410) (lf 58827831877675)) (node (lf 51132458688525) (lf 105558753935400) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657386792662171752) (lf 1044943972181205062) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12013756563) (lf 3490139) (lf 7748515306650433257508) (lf 12013756563)) (node (lf 64324987412501) (lf 98961684070416) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106587159) (lf 1117010363385823276) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130791) (lf 7231871349203642138632) (lf 16712130791) (lf 16712130791))) (node (node (lf 828750302635278484) (lf 113262784528400) (lf 8560181056392919564330) (lf 828750302635278484)) (node (lf 66524279021593) (lf 810731501447970840) (lf 66524279021593) (lf 66524279021593)) (node (lf 17248788641) (lf 963875879145537600) (lf 17248788641) (lf 17248788641)) (node (lf 17249050869) (lf 7305577262904345001996) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1335443) (lf 3375389) (lf 9003056020057410568204) (lf 1335443)) (node (lf 319523) (lf 95668451049518) (lf 8560199085085080240196) (lf 319523)) (node (lf 125357547602052) (lf 7896134290838605381660) (lf 125357547602052) (lf 125357547602052)) (node (lf 7181262891) (lf 882786897200971796) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3293509) (lf 8707809040083765051412) (lf 11476885643)) (node (lf 1351139264859291684) (lf 1080981571400237142) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 13893197967) (lf 131948912214056) (lf 13893197967) (lf 13893197967)) (node (lf 17248952553) (lf 1044956066809110620) (lf 17248952553) (lf 17248952553))) (node (node (lf 99516071190675) (lf 3309933) (lf 9002956954059747770404) (lf 99516071190675)) (node (lf 12416622741) (lf 131948912148496) (lf 12416622741) (lf 12416622741)) (node (lf 5973401625) (lf 1080959575597416494) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955258445950943288) (lf 8117369107938839773192) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8043618171440365453450) (lf 963877532842246168) (lf 7305793456577180106802) (lf 8043618171440365453450)) (node (lf 1116994424628740248) (lf 927825091357147160) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1892547) (lf 963883575726948428) (lf 1892547) (lf 1892547)) (node (lf 974943) (lf 8560027917512914272268) (lf 974943) (lf 974943)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 7453232284685629177876) (lf 11074084997)) (node (lf 98967120789636) (lf 1080971125033140276) (lf 9003056050843736145988) (lf 98967120789636)) (node (lf 7047012421) (lf 117653515894824) (lf 7047012421) (lf 7047012421)) (node (lf 68726792233005) (lf 1044925280483532836) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 85771370446980) (lf 3260747) (lf 7748380198661611896868) (lf 85771370446980)) (node (lf 16174817455) (lf 1116976278524854288) (lf 16174817455) (lf 16174817455)) (node (lf 120410953375891) (lf 837768490630152236) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315699) (lf 8559919828922833928200) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838921751) (lf 3449251) (lf 8560118003799113007142) (lf 5838921751)) (node (lf 101717107957911) (lf 702645109854011416) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 9298023803242437673012) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315186360) (lf 9002893888271801679880) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14832345243) (lf 107212853379100) (lf 945853784188928050) (lf 14832345243)) (node (lf 9224227823600260169882) (lf 810733698323644444) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564549) (lf 1117024657037197388) (lf 7852564549) (lf 7852564549)) (node (lf 8658067577) (lf 9002776796880513089548) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10134560903) (lf 3359023) (lf 8560090972305744085012) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 107215269232704) (lf 945866978328461386) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 963869282075574312) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449731119) (lf 882806688410271800) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035172900632860393480) (lf 3277139) (lf 7305712384087305895972) (lf 10035172900632860393480)) (node (lf 92487031319405306755432466) (lf 136347495235600) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 46734814781461) (lf 105558217064492) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028083) (lf 9002677715489687502856) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 48932092846089) (lf 3539327) (lf 1098969576328855590) (lf 48932092846089)) (node (lf 66524279136309) (lf 819738698689380376) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718556749) (lf 864791189650931766) (lf 68725718556749) (lf 68725718556749)) (node (lf 2072701) (lf 990866690986934280) (lf 2072701) (lf 2072701))) (node (node (lf 221207) (lf 119857706909736) (lf 8560172056890246201400) (lf 221207)) (node (lf 532543) (lf 927827290380140572) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 738665112055087112) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 7453367388276404027404) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3490065) (lf 945832893468000268) (lf 1106053)) (node (lf 4362346525) (lf 131952334995500) (lf 9003056044246666379320) (lf 4362346525)) (node (lf 614467) (lf 864776895462899740) (lf 614467) (lf 614467)) (node (lf 136905372803303) (lf 891789698409218060) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10201669764) (lf 3506491) (lf 7453376399873705295892) (lf 10201669764)) (node (lf 90068884532267569981440010) (lf 981897979403911246) (lf 1044956066809086040) (lf 90068884532267569981440010)) (node (lf 59928551661581) (lf 113254932774952) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192107241) (lf 111057050468426) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 3293533) (lf 9002893903664964468772) (lf 1220629)) (node (lf 64324987297813) (lf 864791188308672528) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 1135039055815114796) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 8560036922513145774088) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 131952334995472) (lf 1044928579018358826) (lf 1269787)) (node (lf 101717107974297) (lf 9297969744653746339864) (lf 101717107974297) (lf 101717107974297)) (node (lf 942181) (lf 1135012667535753280) (lf 942181) (lf 942181)) (node (lf 16980549869) (lf 8117234002149041668108) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 872488965) (lf 3490077) (lf 6567779561946705330196) (lf 872488965)) (node (lf 1368227) (lf 981880387217866798) (lf 8117513256112264724548) (lf 1368227)) (node (lf 6912860231) (lf 1134992876326518812) (lf 6912860231) (lf 6912860231)) (node (lf 15906726059) (lf 81370236518420) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 3260743) (lf 1062930883168370708) (lf 1155085)) (node (lf 11142112669538808283150) (lf 1080983770423492698) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1071970524325265550) (lf 1080983764853276712) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7852679251) (lf 1099008059235991647) (lf 7852679251) (lf 7852679251))) (node (node (lf 99516071190661) (lf 3441009) (lf 8560280132286187012132) (lf 99516071190661)) (node (lf 12148056213) (lf 117653516222480) (lf 12148056213) (lf 12148056213)) (node (lf 66526426865689) (lf 819754093865517108) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643749955257345633878072) (lf 7305739390291907379208) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 51129237020685) (lf 89620667007004) (lf 8117450195821876772914) (lf 51129237020685)) (node (lf 11585104751532957909034) (lf 1116976278525280280) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1925283) (lf 117653516222540) (lf 1925283) (lf 1925283)) (node (lf 2105595) (lf 6789149493632830849036) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13221601413) (lf 3375401) (lf 9002758786880050085908) (lf 13221601413)) (node (lf 1026919682161262724) (lf 107214598209590) (lf 8707773038774536716358) (lf 1026919682161262724)) (node (lf 7047012361) (lf 138546786959400) (lf 7047012361) (lf 7047012361)) (node (lf 139104396091621) (lf 882796792805621798) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1140973575) (lf 3391821) (lf 8707610890496253411364) (lf 1140973575)) (node (lf 16107700398) (lf 864776894657298448) (lf 16107700398) (lf 16107700398)) (node (lf 981902380672499858) (lf 98961684070444) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727329415221) (lf 6124985639985762959368) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14429659287) (lf 3187075) (lf 7748515307749944885286) (lf 14429659287)) (node (lf 100617327796375) (lf 83565836828696) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126020867820241098) (lf 1135006070465986612) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8389615707) (lf 8560181037701221892104) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805813389) (lf 1135014318951071772) (lf 1044932977064869938) (lf 10805813389)) (node (lf 12550840477) (lf 85767544438812) (lf 12550840477) (lf 12550840477)) (node (lf 16443580645) (lf 981897974504915022) (lf 16443580645) (lf 16443580645)) (node (lf 8658034753) (lf 801717705391882252) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355835527) (lf 3522863) (lf 7305739396888977145876) (lf 13355835527)) (node (lf 31338833174537) (lf 963877535526600768) (lf 990902974870650954) (lf 31338833174537)) (node (lf 129207314800843) (lf 1135006070465789992) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 891820484734795844) (lf 16175194287) (lf 16175194287))) (node (node (lf 1224996691971768328) (lf 3424597) (lf 8560090981101837107236) (lf 1224996691971768328)) (node (lf 133603213631667) (lf 102258474057744) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133264076821) (lf 113254932774956) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905641205941) (lf 6789140484234552836104) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 84628054252196339615170568) (lf 107212852920336) (lf 9003074048749571244070) (lf 84628054252196339615170568)) (node (lf 31339772715033) (lf 83568521216024) (lf 31339772715033) (lf 31339772715033)) (node (lf 12839492372788973043788) (lf 100061195894838) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 14020102025499227619436) (lf 8560280116893024223240) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 778263) (lf 98966985670700) (lf 8560181064089500958776) (lf 778263)) (node (lf 1581247) (lf 1080949679992438812) (lf 1581247) (lf 1581247)) (node (lf 16577798375) (lf 828737104602660872) (lf 16577798375) (lf 16577798375)) (node (lf 3227907) (lf 8560172032700990390284) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 9002956940865608237068) (lf 1597573)) (node (lf 10805813401) (lf 138551552344108) (lf 891820484265033796) (lf 10805813401)) (node (lf 1663171) (lf 9150449837458353291292) (lf 1663171) (lf 1663171)) (node (lf 131957033582820) (lf 990868890211549196) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 2885804043) (lf 3440961) (lf 7748542319452104507412) (lf 2885804043)) (node (lf 1053944579064422562) (lf 1135020366734786638) (lf 1099005860212703320) (lf 1053944579064422562)) (node (lf 12249124504285601153036) (lf 131948912148520) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194345) (lf 1062960569982378058) (lf 16175194345) (lf 16175194345))) (node (node (lf 29139004465157) (lf 3162467) (lf 8707755005684329529380) (lf 29139004465157)) (node (lf 101716973740181) (lf 102260219002896) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211594469526) (lf 819750795330633774) (lf 118211594469526) (lf 118211594469526)) (node (lf 9150697582724241866934) (lf 765686709349597192) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361555) (lf 89620398571544) (lf 9003056036550084984874) (lf 10537361555)) (node (lf 136901614297241) (lf 8855256894083166552088) (lf 136901614297241) (lf 136901614297241)) (node (lf 106994141370981130044981282) (lf 1116998268757901376) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056891) (lf 6125057699778824273932) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1409392645) (lf 3473695) (lf 7453223277486374420500) (lf 1409392645)) (node (lf 29140078370853) (lf 819754099167117364) (lf 990899676335767620) (lf 29140078370853)) (node (lf 118211393151111) (lf 95660598984744) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250155) (lf 1098983322371915796) (lf 16846250155) (lf 16846250155))) (node (node (lf 42334217707533) (lf 3408201) (lf 9003056024455457079316) (lf 42334217707533)) (node (lf 11745452175) (lf 702645106632753168) (lf 11745452175) (lf 11745452175)) (node (lf 50033618231379) (lf 1135039055815114792) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 6272523563778688778248) (lf 7718199347) (lf 7718199347))) (node (node (lf 810733705035423890) (lf 3539313) (lf 6789167522324991524902) (lf 810733705035423890)) (node (lf 9002839869819446395028) (lf 1117024657037197328) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51133398278219) (lf 9150422829054728552500) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283625) (lf 9002839845076273135624) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10478164982626875817996) (lf 878300893853155356) (lf 7453376416366379712562) (lf 10478164982626875817996)) (node (lf 12550824091) (lf 981868287690965016) (lf 12550824091) (lf 12550824091)) (node (lf 1876069) (lf 138546787287116) (lf 1876069) (lf 1876069)) (node (lf 2056439) (lf 9002758782482003574796) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7231862348606289805445) (lf 3162411) (lf 8707628896098669903892) (lf 7231862348606289805445)) (node (lf 56628540153895) (lf 878307492936286266) (lf 1044943972181147718) (lf 56628540153895)) (node (lf 7047159817) (lf 1080959575597105192) (lf 7047159817) (lf 7047159817)) (node (lf 138554573168874) (lf 1098969576328912934) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 5301985295) (lf 3359055) (lf 7231889378995314442276) (lf 5301985295)) (node (lf 32439284441139) (lf 2953117712) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076883) (lf 1135006070465789996) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727329300565) (lf 7231790284410349322248) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14429642887) (lf 3416479) (lf 891803991590617126) (lf 14429642887)) (node (lf 9076653869361651925158) (lf 864774695634141208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020317460381850) (lf 1135006070466052148) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16980599019) (lf 909801897425715208) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572181645) (lf 98966985670696) (lf 9003001997752602951730) (lf 121506572181645)) (node (lf 16980123829) (lf 1116978477548240924) (lf 16980123829) (lf 16980123829)) (node (lf 15906676933) (lf 1117010363385823316) (lf 15906676933) (lf 15906676933)) (node (lf 2105597) (lf 7305739392490930634764) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1122313) (lf 3424565) (lf 8117396136133673811988) (lf 1122313)) (node (lf 57728185999397) (lf 113260637044812) (lf 8560280153176907939914) (lf 57728185999397)) (node (lf 981897982089117834) (lf 1080963973643681832) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911023) (lf 990899676537126980) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 3424599) (lf 7305739405685070168100) (lf 5570207763)) (node (lf 8929061900174174208146) (lf 117653515894800) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327672045637) (lf 138546787221548) (lf 64327672045637) (lf 64327672045637)) (node (lf 1117027414004498612) (lf 7748371176069194350600) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 101715094462613) (lf 95668450738192) (lf 828755795830571050) (lf 101715094462613)) (node (lf 35737953542169) (lf 1116976278525018136) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832853149) (lf 9150666024534118629430) (lf 14832853149) (lf 14832853149)) (node (lf 14020102025498824900700) (lf 9003056017858387312648) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1319067) (lf 105564055535660) (lf 8707773031077955321912) (lf 1319067)) (node (lf 1581121) (lf 783712102170083356) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 945830694914506760) (lf 16040911015) (lf 16040911015)) (node (lf 3293443) (lf 7748524300655548481548) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 1098955282677694476) (lf 1597575)) (node (lf 1319065) (lf 837765199141748782) (lf 9002902928456405270596) (lf 1319065)) (node (lf 97926681115943859833552900) (lf 981870486714155036) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925227) (lf 1098955282677751820) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 3547567) (lf 9002920916466635718676) (lf 11476770955)) (node (lf 24741897609229) (lf 131954482479188) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322920488879339945998) (lf 1080977167783411752) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248952557) (lf 120952655151192) (lf 17248952557) (lf 17248952557))) (node (node (lf 83418980840614172431630340) (lf 3211625) (lf 8707773020082839044132) (lf 83418980840614172431630340)) (node (lf 16443154611) (lf 113254932774928) (lf 16443154611) (lf 16443154611)) (node (lf 5973401685) (lf 95663149383726) (lf 5973401685) (lf 5973401685)) (node (lf 66528306077753) (lf 7305712368694143107080) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698111123) (lf 878307490654584856) (lf 828760193877082162) (lf 14698111123)) (node (lf 136902151184537) (lf 864774696439644184) (lf 136902151184537) (lf 136902151184537)) (node (lf 1876163) (lf 9298122889031309770816) (lf 1876163) (lf 1876163)) (node (lf 1007735) (lf 7231862344203410636812) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630683653) (lf 3227941) (lf 8707601874500905631764) (lf 4630683653)) (node (lf 88255274414894044227608610) (lf 98961684070435) (lf 8560280149878373056580) (lf 88255274414894044227608610)) (node (lf 1035941177349128326) (lf 105557411594280) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68726792478765) (lf 909817291058266148) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 85771370446980) (lf 3539273) (lf 6789149506826970382372) (lf 85771370446980)) (node (lf 96218744414351) (lf 819738698689216528) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438002440724053245970) (lf 927837185984806956) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662515) (lf 7453115184498247565320) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 3342709) (lf 7231925408891845099558) (lf 1237015)) (node (lf 65424633258023) (lf 6420169582758764707864) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439179) (lf 7896071253637961613364) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315284712) (lf 882780299661443080) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537361557) (lf 878307490923020316) (lf 7748542335944778924082) (lf 10537361557)) (node (lf 16845856923) (lf 8043744270026546003992) (lf 16845856923) (lf 16845856923)) (node (lf 7047258149) (lf 1135024762163740748) (lf 7047258149) (lf 7047258149)) (node (lf 2023615) (lf 7453250294686092181516) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2617368583) (lf 3375405) (lf 7305712375291212873748) (lf 2617368583)) (node (lf 819750800901554310) (lf 1080966176089964602) (lf 8707854103567829532742) (lf 819750800901554310)) (node (lf 1663051) (lf 864790088797028392) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 97862910935090) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892706439) (lf 3539279) (lf 8560054952304818077732) (lf 13892706439)) (node (lf 63225878454323) (lf 5100601360) (lf 63225878454323) (lf 63225878454323)) (node (lf 51132995625029) (lf 1080963973643681836) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187077582258228) (lf 666607517547266056) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 13745439023113) (lf 3539325) (lf 9002920926362240368678) (lf 13745439023113)) (node (lf 1515577) (lf 1116976278524985368) (lf 1515577) (lf 1515577)) (node (lf 51133398294557) (lf 9150666023434607001652) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250203) (lf 945830694444744712) (lf 16846250203) (lf 16846250203))) (node (node (lf 270363) (lf 10939367464) (lf 7453367412465659838520) (lf 270363)) (node (lf 1135012671697354908) (lf 819740897712635932) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 15369543845) (lf 1135039055815114836) (lf 15369543845) (lf 15369543845)) (node (lf 17249018049) (lf 8560117989505461846028) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1677860873) (lf 3473719) (lf 7305793440084505690132) (lf 1677860873)) (node (lf 10920940896786378424328) (lf 117660831105100) (lf 9003074068540780544074) (lf 10920940896786378424328)) (node (lf 51132458688581) (lf 102260219002920) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129856946281) (lf 909835982755938374) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 3359067) (lf 8707691955289546227748) (lf 12013707411)) (node (lf 31339638579221) (lf 95662612267024) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632900) (lf 131948912214060) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147479) (lf 8707601867903835865096) (lf 8121147479) (lf 8121147479))) (node (node (lf 101715094446217) (lf 107215269134352) (lf 7748515309948968140842) (lf 101715094446217)) (node (lf 66524279119897) (lf 783709903683698712) (lf 66524279119897) (lf 66524279119897)) (node (lf 778327) (lf 1116994970222952506) (lf 778327) (lf 778327)) (node (lf 139105067180253) (lf 6272559594774731063308) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1269911) (lf 113260637044780) (lf 9002956965054864048184) (lf 1269911)) (node (lf 1441222253865320480) (lf 810733700471226396) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1908841) (lf 1062924286098661384) (lf 1908841) (lf 1908841)) (node (lf 3178765) (lf 8707754992490189996044) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155659) (lf 3408145) (lf 8560199054298754662412) (lf 155659)) (node (lf 855771900466610318) (lf 117660831105068) (lf 8707854095871248138296) (lf 855771900466610318)) (node (lf 17248559289) (lf 819740899189112860) (lf 17248559289) (lf 17248559289)) (node (lf 7584161833) (lf 828739303625916428) (lf 7584161833) (lf 7584161833))) (node (node (lf 9195012228) (lf 3391803) (lf 8560172037099036901396) (lf 9195012228)) (node (lf 32438747488267) (lf 138551552344140) (lf 9003002015344788996178) (lf 32438747488267)) (node (lf 59928551710733) (lf 963875879145439272) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200723052) (lf 1062958370959122502) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 14161240211) (lf 3178845) (lf 882795692824231972) (lf 14161240211)) (node (lf 31339638464533) (lf 1080962874132037648) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 1135024762163740716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 7748380183268449107976) (lf 16712130775) (lf 16712130775))) (node (node (lf 828746454143238280) (lf 13086916624) (lf 8707755008982864412714) (lf 828746454143238280)) (node (lf 94300641405253634983526424) (lf 8043591147639215128600) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 17181671584) (lf 981890277923455040) (lf 17181671584) (lf 17181671584)) (node (lf 141304224653533) (lf 7453151215494289850380) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1597587) (lf 3391773) (lf 9003074034455920082956) (lf 1597587)) (node (lf 352291) (lf 95663149309998) (lf 8707773037675025088580) (lf 352291)) (node (lf 125357547602052) (lf 8043708243428550230044) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040960235) (lf 891794096455729172) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624369291) (lf 3342661) (lf 9002956945263654748180) (lf 13624369291)) (node (lf 1351139264859291660) (lf 1117010368419266646) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 16040714439) (lf 136347495596072) (lf 16040714439) (lf 16040714439)) (node (lf 1974505) (lf 1062970465587028060) (lf 1974505) (lf 1974505))) (node (node (lf 99516339626131) (lf 3285391) (lf 1044925280483475492) (lf 99516339626131)) (node (lf 16443187381) (lf 136347495530512) (lf 16443187381) (lf 16443187381)) (node (lf 66526426882073) (lf 1116988373153251374) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445950812216) (lf 8707664918298619166728) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1286173) (lf 1116999920173121560) (lf 7453367409167124955186) (lf 1286173)) (node (lf 1116998273120780440) (lf 83568521478168) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1892515) (lf 981897974504865868) (lf 1892515) (lf 1892515)) (node (lf 909407) (lf 8707601870102859120652) (lf 909407) (lf 909407)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 7748380189865518874644) (lf 13221568645)) (node (lf 125356406513826) (lf 1135014320561684532) (lf 9003074065242245660740) (lf 125356406513826)) (node (lf 4765294601) (lf 119852807585832) (lf 4765294601) (lf 4765294601)) (node (lf 110016382146554406048989228) (lf 1062939679261188132) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10470137988) (lf 3293515) (lf 747687704002871332) (lf 10470137988)) (node (lf 1573038) (lf 85764591550480) (lf 1573038) (lf 1573038)) (node (lf 133605092909203) (lf 864790088797028396) (lf 133605092909203) (lf 133605092909203)) (node (lf 16309182643) (lf 8707493781512778776584) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268893331) (lf 3473785) (lf 8707691956389057855526) (lf 10268893331)) (node (lf 135802102669491) (lf 702645110390882328) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139035) (lf 98961684267060) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153058410180968632) (lf 7453376393276635529224) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 88521223348365) (lf 963877533110681628) (lf 8560235103986494619698) (lf 88521223348365)) (node (lf 12953542837) (lf 819740897712603164) (lf 12953542837) (lf 12953542837)) (node (lf 7852564517) (lf 1135039055815114828) (lf 7852564517) (lf 7852564517)) (node (lf 8658067569) (lf 6789203536828359393292) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208302727) (lf 3408175) (lf 8707664924895688933396) (lf 11208302727)) (node (lf 31338833174565) (lf 927847087293972544) (lf 8117513259410799607882) (lf 31338833174565)) (node (lf 99740291179273090748661770) (lf 981883680853491752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194347) (lf 909828286174543928) (lf 16175194347) (lf 16175194347))) (node (node (lf 1224988445433233416) (lf 3293523) (lf 7453286336677250744356) (lf 1224988445433233416)) (node (lf 102816619602099) (lf 138546786926608) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327135158293) (lf 105558753935404) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641320629) (lf 6125057697579801018376) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 84626873552489231146975240) (lf 95668450910254) (lf 8560280133385698639910) (lf 84626873552489231146975240)) (node (lf 35737953558569) (lf 864774695634173976) (lf 35737953558569) (lf 35737953558569)) (node (lf 51132995575837) (lf 7896071254737473241142) (lf 51132995575837) (lf 51132995575837)) (node (lf 68727732084845) (lf 1044909887320686600) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 221199) (lf 138549404860456) (lf 8707746009480191049784) (lf 221199)) (node (lf 516155) (lf 85767544471580) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 747672311309844488) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 7748515293456293724172) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 8117513225325939146764) (lf 1138821)) (node (lf 2214797329) (lf 131954482479148) (lf 9003074058645175894072) (lf 2214797329)) (node (lf 680003) (lf 864776895999770652) (lf 680003) (lf 680003)) (node (lf 136905372803301) (lf 909804096918732812) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1138699) (lf 3350935) (lf 891794095985967124) (lf 1138699)) (node (lf 102816082649227) (lf 1080977171206242382) (lf 1062970465587003480) (lf 102816082649227)) (node (lf 59929625468941) (lf 5637767208) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194349) (lf 990902975072010314) (lf 16175194349) (lf 16175194349))) (node (node (lf 29139004497941) (lf 3342685) (lf 7453376408669798318116) (lf 29139004497941)) (node (lf 11363716797751741530132) (lf 100060658843664) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135804116164759) (lf 1135043453861691436) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781975) (lf 8707610875103090622472) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959660571) (lf 131954482479120) (lf 1062942977796276266) (lf 3959660571)) (node (lf 136901614297269) (lf 7084369463003828371480) (lf 136901614297269) (lf 136901614297269)) (node (lf 876647) (lf 963875879145603136) (lf 876647) (lf 876647)) (node (lf 16980549853) (lf 8559955859918876213260) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1409359877) (lf 3522845) (lf 6789140490831622602772) (lf 1409359877)) (node (lf 1400995) (lf 1080959579020197934) (lf 8560235113882099269700) (lf 1400995)) (node (lf 5839052807) (lf 8043744272225569259548) (lf 5839052807) (lf 5839052807)) (node (lf 16040943819) (lf 990873288258060308) (lf 16040943819) (lf 16040943819))) (node (node (lf 42333143932939) (lf 3293511) (lf 1098959680724205588) (lf 42333143932939)) (node (lf 11142328850567594852366) (lf 1135039058432458864) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1974479) (lf 1117012562409111592) (lf 1974479) (lf 1974479)) (node (lf 7852679219) (lf 5460866824533992112136) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516339626117) (lf 3457393) (lf 8707908128071660404772) (lf 99516339626117)) (node (lf 16443154597) (lf 131948912214032) (lf 16443154597) (lf 16443154597)) (node (lf 8120901657) (lf 9150404814656219037748) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554793) (lf 828737104132898824) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10477894764999764770828) (lf 107212853051420) (lf 8560172053591711318066) (lf 10477894764999764770828)) (node (lf 11585104751532957909018) (lf 1134990677303197720) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990851) (lf 119852807913548) (lf 1990851) (lf 1990851)) (node (lf 2105591) (lf 747674509863337996) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11074183301) (lf 3424553) (lf 6567806583544469602324) (lf 11074183301)) (node (lf 1368103) (lf 981884785264377910) (lf 945864779305205830) (lf 1368103)) (node (lf 7047159877) (lf 810743593928343592) (lf 7047159877) (lf 7047159877)) (node (lf 1135039063399416036) (lf 91265841168422) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3154255887) (lf 3457357) (lf 9002758795676143108132) (lf 3154255887)) (node (lf 16107700398) (lf 85767007469584) (lf 16107700398) (lf 16107700398)) (node (lf 1089988771729391762) (lf 981883680853491756) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867093) (lf 6272559592575707807752) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159251) (lf 3219847) (lf 882796792335859750) (lf 12282159251)) (node (lf 135801968418983) (lf 810731499300388888) (lf 135801968418983) (lf 135801968418983)) (node (lf 990912328639266970) (lf 9150512901047276126260) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 8389615675) (lf 8707754990291166740488) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506840682637) (lf 10939105320) (lf 1062947375842787378) (lf 121506840682637)) (node (lf 16980074677) (lf 963856087935942684) (lf 16980074677) (lf 16980074677)) (node (lf 15638241477) (lf 1135020364117213262) (lf 15638241477) (lf 15638241477)) (node (lf 8657969217) (lf 8560090967907697573900) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11208417415) (lf 3162419) (lf 7453313349478921994260) (lf 11208417415)) (node (lf 57728185999399) (lf 981891934036115520) (lf 1044946171204403274) (lf 57728185999399)) (node (lf 120410416439435) (lf 864791188308672552) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943823) (lf 909834883244310596) (lf 16040943823) (lf 16040943823))) (node (node (lf 1204243) (lf 3490133) (lf 8707664933691781955620) (lf 1204243)) (node (lf 6863008549520194945170) (lf 5100634128) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327403610181) (lf 5637767212) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135043461982863588) (lf 7231862342004387381256) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 84628054252200188107210760) (lf 10939072528) (lf 7231925411090868355114) (lf 84628054252200188107210760)) (node (lf 66524279136297) (lf 963853888912719896) (lf 66524279136297) (lf 66524279136297)) (node (lf 12839352759550854397980) (lf 1116992771199696950) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 14020102025499227619420) (lf 8707854069482969071624) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 516111) (lf 107214463729708) (lf 9002902921859335503928) (lf 516111)) (node (lf 1564859) (lf 1116978477548273692) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 882780300131205128) (lf 15638257863) (lf 15638257863)) (node (lf 3252619) (lf 8707745985290935238668) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 990868890010189836) (lf 1138823)) (node (lf 12953329821) (lf 810743601377476654) (lf 8117459212916736180292) (lf 12953329821)) (node (lf 1728707) (lf 927827290380402716) (lf 1728707) (lf 1728707)) (node (lf 136355080093924) (lf 1044940126306500620) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5033517067) (lf 3473729) (lf 909808494495481876) (lf 5033517067)) (node (lf 1053937981793255562) (lf 1135020368882270286) (lf 1099008059235991640) (lf 1053937981793255562)) (node (lf 12249124504285601103884) (lf 136347495530536) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1974511) (lf 1098989367538212938) (lf 1974511) (lf 1974511))) (node (node (lf 46732801187861) (lf 3260771) (lf 9002902910864219226148) (lf 46732801187861)) (node (lf 134702591025331) (lf 105558217064464) (lf 134702591025331) (lf 134702591025331)) (node (lf 135254360342678) (lf 837765193840148526) (lf 135254360342678) (lf 135254360342678)) (node (lf 2039929) (lf 8707628889501600137224) (lf 2039929) (lf 2039929))) (node (node (lf 10537361547) (lf 783715955561054232) (lf 9003074050948594499626) (lf 10537361547)) (node (lf 106115288703129) (lf 9150404799263056248856) (lf 106115288703129) (lf 106115288703129)) (node (lf 1892581) (lf 1135012667535818816) (lf 1892581) (lf 1892581)) (node (lf 1056887) (lf 6272631652368769122316) (lf 1056887) (lf 1056887)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 7748371182666264117268) (lf 2483134469)) (node (lf 24741763391493) (lf 837768497676632116) (lf 1044942872669519940) (lf 24741763391493)) (node (lf 127008023044231) (lf 98959536521256) (lf 127008023044231) (lf 127008023044231)) (node (lf 15772246187) (lf 765702102982148132) (lf 15772246187) (lf 15772246187))) (node (node (lf 42334217805837) (lf 3424585) (lf 9003074038853966594068) (lf 42334217805837)) (node (lf 16040452267) (lf 83565568262160) (lf 16040452267) (lf 16040452267)) (node (lf 63228026183699) (lf 1135043453861691432) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577896691) (lf 6789032397843495747592) (lf 16577896691) (lf 16577896691))) (node (node (lf 810731505810817156) (lf 3178869) (lf 8560054953404329705510) (lf 810731505810817156)) (node (lf 1499191) (lf 1135043453861691408) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961290) (lf 864790089602433076) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956283577) (lf 7305793433487435923464) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10478164980977407000588) (lf 819744752848519196) (lf 7748524321546269409330) (lf 10478164980977407000588)) (node (lf 16845856947) (lf 1080947480969510936) (lf 16845856947) (lf 16845856947)) (node (lf 7315726437) (lf 981902372551442508) (lf 7315726437) (lf 7315726437)) (node (lf 2056431) (lf 6789167508031340363788) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1105927) (lf 3195179) (lf 9002776801278559600660) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 927843788759089210) (lf 1062958370959065158) (lf 88859811084653856798556166)) (node (lf 1477229060987322376) (lf 1116988373152940072) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 138554371817700) (lf 882798991828877354) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11745222795) (lf 3408207) (lf 7305676355290286866468) (lf 11745222795)) (node (lf 30240126951443) (lf 98959536488464) (lf 30240126951443) (lf 30240126951443)) (node (lf 48933972369477) (lf 864791188308672556) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329169461) (lf 7305577260705321746440) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429905047) (lf 3441021) (lf 8560181054193896308774) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 83567984312344) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 9150548929844295155764) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 8560199052099731406856) (lf 16980599003) (lf 16980599003))) (node (node (lf 14832345237) (lf 102265520603176) (lf 9003056040948131495986) (lf 14832345237)) (node (lf 16980123805) (lf 1134992876326158364) (lf 16980123805) (lf 16980123805)) (node (lf 15906676901) (lf 1080983764853276756) (lf 15906676901) (lf 15906676901)) (node (lf 17249050817) (lf 7453313345080875483148) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1140924423) (lf 3359031) (lf 8560117993903508357140) (lf 1140924423)) (node (lf 57727112224777) (lf 113262784528460) (lf 8707854105766852788298) (lf 57727112224777)) (node (lf 1053955576127045770) (lf 1116992771199516712) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040714415) (lf 1044942872669577284) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570453523) (lf 3490135) (lf 7453313358275015016484) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 131948911886352) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995510293) (lf 113255335444524) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135041812513980596) (lf 738665111585325064) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 101715094462601) (lf 98966985670672) (lf 8560118005998136262698) (lf 101715094462601)) (node (lf 66524816023605) (lf 1134990677302935576) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980353181) (lf 864793388137316410) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245805) (lf 9003074032256896827400) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319063) (lf 107215269134380) (lf 9002920936257845018680) (lf 1319063)) (node (lf 1441187619047669792) (lf 783712102706954268) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16577781959) (lf 74773166751752) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 891789697939456012) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3473689) (lf 8560280119092047478796) (lf 1204363)) (node (lf 1581217) (lf 878307492130979886) (lf 7748542345840383574084) (lf 1581217)) (node (lf 15302435010) (lf 1080949679992700956) (lf 15302435010) (lf 15302435010)) (node (lf 7449976939) (lf 738671709124853780) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 3178821) (lf 945837291514511380) (lf 13624254603)) (node (lf 59926403964965) (lf 136352529055828) (lf 59926403964965) (lf 59926403964965)) (node (lf 12322920488879339913230) (lf 1117005965339246632) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 17248952557) (lf 127550328922200) (lf 17248952557) (lf 17248952557))) (node (node (lf 83418980840616371454885892) (lf 3178861) (lf 9002920925262728740900) (lf 83418980840616371454885892)) (node (lf 99517816152213) (lf 5637767184) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882133) (lf 927837186387722286) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528305946681) (lf 7453286321284087955464) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12550627467) (lf 83568521404440) (lf 8560118010396182773810) (lf 12550627467)) (node (lf 864792845495992472) (lf 864774696976515096) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1876131) (lf 9150666030031676768320) (lf 1876131) (lf 1876131)) (node (lf 1007727) (lf 7305649320498383061004) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630814725) (lf 3260709) (lf 9002749779680795328532) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 107214463991860) (lf 8707854102468317904964) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 5100634152) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930637) (lf 945846088077295652) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 85771370446980) (lf 3162443) (lf 7231871364596804927524) (lf 85771370446980)) (node (lf 131403384971407) (lf 864774695634010128) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020455122562727954) (lf 95663149137964) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880275) (lf 7748263089678137262088) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691192343) (lf 3252619) (lf 9002812839971183280166) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 6641530511643681980440) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 8043645206227906461748) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302812360888) (lf 8117450172732132589576) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506572230805) (lf 89620667269148) (lf 909824987169898546) (lf 121506572230805)) (node (lf 102816351084699) (lf 9150548914451132366872) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852630117) (lf 1080983764853276748) (lf 7852630117) (lf 7852630117)) (node (lf 1958079) (lf 765688908372852748) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2617434119) (lf 3391789) (lf 7453286327881157722132) (lf 2617434119)) (node (lf 1035927981531652258) (lf 1080971125435793466) (lf 8707908146763358076998) (lf 1035927981531652258)) (node (lf 50033081294923) (lf 98961147199528) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211047) (lf 990889780932476978) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892968591) (lf 3162451) (lf 9002776810074652622884) (lf 13892968591)) (node (lf 32439284424723) (lf 5637472272) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327672045651) (lf 1116992771199516716) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434528969722038816768052) (lf 8117233999950018412552) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 31337759285257) (lf 3359103) (lf 8560235097389424853030) (lf 31337759285257)) (node (lf 35737953558581) (lf 1134990677302902808) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605901) (lf 9298239976024551850036) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846250171) (lf 8560235080896750436360) (lf 16846250171) (lf 16846250171))) (node (node (lf 270359) (lf 13086851112) (lf 7748515317645549535288) (lf 270359)) (node (lf 138551351525532) (lf 837755296490553372) (lf 138551351525532) (lf 138551351525532)) (node (lf 9003074085041038983332) (lf 9298276037806919712880) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 2105585) (lf 8707691942095406694412) (lf 2105585) (lf 2105585)))) (node (node (node (lf 2751602697) (lf 3506487) (lf 7453367392674450538516) (lf 2751602697)) (node (lf 1400875) (lf 119859854393420) (lf 1044950569250914386) (lf 1400875)) (node (lf 59928551710789) (lf 1080966172666970152) (lf 59928551710789) (lf 59928551710789)) (node (lf 70926084186217) (lf 945864779774967878) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14161191059) (lf 3391835) (lf 9002839860469435924516) (lf 14161191059)) (node (lf 64325255864371) (lf 95663149137936) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400518164) (lf 136347495596076) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147447) (lf 9002749773083725561864) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715631349897) (lf 10939367440) (lf 882798991359115306) (lf 101715631349897)) (node (lf 35737953443865) (lf 6715425574329711493144) (lf 35737953443865) (lf 35737953443865)) (node (lf 778319) (lf 1080966172667183162) (lf 778319) (lf 778319)) (node (lf 16980599005) (lf 6567707499954620760076) (lf 16980599005) (lf 16980599005))) (node (node (lf 1269903) (lf 113262784528428) (lf 990893079266000952) (lf 1269903)) (node (lf 1581241) (lf 8855247889082935050268) (lf 1581241) (lf 1581241)) (node (lf 7584161895) (lf 1098953083654496264) (lf 7584161895) (lf 7584161895)) (node (lf 3244301) (lf 9002902897670079692812) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p35015 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x914041812725764d1610a8184a6730a648ba52d383a602f242ac59f001a215499c85dd23c200f49699072a673215487c803726723f629a1c06500c6003499d93418772081a99fc93f1241215642a8067228608fc8f08069088a47aa99ec67b05954ce60328063001a39a499c533b839a02f299cc0bd266f07340e08206847f089498f92050b6a167c2cc85dd0baa43e4901826b047e090414f933586064ce48ba485580d247ac22291e110aa4c9e2ee90f890ab006402b806923d611148f085d5240620e43f3891510aa21140339143044a1794205800d263e48142da859f0b3609ac12c8337264e45d4311829f0b2a1abc8ce82f707560a2c04880c11fb14c9e2cc859f00d247ac2f28067228620e43f3884500ae0894135825705560a5a990d32710a94c7e99a85db21f217648f0803f0812088c2e992030b6a167c2ce85990b2e1114229932123d63cbc8398069087a126425091f108fe188498f933722ea4c94120830126730a641d9919ca64b167c2cb826b26494cde3108097053e119c95388bf0c0e1f9c48f8646a66b17648f085d324064cce047932f88fe12348f8809f1fb14c7e98f9073264317648f085cd2402167c2ce85971cd2111422991eb1e5e01a421e8043095200a4975817901094c7e42087f7114a20e43f388bf0bb643e42ec91e1007e10242e692010b6a16742cd85971cd24c7c8f8847f083a1394222845323f247ac7978069087a10fc28684990952119c23180930a663f642688041020e021405f8215040d4c7e2ec91e10b9a48042ce8597088a114c8f58f2f094201a421e531da1f20a8c31d8037240a088c2da859f0b36102420c848d0bbe4c7c98e93090486467483982f901fa0bd41d583b322ea0244311828b10aa1f9c44f891f083a1b5c324531f891a10242da859d0b3620e442087e70fee22fc452841d261a13d4271907323fe47e407f84d10a6614f48f880930c4211a298ec2290b6a17442e690f9240a0a8c1818242885b1c4c0ab8356811f10b48f880a9013e45d47ec808f0d9b0a8414e92030bae43e2047c42d23e24c8445287f7108222843f787ff013e3f6499985b5011e4c7c05c442da66610242da8597011e008c00b932f113e228445287e70fde1fdc45f89151242210498e92010ba2172c2e690f924064814111931b0c42192412184670d9a12642ca843d085a47aa98ec017001e114c98e53339cd200e401e80331fb241cc797933181364c42997c4090b6a165c0478023002e4cbc90285d30b9a176c901920121f21884222931b23d610f424c8467117e1f9c41c891f254e181c323532f881216d420e930d09ea138c83991ff23f24cc499791eaa663008c2cd801f09a2068429984cf081216d42cb808f002e003c734843d0a1a126406c820708ca072c45f813302721f9c0bc82f910723cbc22992010ba2172c87c920304464c6c121532f888e4c547975321881216d42cd8023003e027c7ec8039083a4c848f584452402173490284f509c647fc996d1f9265714f426853218b2e008c00b9320a65322fc993c94d113d4c968a182b304c14c7e04f8fd9007202a48ba82270b2e008c00b931f047e43e42e89201088a4c8e8f59321894210f298fc017001e01fc98ec0871e5d4c6e14f82a322ea02747ec53198046003c2105317835a02ea98ac017001e021a989c8bf129a20e2988c017001e0264042930f82f205cc103530d8b8a00f427d841ca617139c07a811ea613171c1868242a60f1c4c0ab8516a60b14cc29e91f9081e1ab407a84bea60720fc980c92710251ff645f894d0ff94bfe39787350f814bf60a086fd02de4bee39592f99042244c4a452f78eae154209dc5d1048d04d609d801102694bd604e80bc811b08ac1178ee881170234006808aa5e3105497852f38c42120c32452f18c6e02a423b52ef813a4bb61598296a5d703ec07c8206a5d321bc4a68936884f104421352e78cee12b2957c23106424aba425c14b071a06023fdc7fb109522be48888aea5cb1eac344895f25c7258449452e1929a22fa454c7e711514b7e41588cf9262233a96ec94d10a94b6e00f8138884f175421352d98822108296bc3ff07514b560a68206923b08ac96948e58fe623923f5c7eb12394b4e196824491571fac45552d1918624fc47152cf8ba20922463c467118e2162966c649117e253448f4847929e211a965c5cf25814b2620885d9084d4b1e3538614a58b08ac12252c381fa04e2463c7f7118d215e423894f10ad09261158248a583104421252bf929a2112126c22b0499202e498880a8cb305440aa80288cab19642cc8654a57b054c0a78028a57705240a38028a573033c07544958c8a02d424a52b780e6098a0f7c1ef03ce1d3c1d88771110a25844a843fd87ca0ff218ac31501fa0bca37cc0b101c51bce37c859b0de54ad695a837706be0dcc63b52b5a56a35ac1b08c8aa56b0d941bd8c6ea5674acc95a837d06ca2e3a95ad2b31ad60d8c5d152b386ee0d7c1ba8b96a56308b415e8292a55f03f435e82f2a55b065c0cd8478a3eb4ab48fa848d23b94ab6243848123cd4aae27a84dd23f94aa62228453089e3d2a953c223047d4a96035806f040d4a8e0248138a543135c27490a0a53f4a7c950802d00623de2950d29f1d9600dc757529f805e00d401d8eb0a53b4a7480d848b251d4a762468489202d) (ReplayFast.packedGroup 6 0x3d401d830d09ce4c249b7d303023920564888814848b1a9434a87c08097012c122536d8f1e1bca9b5c8a7102f223c40b536980a609229b3c48909163b1a9b2c5a10b461d8a9b1c5990b361d8a95bc5fb256d4d8608b81b2a6bf172c2f880c6a6bb198c1f580cf055d4d6e3e3874d0c7e157c3b893598d0e4d5e4a9895512554d463e483faa63f08ac199931ea687170c311822701224c141449339a5ba20e299ac86f10214cbe06387d10f814cb6399873b0f814c9e0b084f302394c9604b8288a5d31abc27980f30dc24ba4172486f929a21ba98fc04f0495062e0c5827304da42fa0c5d14104d243ca0c3c18703ee062a98ec10909a50cfe1f4833e84c308b403982bb04c14c6e1a192b6a6332584432482792aa209a986c21b25e705340c440c78eaa1d4c2d940c38186003c06352ed845a098295bc22d256d47fe0f380e89cd3064429d49218ba222fe025824890ab052c10d8391031121163a88193075d1fde1f7875f0fdf199c3e047e787de1d843e0442380a2108a366c6c702120bca365c6b70b661c1437a442186fe0db46b1423f8b7a0902047c5b5047e48042e885cf21f24784111803f011e10843658242884308fc90085d121f2172c90185cd0b9e47840478421263a3f642cf859d0b3239a414f931b25da4c948ba9143052e0ee413482b51e5e010499d9343040e4aec041408f847e48042e791e10ba217342e59203263a3f64366823f2402173490288410fee22943f7919d0d5e1b2c41c87e7117e21bc2e791e10ba2172c901840921f200fc11185b50b3e16742cd8599083a4d4404784e3265a47e48f884d10c4214cc2348007012e0b948ba83ab05311fbe11f92010b9e47842e885cd0b96480c98e8fd90fde1b3623f848923e247fc0ec932f047e48042e791e10ba217342e59203263a3f643668f2f0fe7010405f47ef847e48042e791e10ba217342e59203263a3f6420490f9007e48142da930d20e60c6c02481d326a204e2366c23f2402173c8f0859d0b32111c9ab91ea8d9708fc90085cf23c217442e685cb24064c747ec90f9240a0be4186830320e6467407e804903a604e2210c23f2402173c8f085d121f200fc11185cd240a172c90185b50b3e16649538241053e4c6c99a423f8fe63cbc99585d524061b2c2ea92030fe63cbc210914300b2179c9ac90f904ee088c993859f0b320a7c98d9175047e0a5c41c82ab0fce211412b46cb8fe63cbc210914300b2179c2fe935921f209dc111931f0e864c9c36691f1240a16d42cf859b254e20e43f38845122a096499c83370d5e21548ce82f305ee0f3c62586cb189910863f98f2f26b243e413b93270b6a4d6c2ea920325da4a9c41e87ef12421ffc41c87e7117e1b348f88621081a4c7c902859d263245d404b92f30eca1da48ff84211fb2121c23480bb0a664cce0d385788843013421052f38c421924979848723fe3f640269332a6334d6c2cf859905664c6414b52ed8b3e166414f931b25da45d29adc7f326563cba9acc7f31e5e177499547478eb21f023a1c7470f5e1d0a993c03300624c9c8f05357894211da366c6cd0fe63cbc2ce859908ee128422691eaa69f4cfc41e532d89f613d4271907323fe47e407f932c8d9b1fcc79786cd2657114c8f0532384ee4a9a366c7f31e5e027c7ec802d015245d43668227003e005c98f92050b6a16742cb85dd0baa43e490182770c464a9c41c883d0fce1fbc48a8921268e47fc99591f9081e1ab42ca85e526454cae2ce859b26554d1e3b4848f0c914cce0ec80c68fe74d1c99992030baa47849a787f2a65b16742cd84e326594d3e9a78fd9091647fc9aac6a126a71e4432a534f801e027c8f880c708fa07648ff5347a666480c2ea91e1011e1fca999c7f3268e43e42ee933323c14d2e2ce859708794d1e3f985fd0c764c7c11985df001e16742105339881a18842ca48558d5a1abc8fc81092339204e3b484f90dc11fce98f920510aa4d1c87c88130b3a1fcc8f0804708414c962cf8599053e4ce2982c223006e0a8c12152d38c42191a409c59f0b3a0c341819073233a010c07e80288fe74b4c98f92050b3a166499288390fce237c3f9804100863f648398481091613ec8f891ff260a11e23f9d325107e1fcc409934721f200fc42a931f240a167c2ce802901de4d2c83984fb023a056c042534b81de20e43f388df08124c7c90280fd01fe46748fc86af09c612f4280934aa64b4d1c87c803f044621542da824104864c948ba829d1fb24d2602080c0a5a74d1c87c803f0812088c42a931f240a16d4969804100863f64839830d261a22943fb88412612090414e932522e94b4e9a390f9007e088c42a931f240a16d42cf859d00524d4445188a50fe61fdc409884125a645d49928241061a4d22969c03f269e03bc14e8fd925a641cc05e830d09f6069c08f534f8446090c9849349860641cc07e919ca68f21542cf859d008a00a42eb92030bba478498f92050b6a4d1c7ec848d00724d249a8934f04894d46204930d083a41cc27180ff23f14d3e17c85dd23c2175c901848d0b3e1674022802901de48142da8599113e22843f387ef10de248418c919d04521abc17283ab053245d49a6c6230542191a9a5c59d0b2e111421f91eaa69321542cf859d008a00a433d824501060b4409292bb043606129a3c8550b3e16740228029017a)) (q (ReplayFast.packedGroup 6 0x4bf629392fca5df41249da4e69805e4c9a409c5bf102535ae2df93468df3082c37c4b8f8af64eea4b2c48726f9258e246937a8fdf1d543f7496187d64e524afcb8f1ad52556116935e92a70f949a8494f84464dc24a6c40926e925161519342927f189499249398af639a2498c03b261108fe111823e9227010499d49118082021a482c22f25dd0abe1f582ae8517089c145428d844e0a32144c227051111ae206846a913b084c95c434187d20d0212cc22504b1095e112825685630fac15842ad87d60ab2233c40d08cd0eb61f383ac8483088c120423d844608f2121c22304850b9611482e487f70f941fd43f987ca0fe21fbc3e507ed1076204841c897b103c25e4431881610c225cc40f0971130620784c08977103c25d453b8af614ea24ec57f093914de2bd85369137227444d486d913a21b2429c89d10a5208e44e8822901f227440741f3922607ca477c91311dd20b6489882c91a3244c46848db9226236a45dc91312092036489880c911f244c45d482192262082005c88f0015210e44788429007223c4014873911e21ca3fac9110fe92436488890c9003244440048e79222239a497c931125d22e649888b890d324c4434486192622182428c93110a123b64a288ec90eb251443a48f5928a23d245bc945116d249e4aa895291ff255447f48eb92aa23aa466c9551199221e4aa888690bf255442f491792c2245a3fcc9610ff123f64b088fc91e3258447848d592c22352442c961110921de4b088769237249c49c490b924e242a441c9271105242649f8908918724fc46147ff927e1ffa47cc94f11f122064a78880922b253448a47e5929a1f9246fc94d11bd1eae4b287aa9233258c3d5491792be1eaa2cac9170b29245648a8594906f246c2ca4835923216520f9c83703e520c641a81f28ff320c40f9400b8ff2002a3fac7f500151fc63f8800a8fdb1fb400547e98fd2002a3f2c7e500150ebe1f383ae87630f9c1d845398af614e2283c57d0a0d14262be8508893715fc24d449f8afe127a232c40d08c911a6206846888c7103423144bf881e12fa950c4f125414f2e11793ca884b1044212539f845a4e7a9d3c417274d4c6e2fd931a809708ac02553778c4a4dda98ec6c726394c162e19304a7ab01a49a5484587ce211209dc22b0275108e2088422a7a7013496053d180a24b62161c3f30585091e1158246852708bc1494297845e0a5a14ac22f0529107e208841e88f7105423d4475882a11d2239c41508e50c56118831486ab0fc41aa435987e20d621adc3f106b5132e20b84ca878b0fbc1e24263845a098a12fc22d04bd09961168264853308bc14c52b181424ac2177c23105dd0bce11882f289a7105c26944cd882e133212ec22d04b910fe209843e86a70fc41a9435787e20d5a17bc23105ed0bc611882f085eb08c417a429b845e0a6a220c413088110f6209843c8873104c21c443b882610ea23bc41508ed11e620a847889a3105c26852ad882a4ab28a7c395229d4e461179390a63f176c98f424b8456092a366c2310d9910b61f8842ca597013496553cf80a24b228b2c1d7026920764a2881c84c317ec1304833906607ca821d043209a459427891528c27173430985a30de1213e4a2884ea76305349d8818291ef244c47b487b928a21ea9e6c06b040d458636f88a51275411e8239160a7970ad40508296a79317e42f8873ea78f192c32685b285831f041608206a78b036c06b8028a78700542ce8248a29f0fc4384814b06ad412682484d909e613bc8405049a092139c2719082a093427c27d922a899f105c2675043a086453c27d9048a08713cc2779042a08f4f0c82384fb22994f0e27384e320854f060c781b2a77f139c91653bd8b96185a417c89d105d4eee0c98751096a14e2212c04708494ee633486670b6531be1f8814b06a5250e4a28942971f2e3c6378b5506d62d42637c38306e231ba5c7c38506de0e045c753b78086020a805c47f091a402a9b4c5dd26d14ed6845923b09b648ca9d9d0151f26136c80e5287a16249042729286a7531ebc3da8792899f1b1c2674d6b9ad64ea29d8d2b7273e4ebe3878518a2c341348b084e522a5133e08484cea75b012497a53ab83ea07f40c0485b911e216a6b5cd6b06fe0da463b4d6b99160db46b553a9972e2d741b38ba2a74f03fc26853a5a73a4e7a9d1c04302664e8600c8082a73f019c131539d8bf217d43e042e384520b8a9cdc41701fe133a3f7c7d30fdd4e6620b84cea72f104c2f7843ca5c708b42f8825e90cb4b8c4325395819e0ac29c9c59504b21fec48d53918c6e02a414c538f8f8a1b443b7538d844e02441455215a71a48dc2269214a6430a84990538d88a6111c92a538b96962b140588b74a7134e240b281611f014e267ec815f1f154e1e6ae8d5926b63582802d005270e3fac23f9020a70f40149c3847d1fdd231e1508091090e231a9c3c483200b402480284891fc94e16789905102c245d2959d2b3270a4e1c69583831a5d4e1e1b483711a854e169598b8b16fe0dac5c053838f6a1eb43a25381829a145a9bfc3ef0d721af41e248c7881a18944639376a6fb1214240923ea6f700e49ba537983ea07f40c15377844e025c14553758b821072990c48d0b82188c2048227012200e414593210839229648888a4a6e707d40fe818884971774029824aa6e3) (q (ReplayFast.packedGroup 6 0x536e3ed940aa9b34fb41fd54d7831e1d3c1d754d58502510aa69c87b111153462b5895c9233221c48c54cfa57a00a41748356a99b198434354cb9e66058483c54c9a992482c38f929aa9931c6c390920ea98f4e441178555014a067414c85ab005153163018cb6a98719043ba54c182ae146aa5fd00512ca488c2469276a97b041c0818206a4e349c480d8481247152ee321863f1a1d4a7694e9234a9730e5c0c054b784221f241ba83faa96b0fbc0cc8206a96701f4a36549d828a5272a58c8871125512e35e86f4a6c306442ae936090cf1d44433461b84161f1c059944a8c3318642cb861aa3ff082c406882d23fd518ea3180e8a7b74f6c0d746f18ba61bc2a57c05904b152b603e816ea95718d414c54a9821e08240d954a78e9a1dc2a52c82110fd528e16a8844a943055c28c549f829a14629aec417082a153a433c28126ba219c1d8549d8e020cfaa4dc019026152669f581aea92f1f1c105864101624dd2a1ad43511b152569f380eaa92720bc0da5491905a2232433c88710cd25760c7874f12ba06d2a47c8bb1119523640188a6a917010c9be8028a913011c96c5487903a22541fd54858bee10faa41c14b030952062cc85a90de951fe2ed8246a8fb4b14123947b801e166414b54798b9a1bd2a3bc20f00f603aaa3ac3fd036a51ce4168898a8e30344074544b8c7e512aa37c5d10c2d06560ca8197005151b609f816e91a7203c469546b901e22f2a34c6bb2735519e303807f0d0a4dc40765465840e0d341615463901620c246bc8ff11ad4f7e303807f27bd5186214849ea8bf1f24a1e545d91aa1272a2dc70b0f81516622f94578cca1272a2ac6c10f81514e33282aea8a3013c126544f8fd620eaa26c7e51072090aa25c0cf0cc64dd2a24c8b708b1511e06780e8a88b1eec1615443831e1d3c1d854418f920ff43b8943f924e224aa1ec213016a350aa1dc129024600a2a1cc65b093d50de14083b0a86b23d4284543380fa03aaa18c04d25b150be40e8808a85b079c6a1542b9086229aa14d3191009509e1018180a84b1d44a11c45f0a75508610e8586a7ef0fec7dfd3f102dd358695e83589ab3035424f4d578ec215526a9c14b06ad353e0678d429a97012405f4d4387fa4fb40744d35904e20ca4aec771105f20bc4ae4d2f9f7e0a8c8c74d13836a334e9ec80e898d707e410181829803052c1ac4b8b8be22c2603392ec8d171a2c63587df1716354c6008d430fbe12bc6a58b091a9e01fc10980d101d62014405931911aa225c1fb83fd06ce099c3cc8d2f12c2127424f83f11a26117c215866d1ab2355c3ab87130f8130066a983d718020f2c69a818f19a631ac6a58b09016e082c03f80ed100e209c9fb81b49aa7354c6b0541f8be24bb2a07c5d5083d354e3458c6b095e2c246a7807f01a2354c6a187c90426503a9bdd3ed07f9354e635868b1a962c242578d4f01a2354c600807f0792334c69a8645016a039c403885f054e0a049bd4d5380fe15ac10580b301ca201c4668d5319a550763e483fc9aa719146a940e3a7b2038aa0dc5d7048d50660cd8552a823198424e534380fe03aa6aec5fb087d1f0e03f94108d17352c34587c31aba1f543f18d611a8618fc584821307fa224c44b8927125e1a1c3cf93430ee14ffe9a78648a70f068c3b085528d174e1c345940d18011a2e6358d5d0c0e352c6698643016e1a14499880d1612082c9ff46858d161e6434253879a9631ac6ae86071ac218fc3e3868b1266234449589272832300410c93430ee21e7c9c385750b0d50666ae8d610c7e15ac66980b71aa7125c20d8d52a82f0834a0ac7cf07f9504e3cf8686a8230344a07c3fd01d64fb6406889897172e2c9f6940d8aee502e10c8586a813202c0755403925e1a229fdc18f03694fb660093fb171631ac584820b280601fc6a993ed100e209c4668d4b0166106c0da8493031a064422e8d59280f1d5c2a954058856127aa01c20b0ae6352c6ac9401816606440da882b10164ffe03f80eca7fb226c49a53fb9a964fde2b38d52a74b01149d253eb904e206a5c5cb8b27d635829f8c82111314fae6a593438aca354a5c5d3eb27e22e2c6a183db03320fbc6698d610f920854584821326860ff49fb937d1126021c493812903b615d46ac8d4b0e9a19143b853f9885611629f8d3eb07da2e2c10a8b0926864fdc9a393f0a7ef07049fac04127e74df404353f1a7d62c249a18b8b042a2c249f58cd307da161c0e28d5326fa352c04380b50836011c7ce534398d601fc66993eb171608549a14b8ba7d608646358b8b01024fac6698b0901164d0e9a1824b048e4b142cd85db0022013c2c385751aa613446a5841b25dd4fbe0c8874d096a14e29f6c0ed0166352a9f5cc6b1ac23004584807f19a602c410580ed100e217c15486451a954fa69b880eaa7cf235440253e58cca0ac29f1c5f1273d4f864298934a7bf03ac9b88688a7bb06d49edc0ed27b3202c41553d791ca228a9ddd3570ee14ed61018188a763216c41b53a58ba209329cac07b016203b29bec06300ca081a41ac7f510694d0e77c81d926863ac28ffd1ff03694dee1628d12a6eb03a43439371901e24d29afc017010524e63a68938a6a303440755347808a4b129a1c0b51a954cee08486c705e94c9e006801902710b061f982c0a64b08b49d85309845a4e92974c22925d1) (ReplayFast.packedGroup 6 0x1ab407a840f0fd209c413b8f951f323e9c13192ed04520cdc15982e31f2e21bc4398623126e20dc30086de8fd31ab407a87e9023a204498088df107e12f411f88478a0210fc2268f9e8fd31ab407a816120363e8c7e695a504825614420883f0a66205448d930b0dc2204c0d3876504b315e480b411f81ea166c2da859700560044006811f1f523b2413b82591fa21ad418082411072237c25e8501087e11347ff425981ea3ea413b95371fc2409c12c831318c5096613b82f905e60bd419b834307663ed47e285e700b20a7c12c9591254d047e07a859b0b6a00ac008840f023e44cc7bb822304ee54dc90788c723b23c6417c82f305ea0cdc1a183b322da465c2f380590122096442387e89e3344cc1118f771e2354ec12048c784ee00aca868161252d047e07a859b0b3216d40158011001e231c77f82a31e224c1441c8841107a237c40a933f023e069c0d68f711e323ca4ac2853308f215e47ad87650c42121c3244f1981ea3bfc9828841102a047c78c83131e6a09d477f82a318853c666a380b316093c4615182f906023ca48ac82f51e220eac1d9826b2b463c628acc2f9060e0bcc1a18f3480ef024c24387e500ee02e2456c8ad0975231e2cd85990b6a165c0158011001a45644638487223e56642269116918f03d42078a79089a445c21e843f09421264280911f0126188423388c9118a205c00588e500f212f408e86b521e20be424c82f507560ecc86f88c70942447a8acc0f500560044007800d081e088c1518277254e54dc41c92e111be54ec17c83012312000c02c805b22b210f421f84990a0212f425d85930a6611e48ae91ef890e119a8acd1ef237654f48ac515da3ee470c8ae953d86860bca8c4c8df257e00ac008800f001a103c3f28091012654f417982f5066e11348c4843f0a0212f425d85910a66096423c915d068647da8c4c3b3231154f6007800d238611e429984bb0a0210fc22691baaa77210440a811d00f254f4647528d8b3616d42cb802b00220034ace953b251a4a52a9cc2230056004417c8301060e56848eb920d06860bd48b583b304d201648ca9539254d4a3607a85b500561ab4949912720323d9c11182a3061a569449884bf108220fc299881512364c2c3708813034e1d942bc928cab4b0c344748817108604740408240ab3b42cc85a903b1dc23e3cace8501087e424428190aaab3b42acace843f08964242ad1c623254e4ce49c6559d8d5a12cc85593072b3a4c1441c883f11be246c25e86df01ee1c7c83290772b3f0c4c179559d85f20c0c1799064aa7712ccace843f0a024c1cad1953b1ee6567c94d55a3a04a3b14acfc1612b3d54ee07a95a302c23dd4a9d8efaab4703d4acf91312b424dbe9b79304ab430be418082f323ad567e07a86ad097a23a440b811d05f20c1418682f321d95676ace8ffb2226497c9308f4d054605844a7559d81ea140c2258f731eea3bec762953b8d5a088c15184bd2a7624c2acdc4db09b242d2a60c713298156662cc8597094210f4acbc01708ed565601f8242a59b024c3108487259a119aac9c03700623ae2a25c32128955646423883aab0f0cc41f783ed03ae561aac7c6bb2b1b14f49d34255803e0302129c22504a6095441a558b83b2030aac4c20d28e9561607b9584ab0f1e3c1ee55858d6a12faac1c5d30ded560644d894aaaff0b944398836812b1f34393894b11360fea02ec225012a0174005557d8f1e55ee19886f2aaf34afc12b55778c46191aabac017018155ce2d1859b0c2d54ce0209532aae3166c2d48656a74300449d0556f802255b600f80beaad70fcc1f682ceaad30a8c95355678c4635aa9a7d34f0c8d22fe0b1811c8bbb177445f55658d764e62ab1c62527624ddaab0c3710706335aa9ac2952a6a0a4aaafc5a10c9d55763f5860aaab7174c37785a90c9d556697c816a90cb53c44328960aaaf0d9c6b955558a7a132aa9cc0912a71554e0068019026d55463c686f6a89f513c305554f8c6e02a414d554daa7612f2aa5c031060608faaa4c6231229551e3128466aa8b2eb4aa0d5411add550e2d08476aa830da41b88d8a915b23944564abd957a0dac55f550d81e60c04a86553f893219ec258553d907221043f28815015e047aa9dc8e7108154e63fa8840aa6f00ec183815f2a1954d62d0801704c954ce0429531802e02faa97d473036554b62e692c6aa57024c4208801017554a625092f0aa4f01a421f5525812e189423455238bb2107aa90c0930175547e3c6951d8d361952a8dc71b09e61b7aa8cc5cf083d545e315864e8fff1ffc05c4d699b3e0dc46b447ab90da1eaaa8ac295052616640078248aa2733ac1b48cdeaa23024405d47ff8ffe20f2951c1d52545543e38d868aaa1b0474981823eaa1700ec08e9303048154262f7843eaa0f03fc09b550584861b7c48d883eaa071764212550187e60fb416354ff98c60d9c69d54fd8b9e1092a7dc6a7059d53e635d93a6a9ef01142ed824ca9eb0fc41f994f380ce0972a78c6630d0d350e1098d428a3750ac95344c78b4610f4263851aa9df105c5328a6914da29bc53584b508be156493354558d8a5152a76c74f0ee153ae059820b036953a62ec93d2a9cf08740a685870f5e1462a72c6fd0a461c8aa2bc0d528ad538e2469082a9c305340c154df80fa3cf22a8c1a30ec21542a6ec7db0e81)))) (q (q (ReplayFast.packedGroup 6 0x17602e959b2155017602e8ee509b23b7202ec5990b6a017405781a90b32047c26c909683570744103411f88ee113426c84a1211d02be05790b709b242b2057c0af207e136481c40af890e188413b82a3254e20e441e92e1267e01de069953f0c8d01767c984d91f15002e2cd85990b6a165c0158011001e003420784b3251a002c02e80771f223de47c982230d5a02bc41c92dd257e237c08f81ef1f0e188448a85e51f0a10fc28081ab1efe07cc7be9377260e0eac17b41f38b3600441d9930705ed07be23c853309721134280843f1f09047e13b829f1efa0a5c15582b31ef6179c02c8256815f09dc2cd85b52a964a9c11f8f7f053e0be40578f7c80ef01dc08f41ab84ee1ab407b954d2a95047e22a90ac815f0ecc17a40778b3616642da8597015e01dc22a903880ef047c03b81a9a13a11dc250815d889a424a03bc27705464a9c41e933f1082200441c92e10446103c0498621090e01dc0d484b708d1047e13b82a3254e20f499f88390446103c356811f035211340ae41a98c42121c48a85ff0c8d0576356827705464a9c41f891b0966423421f9307212e0bcc38d82f90dbd047e356827705464a9c41c88df08f214cc25c8501087e113422a908e815f16642da8597015e20e408f82772ad1047e81f902d0d5a03dc08f903508ee12842269032823f024c3108487089a40cc21e843f0932140423392d1097902be2cc8597081e237c057903f205a1ab411480f72b0a12f4299850108f210fc81a90330126016c3f240af91be16642da840f044609dc15192a710822004057906901ee561403b853308f24272057c5b525c216640578303023e113482e411f8b2e10f4acc849920be034e049862123dd02be35682a304ee4a9c41f891b1082200411186df0e36418c46f840f01ee561403b853308f2425a02ec59b0b3216d42078ee31d963b9475782a30d5a01749828839108220fc96e88df1002246c37086df0eca1da438e8edf1da602bc76895850a6611e42bc8ed9034e024c24380ba815f0c4c17a83ab076601e4767405d8446166c2da82f906060c247688ed305e60bd41a183ab07663b3476785e70c464ec403c400b8b3616642da859700560044007800d01ea047c356800b00ba3bf475880af11d2237c42d893701a60be41828eeb05ea0eac1d980791dd1034e356951b1ded02be20784bd097e1404299843f08f23bc477985e5012618842438a79085e20d202ec6ad01ea103c111830d00ba3b1c05784bd097e1404299843f08f23aec75e85e50c4214d42ca8ec312364c04370930b0eca4cca057c30d044623a447288df108624dc11f89310dc21b7c300863d0b29017618686ad00ba23a446f8843126e08fc30486de80bb017435680f5097a140421f8f4f0a063da202ec30d0d5a03d49828839108220fc46f8815123612fc98586e12a36204c29981a70eca15e47b2400b8d5a03d42cd85990b6a165c207825900160174111830d04ee090441c8841107e237c40a8801123612fc734930b0dc214cc0d381ad0eca11e42bc928f24da0a8c03b405d8d5a03d42cc85b50b2e01740698305015e20544738e691e21034e2cc859702ba238c46181a9090e439c23b84a101a506a62cb844d21ca10f4acc849921ce024c310846682bb12f4280843f01a7113487240af92761ab4a8d80af1022237c79a40af92761ab436f87190e3a017437087672a3603d4207930b023a06a40ae8f1111ca43ac438822905c60b9430483ab109202bc2f3805904ae165415586230536436a057c859068221e443e888710d20ec431182a10122165414487f10bc6034c158405d8d5a03d42078e491c8e43bc18280af05c60b943fd893b0dc2546c36f87c50e9e1c6479a88e9102e4c2c08e81ab035206b40ae877112ae256c43d81f303de017438e83408ff703d440a8e69225102be07a8871102a239c7348f34801716d42cb8847001609e413880af21fa3dc486640af84e209e435680f50b3616642da8597127a113405782f50ff60d0c97690f505560acc21f959921a6140487b8227054224fc25e88e710b124f62cd859705e6098c3fdc313217902be1388279089a103c057885911ce12f425f85010a6610fc23c893c815f0eac03c80af06864bb415990d28017165c2da88470d5a03d42cd8599081e002c17c830b05e60bd43fd88e9097a12fc2808533087e11e4226893d875643d488a910f06860ecc24390c121ae29e42f382a12ac51fee1d5833710b61fec78c80af068643f403c83b321a502be1d590cd00f20ecc85c40798c460a849c6400b8b2e16d442386ad01ea103c0578937127624f446f8815097a4c2c08e850102be10fc226807921ea0c4c00540af8b2e16d442386ad01ea103ca8d86df0e3a3cd447488172616047403c800b0626023a005cd47147a02bc0054f358d5a03d4788c4bd0a0210fc463c44d2221211e07a840f04460c3413b8f108fd3113492b42598d5a03d420787e9118e211c13b82411072210441f88df102a246c25f8e6926161b8429981a70eca158c12c4847908e3cd413c82711f363e547b8c34304c5211e35680f511d2211c25e4f35881e1ab446380f5102e1fec08e815f1f36567c19b83431f2a3c662f394ae918f0be4186830b05e60bd47d38f9b066e0d0c1d98f951f2e08942f3827100b2188c9c947e98fd20c141868f988fd3) (ReplayFast.packedGroup 6 0x57b608295ecac3308344a95617a52640642469236ac2b52f426856138322524ca535611a4ae3da47a784431e85495e92b921b089648e292bc44708a2495a29ac2330a6a3b941808f28a6274c4c23441dd87660cd20dbc1b703ba06e20efc03b254d05c63968949104205b60b881df02d9583e0f281b2ac1b0f1c14c4d9f97420df46cf560b80de098a5d9c5230a522ecab04d20b1e66114c8f356078c3258161ce808aa7ef08449fb5117860a40aa819d11720660c14872556d813655b288ed10b1f4e120488e560386464d1ab00cdb10c8236d2affc6411b1957f60d183c4abf701cc97655e580de5792afcc6410c863262afbd58b2816030a97dc6ff25f652caafac5351dfd57ce1fd95810e5545b6368916ca5533d9c9548f3cabe33d447ba84451e8957be0d1819b07c157b61da82f4abd7190c05b845f201154c60069530abd30dd461e50bb86fa30da814d029060a42eaaf3c6f30bbd55b60e080bc90af0124ab6425790ae095aaf2c34904c55126af294491dde110c778544988961144880535f801e4d7a46cd44911b1579677b9107088e4442af1c8f1116557861b58b64abbf0ee414c55dd86e20e1461c55db99aa18fc66455d988561422aebd0251f1e0c147e755d581fa0bcaae9cc3918960dc45a655d1a5d604c2ae7c44d08a6486aae6c71d252d55b60e9956d0261572ea5e84d2ab93044c5f355c780d24e5a881c94312593e867d09103090e3e727d0c48d08fe3e82ae2c09d018149f6923927d0902409aae1cc49192a191465a55c180d210f2adfc0f32a6d569e00b8296a6df00dc9b7539584164e5236cc5bf0db14c8e01e9322a9eb0cc409a48658cc62192a61c7c7298552ce10794b29a9f084c6a75309a9ea4c22974c30525d155a62f595a69e2f172478b52fd8b7a4bf2a5cc0372ad151d601d9474a727174c9c94f1980723c623a3c3ef0e8d178e11185e2a8b3086ca5c542581aa51629f7c193284915762ae93eeab6f0a84adb50f7806243daac9c03f2b2556f6106941c92c7087497944098812258a49fc227127d24c61118930ab77011496755b987b60f8c0cc83c4ab6f02443118288ab6b14f423c55b3809e075c1968138ab634bac09c54a18e265282ad7c5eb0bda1f02ad6c6ff067d56ae038843aab5307f40fb81da898f00640a884c6ab4f189c2e585b2ab4b17cc21e55a38f7e1eec0aa85192b4301b4103559fab3e0c0c1809092ab3f417418691baab3b56748eb830d20c95676181830121694f369ce826302924f324d2d45505e9268e4d189a50b65566e106821304222ad2acac90911c530ae5a5811318555646ac895951a76043c5cf5595822e04445c0559196862fe40898c0eab0b0b5418755678cde16caab1c6410f8e1a1aaa8c0d10cc2127aaa6c21f0fc6161aaa5c0a70a8a11e278bc03f1e2d55263e8873caa7b0e6c0c2553b841a02c4a9cc0d119a64feaa9bc6af05c50c5e18b82f2aa370e440c2550d860e30da9d6c1d327590ca62ed8329048d53fe35a920ea95f176c1978246a91b174c3169392a8eb0c1c120545380820222a28c32725ad50b6020940d80ce021aa01d4ff1a594ece19794f6915f22bc42053938f1a194299ac1d31a9509260228248a5eb010497a48bf81ea136c45f533389ce1b7a991c4e51e314c7619494f6a6170c8c12552fd84ee0902946c6a1059549662e99550a41f089c2db9548a3ef0cb402551ef85e60f128c4c32325891b663b486d8a2db1b4c6ee4ecd8ba61e34766515d883a523405d5159a5c2034a887c32502fa04d287bc5bd2645439e2de92a6a183075c09c508f86121a2a846c04f123940d607e82f49f6b1af407e832105e93e162e495949eff5444a46894c884f01342134f71854254427b2c38525f93cd62cc82989e33120420e4f17883a50acaca4f118542559a775c3b307b53b7e1d983d88a3700fc28d841c9da303f409b4ecd8d7a1bda723c0d528a5357651e83fa92331d4448c94a294f30ffc1684a3da806225a49ed43f0edd0226033808891cf019c021817d0109221e07f84cc90fb105c98e48718646091a424c30d04810e8e1ff83a2908f0cb4a28481780d210ea3fdc7d528191fc62b580b304161f1ca1694748ee301cc6ae47678fb21d123a3c7d30e8d047607986af060a047499a82e48e3352f49cc463d8b72546a300c81511ce047429384bc8bff018412b45e3854624c22cac29d1e2d14d629a8303060a3b2a29aced1061a3baa25bc6990c9e16843148627265a4ef2233c5a9053110be1d993908687017420f434187fe0f6a12cc7570a9907ce316865283df1a8432941d18c5611da0d5c5a125d9047e31b847880bb0134023805300a200ac00785d90baa173c005805d09b6139c7b58059801e00ac02e80590966139c9d94059801e00ac02e84db09ce44ac007802b00ba016427384db252d0166007802b00ba136c27380590b6a047c13b802b05464a9c41e933f10724b8403b9272835307140d540778c42121c03b411f889a139c26d959924b1016607a859b0b3216d42cb840f253644c48128f75054654e402c40af8126121c05c4059801a047c982883911be4afc11180f50056003c20780af22d601643f280910126465493d84790a6606a415582570b2217a426092610a0210fa0d4c00f052d02be00680ae823f09a48b580afa5da0aac15989452329)) (q (ReplayFast.packedGroup 6 0x9bc7764f0dae1609d41338f0cae175c2c79850cbae2609e4136827321955c4e8a290bd04e243ea8a2c27704d245122ddc5c10b7644bab88c5bd0b861724921570f8bea4bb2b86c5f505764bb2b85c26b1e055c26b8484fb09ca47f2b84d1e909ce477ab83d147053e44d2b82c6af0dc15c0e02496baae031ab437056ff8a4614a454c56fd8656060a2f5c5eb2df7172c30a56f99e5e43e41349142adef450c90082711e5d5bd61ea82c8ade718243038dc4ade35bc4138827721715bc686e8269226d3ad675a829f1d615bbe14f8faaa3270a748c945959d8e165477e4d2f853e34bab76d03902be43e2b75d2bb03113d8e26b84ef1ec54a2e9459239248e1364918528badd6135c277928aadd74a5c2719280a7ff0a8c9ff56cb8d8e5b2ab74d173053e43caa89d51316cd28f63e78a3d282d5786a8995e116e95b4e90582a321f52d065a096d29117222c4348e468f7f1efcb73d4bd09992e8637e8ba096830e0c5a056e58502391ab71c6030d11428685084e321095b861b5838317215b7e3e78686adbb233449556db888e3feab6cc6eb0e7d5b5e3758740adab1f3c34193fd28295b4e604836916955b163dd96c4908b2114a489360ab0b21d4ac256ab8ae6489aa5fc4471fd149ce0fe820301564aea913c62f094611ca14dc7bf0c620a6cb5580a1040d401680e848724e5259680294bf12ca123c2459226ada314bca5956cf8c7e53b2b66c1f70b0d50662ba94188373043c0dc4acd8422082456656cb82121342b64c5730f252b16b648ac516360df455f4ac586ea0ddc56256c98d162c041c18abaac530184b1456c78082021255ed6c7157a0e0c1b88b0cad8f2c6c562836916215b16253949ead873fdc226901896832d0c1b58b40acdf00dcb3756c1a3d6480422291e0ad7f11f42459006ad7b1f3c1fd56ab814a5aaab5dc0ff026542262409088ac7f40f418290eea39b1af41794c2bac7e30aa6bac30320cd2e863e695f2805f00b40178f8a972b2e541b58ba09ad335d46b44dd5a4ae3da25dfd1cd224d2ece5d985250a5e14ac6ea4bb397662ee428e8bbead5718c414d4d9f9b3e3502b47c5f3087158feb1f81171771538e3699659177551ceab094e2a2ab179c8aa4d9b9b36148cb5541b9ad1e51cc0dc56b98c5e11dab5bc09b0132081ab5ac00d001e0382b59c105076a0bbab58c06d08795abe3188296ad5b029410355a38f621eeca4f95a30b0d5aae28e8d949b37366c2948d8eab4717ccad156a98e3a3d9ab53c4531d815a9600f8132ad2f0dc4b4b56a3870614b40b556a1802e10f2b4fc63105295a761929164acef050437e852d06fa59dab4dc6032525592605b9648ad2f1f14b4b56998c82190c6a65697841214b408886cf2ab15a560888c62ad2717ac30a5691803610f2b1dc0fd2545568eb1d95a2ad1f08341fd46798b4616a433c495399ee33bc22f8cfa82d70444108856912a6225444c881d105a05aaaacc13f0dfe5562b46c3750d15595e2b49656ad17044420d852b21055a260248130ad0f189c328560f845a08c41aa416bac1e05aab42c5eb0c21559e33995668e4f1f143678726ad072db428e8b6ead03429426b9088818b005401180c4acff068c1ef4cffacfe2dd42958cfeacff14bc2948b6cacfb045c0598f92acf7527cae08962acf3480c8f0848d1fb159de08986d32ab159d60248132ace7145c28981550879558620b84130a25544eab09512a1d70c148754d059a0a148c28e8cfe9a0b33e42948d04ace3444c2239108acdf170c953543581a250d20b8c11302e159b63018609189105c63698170acd752645b18b6d022e2ceaa71c6590a311cb685694e31f151ca639687970e51568eae08439087a538400c95a3037e04e2b34c19b09a1599e367876eaccb1b4c3688ca8acc7123c7f4563d8a3258f4289566181420a5ab2fcdc90da6353246bd3ef11ae5092b2ec11317992fce089811117e5596e06a9435828a50d2b2cc6cf0da22e12b2bc76f105e06cab2ac6d70d1523be36886cf18c513fe2b2841b02261b5c3b984ff11de256ab29c5650dae1dd2b1ac0b72c6950d621587012869206e2b2841b02261b5c40d816aaca3182422d564f8aca593620d8496903713fc475881aac9704440db53eba7d6059aaacd5590e4d24662bd8918ac931f1436886450ad606dc4178774ac8f20344465645803e0064070564385ce10b2afac15706b557268769033089a14d2acec1450a0d2ffeae4959d17fd572608781111aa156760898c28a9335264ae48bdaa933043c0888ccc92330fa448c50edab3a526487691308a6b14d4afa5641878e0bdc19a50ed860a0c34876563f82b6043c6155435a86a127aa11c191284535d61c183691ae958f60a884d09fd7106c2b38feaab3f14bc0a0959eab5b04fcad6563b801a10f2b1cc41b0ace125a954c10f2551567e21586fd0a1125064938940a933567481d5033ab3e40ca954c209293205aa2a9c5730aa5485690a92a8ac6f114c2269100ac6b043c0db5633807e1072b18d2eb02b158be0828206ac5b112490d562b8a4a34127ebd1f51fbe3f4c23f8fd6ac5317a4218562788fe253297cc16f25f21c9ab12c15706b1588e01f8240aaf355e441c5621a0463fbc2228ffcac3f14a4367872cac3b3dcc921844724bd17fe2f485feac3749e481184812485473685583012399) (q (ReplayFast.packedGroup 6 0x130c3859672a5f70dc497d580190d61f02bffc1ff0aa9355e0d18d56affb004c0128132ad4b003cb5245ed8bda1c2c2d957fb856655fabfcc4f51d395fde23281ad118a242c2b748fb908623eabfacdf709e6378abf9ce2f09e63a72348c4eb09f238b2312c6910f81025e2bf857b012e189423557f183ae0c6c09c57d5afbe5f54aca57ef8fb25fb6383873cafd7011cba657e9927e5f9e15582caafcb4b3436b9304afc70724b5d57e1834e030a232c57f0af61192acac57b2fc112e62bd857d0d5a12e22b6c57b0afa1ab426f856d2b2a12e22b6c57b0ed2137c2b653d7813e00a24a6c57b0afa138c35693d712995f863b4856ca7af4f5c25c57df8afe15ec3108462afbb09d4a3a446581261192bedc1ad0add5f662bd857d01ea12eabebc4652fab4b8448357d381fe00a2be8c54109a21334385949e88d3188423457cf8e2e1b3c3799294a763089c9d857cd808a5032ab3c6e50dd2559abe5c3f10e121f0297dc52f25f53d96107807b1ec9047e054811eaf8301ccbe057c98c1e18342d9425580220952be3c01300420302132d2a504c95eeebdd830d0606416abe2d3d103b559c60f580e4ac6f3fa47fb844520313bbe77796372ce15f0e56b807d169d5f062fd843c9ddf3bec77784451de15efe040807f15755ef68768449206552ae1dd94aaaf7740c418290e2af7316842cc8616aa0b5154178548f8ea2064c9f7948f076152460c79443292253aa791c5c72a093c767918f1d08863c6abdbd7b715422acc3698a46af6f595454f86d1147d59563679654af6b0644a7557b38d861afc3e057b19b6a351c3688db2af5f0c8c09d57ad8be2098abd5c20904162b02bd4c941271d5e9e35c86b70f815e9610580b103695e8e2ed86f6af431d641e2534384264d0a9f2c0d527c95e7e332825112c15e7610e87d5085a4c1c2c385732d955e6e0d99799904e224c1fb57978e0a1c0c2d9579587f607ac44a881d2959536610994d8af2719049055205a3f2481427191e0af23052c10e8709229e0e540c28fb529b95e3e1cd8618af1b0e54600578b842601eca6cd4d901d50b5e16b833ea95b083ca565789809e4b12237c46f09595e1e383821f073a5e160a6949f12c60614bc1c0432e995e063d18688aeff3de41828f98a22f445c868577d8dca5522bbdc23505515de638385189eff12347bf57778cc6033c9ef57738b4216a4bb957758b2e166cb39963d2ee7134400c843cad1f10e4b4797718bee1f02bb6d5af0c215996b32976caedf1f6c2c341978252048c1f993c5040e065ca1d576d8d16329c36b8cb6aed7180c6345769845a0b0abb3d39105855d961099414adc7084c1fe47ab8f965b8a090c28102410ac62bf83eb0cca1eac1585763a9b203a2bb0c14b03015d7e01d824126074c0c08c575d8d76132abadc6030e555a462d39690aeb3147454f57578cc250529bdd37b01d95d56aa682d0aea756ac0c1575187a60b42aafc5972abd440e8818688ae9f0a64161574d80d2021aba5cca70c063292ba4c20b0162584aba3c63308e55d16314865090d7183c30680c68243391ca2b88db10d5046e2e484e501ea542a000c1210002046ab03d60705a122ee2f786148d03117c33087c70c7e157c3a68681126622ec46d853b03ce1272ba1c0f501e646a2b81c6070d09440e88187228b7717242dd562583aa5c0a566c20f1599154e3ab8552ab5b0dc4ad64d598cca3562263c70b098d4bf601892fca973170ca5c55fb8e265892abfc5fb2bf508a6114957e8c0303d430044b78b9612daa77c41529dd51961f99464ae4f5c9cba297431b155d161b383811add5d0e1b78d62ab4b480487c826b22851a3625395a48bd71a342f55741ae8209d413790c6ae83449c1339162ae2b0dfc1c08bb8a1ab5c54ba090d51b155d061c0838517395cfe15190d2ae7b452413590fea1ab0dfc5d64fb99f720a8c15090d49f733ee414f8f9cae772a9455684b51539464e897919320455ce603495a4ae6f4bbc82484f109ae429ab9ac5d508495cce0b793f1a7e20fdab98c0672e1d5cbe48488a0a31f491413591529a5f34bc8c750dba1b645e28b3c013258143261b58c729df33be4864827704d2459a2fac5f504bd4ec631293b1127d5bc62e88614ad0743ec14f9176a1b7434c1508f9a99f35a0c292852b19f13ba675a90db1dd25bc2b96cec504de3acab95cb5719060da46385729987a312c1b58c38ae4f325c641836b18e15c9661e8b4d0706312a787d7251ee609bc787572584f209b48b45713ae4a43f4b898efcae4b5c94b8982671e1d5c967998269228d5c4e139826d219945e687e8fdf053a45e286dc2a321b55bbe7b38f0904d63bda774c2a12e2d3ad67748eb4a1b709a4b774d2f9a5e436c1508fa29dd30a841518ee8a31f463c80d829d2251551eaa39169225e09a47b95547aa8e3bf41358f0eaa8f09dcb895415aa8e5052b91ceb708a63f4ab90cebb088a3b12b8fc453088e4982b6fc6090c0e376aaa3d3fd2dbd436604b95469edb13cc76a4f0ba1be435427190d89df33c2c77c826b1ed95c767d282691f615c6e0068132906b018441a57199d6609ac76257179f4a09c47ca50c9a25a09c4864512589ae4492b8acb57192e0e0c64150c3a23609c48615713a19a09c4897570ba0d641ec2719070a1970e041b78cd69dcf432c7868efb1dce) (ReplayFast.packedGroup 6 0x4c12005c48d0016123c8d68583001612348d584bf115a115478d48ad8016123424391a7115a029ca80800f27e53c7e25095aa915b12fc005848d115a3c6c22a91aa915b12fc005848d090e469c45684770b4246acae08449234922b6246800b090e469c25f84a1234a11248d544bf891a002c24791ad090e469c8d78f1f20b622b489e85f10d4e18542cc85d12fa6438c151893110724b7446f916f08f256d42999743097e46a28b7c487091a002c8d3801701524bb48b79849855656da8e9c6330a8611e2456c00b091a121c8d388ad094a6122456c00b091a3c7c82d848f235a121c8d391d3234a17a403098490932613c8b786370152047cada85332e8646a48d5850309b622b4218584f891a002c8d786a7091a002cc248487234e128c127827f05860b2ac26d5010b02612ebd984d0b09312c4005848d0d4e46ba8e9c00b091a46bca80848f235a121c8d384a1272e005c03884750a8a160c1034f1f891a002c8d78487234e3c7c89e984b308e474c8d284a1272e005c23a58478146129423a51d38016123424791ad090e469c89e984b23a6029caa584750b4216642578614a3a7123c246800b235a160ca8092eb2356121c8d385813096489c8e991a90a06611c82f80610bd2123c246800b235a126421888b11086075c005848d026a04cc17c804f3091612e005848d091e46b48d585832a02121c8d3853d0a8a15d48d4905f0932128425291a525d617a40308503308e10c409a813311620be4027884330934c148715847aa024c3c2258f1ab08b168c2cd8610a3a75eccac64f1f891a002c8d791d31e3d5d1e2a19746b0871a9c30c4f1f8be24b1c005848d1e3e3c6a8e9c0672397010c043505f8d4e12c278fc48d001646ac24391a72b32112c8d2400ba7a2002c78f951920c93c7e243848f1e3e1134005848720be471c9e8905ca0bf4f4482f51c7ab321284960800d001e550c21e51bf894210f2005c00b00224b6202ec4f300b30c349b7400b80b2017400551bd8bb21bda005d84300ea4da4086863b015a546420f952325b2002c8e28455238d017602e98453086121c24791bf1e4a546422a91c080bb610c24791cb08aa474a02cd845090e123cc2391bf30860434243863b015a546402c841f2b324b6402e91c7089a46da02cc07526d246f420f952300b24b628e9d51923a546fe8df8f252395611ec228487091e13cc26d984730923c94a9191c2b093548c8ea5847aa464722c22c59b083d610e243848f1e3d600635d8f258a7a134278fc41f29124b642cc8f251e3e003c02e95b51e415f4e2e685cf2365599617c9664af1b1c24bc657818a3e1caa9bdc21301624dea9f6d3ed01cd5d6ebc882e7229d5b3e37e85232eb5584e2b19612aaa31f443499800a9c716642d486f6a8db0da4a365495a8aa0bda5ddc59b0c9d241615c92ec83c335a45e041ab80865f4a076c2b303562412073c0e703c203b25d8c7cb112a225c4a1892f0df35e0439542ad81a25254aa841e796b22b0ca718bb7058a2df406781e7168e01fc0458b6d01621be4402931901862e9c25786a117623b1c7238645055a2eeaad3c79d075d538e5618b6d03ce2d1c058820b174e190ca338b58855b0a041564b9b8f8e5b3a42ec0b70c8a0aa2156c3cb1735079e1568bb7058a079c5d343b18b2e168c37b43ad84be09742d095a6855b0f5c5dd8b6d0c820f4c5c28ac316b208d45d380b50552217c495970283cf2db45ac8b7d07ae2eec32283c907a60ffc5cd8b850e9e0a0411a82a510ba218498c888512b20ec41d681e705a60b5415682af1726093c3cc83550eda1c24a718bb8b0831a8432a583f80fe3d9ac1ec0df2c2b5eccb0a56ad85260284b56583b871657eac1cc393306f1c243a2570b8a7e132ab84d7092e1560d64778c6caf635ec4345838518bd5ec61bc837d192d597ebd896552cbd298e5328a63005160ce302827ab06360c4b468bacb0630ddc1c18b82a90f05b41089486b05f1f243e68dc8ac6358c410355e18b5a167c32b5513abc2544ac16c2332f7646cc180908ab05717242de91e4ade75bcc64b86031929405626b84ef202960a68f091f909ca41cac13d60119dd52ee32186451bb9377ea5d8d0b0c8a377ac12c5ab0b3a193abb4c22f2ed1608ea50957f2bf5460e1f987df0cda1f02174c2e906a53ee67dc918322160a747f755c78942571ac10c5c3269e52e2af0c3f52bc15a0697580432b6204dc0df930ea5035a04856923909ca4a02b40d68109e2136c918565b8cca596a967c6230c9120d604f93488fcb013c9674227844e02443f24225844a20d2c0fc5cb0d361942c0ec0f5097f139c35684be8b1700fc01e902c8b130b142584257812260742c5858904ae0a22c0ed2a72af220e42c792dd051155e6abc92a6ab0b08740c24889ab0a2222c0dc0cf28c523fe38385128f2f1e5c3ca84b50a0e14e4479c8ff11e519d61f986750f816016198832703094bde2b992f683430684c0253d780824f5ac0cc0a308ed605e0a69815842a060aa49d4930edd604e2e9864eb02315f460d41b986ea06e2c07c5ef2a4d5606ac0872492832504391580d8b9a1bbac05c57b0afa39bc7388e0901ee13049688464b0130e7416758079d3e13cc7185805833a00a2bf9c6912fe5600ec0184ef09d6136473a853d1ce1600e73984e309ea3a6429e8e9c8987))))) (q (q (q (ReplayFast.packedGroup 6 0x25f612680ad004626f49ae8a6f0abe007450f841524ee117c53484af14e225f43e394f1247e62424b9c14d131d233e20a84170e9e622a011ca6512e629c400e8a1f095e29a406a8a650ad6069c0118411002a104c20a841712fa02fc10580b3119e117c5378d5714aa29acc4b841b10563f8c7f4880b089603924b9c01d143e186c4be496d94ca29a42088413082a105c20d921108564884536852b0a2a05344ce495d8ae6525a126c411082a2594532401db1120074c4d896d12ba26ec16289ab049a28ec52289731266291451d866113de558c2bb8a4692e7034446d94110aea4fbc51c424d849a25b4c4485af0b3a008c00a85750aee1bdcc1280c1135e26045508a7b153a190405a8972930326bcc128411082a26045588a830dae191493e49819302270c3218a86930362244c080b513bd09362d7859d0046104400a8415049a15dc37b9825018226bc11a8fa115062a1c53d86410dae44ca4d7d8250822105c50a8a0f1406270c94549ab858a26ec2ce8023002a26d412689af017a26ac11a859d0b56104420a89c10ca63e824ddc2c51375270e320863f13f526ee1ea855707a662244e189cd139619844d787c72ac624ac49383c7313a26ea4c9c34b04c5261611a83ff1dd9257600e989b130a25724c7c413082e14524aec96d12ba2744c4489ff01a2285410582c5141e19843e393de92bb0b142ce85ab0ca225b405881a70046005405e820b0aae622420a84172786257454880d101d2201c41397a527f6064452f8d57155925764b680b10416155cc448993131e257454b953914c12576058820b0f8e19044ae8fe514b1264e4f18fe513d1263e20b84151aae25b41e380b104160ffc201898f148e29043e386412c25263e2d7859d0b4a08d47cd8fa706c20dec3208a5315661c2437b86150e7d261600e89853135262eb8b82772e3926160d3896d3112008c00a82c5017e15cc2ce85ab0822105420b8653130a27fc5058a0313f6117c05994ee930b15cc2088415082e02c44c28aad15222a0c54e845f29dd261605885730416155c4c0864314fe29dc0c880d11a25260620884171fde25cc8098a7a92e710447f784152012105c8098a9b08be2a224b6d8890b3a008c2d58015082a2614162898f12e6627c4b680bd132615cc4c086532bd6262a4c9c973131e16742d589930ca219044c389810822105c05b90131fdd627e33085770aea26044c9935b1315627632094ecb137553400e5895901a03aa7b2c7cb0c0a3d92c49c80710be5deaa4bc415082e09629f7c45f14813f960688661292d0076c448a6912fa105420b8a65003a29546ab8a6f08be6264c4a88cf8822104c20a8ff31fca110c801401d92fa62245348a65003a233c9f789bd26ba29bc22f9899312a624ac4cc023002a0302c49c411082610544b28ff31fca1a642229006a7df29944be8023082200540d380b3017e3fac5355223882210549ae8a6f08be157cc499222919f25f4c448a6914ca10442098415082e27dc53988cf0416083c4de899d26ba29bc535845f083648442158a6d19a7053428a49f792fa29940118411002a10542bb8573137a02fc5378a6b0166117c20d8fe4919f155cc448a6901a2233c4de80b319a6625a467c557311229a49ae8a6f08be4fbc48188cf092a27dac4bc0b327f5625605a89f6a4bb1a844b2523f8822104c92e8447247d276e08b86d72cad007600e89dab127106c535535d8aea4d72c47c21d2edd53363839560803b6224534897d311a0074c478a7114e61f1c2088415304a299431f8f431eb25334240989192662034073588f80fe25f200ec415082e007453787570ae6153200ec97d00fe0072a77d0012006135c7f2401d8a6629c4c448a6901a2104c00e941111ba203c075820b041e26f44ce857729ce53ba00ec027003a008c00a845f14c5623600e8015010d622633b9888b11729543a68d5714dd6226209841501be12b29aec19b26b95c362098417027e0504b865887aac22a62973c0df25cd5c3652694c115314a161c9870907e20d5c1aa81532e1a1f02916d22d281e4a12c42c6c309955566367852d2ab15f16a1897c4a96b0e54a41511d842a52d27d0cfa12239620e1c79642aa7b0534a9e58818022003c0e281a48f0f1f042a4984a8efb1e1c3be87c0b0ff12840e855efabde0ef49b2587d895e5702c3dc35930f317dc389952691b323646ac5877872231bac3ad30f03b561ce2fb87072a4d61c620d8456af7719acb9c513daf7644f2313c6270c521f02c37c37d18b961b685790390606418a5a4cbff1692045c5c4586b8fa21d12c30d86116b504268b78109260d61a6883912109ca40e2c33c6bb09a1442e3dd87b10e8916eeb8885bb221616dc88458658dca1ba42d95863a24e1c7489555cdab9a4a4ac1cc7dd30716186659837d18d1617e3838713074961768ef84d923d1616e84584eb21096166197878f2f45404e80d84d72025615e80a900d09c64072220c5f70e0e1102c2ad08709e6491205cc09301712b6e87d871b21fd2b6656d836b15b12e7e0f38b9e8c03136c30058538f16604ac28c34325b1613e0a697d38e0e145a8d6c5f1235957d61b78d2aa9a71dac341d3570d0546b60a5960aa34f469c56a80811571469e03f807d169945be38995f4a27b60b48864f1b8a7a5b2a456c2d52946534ca4e44bf85f2) (ReplayFast.packedGroup 6 0x480c14f9174934710ac76b49a1889a476a4cec21326a2263e405889707ed261e79684451e6125ce223845323d91676380859c92bb02d407449398fa25b6244ecd5927ce227245fceb50b29220644e942912c121fe440883a90f31f743ec82cc90ef0f2c166461ba47a3fb424292248b5f49f48059229090e3fc22d5c7cb0c064bea2d2c2112d79167625a959c882f02cc7f44411a056413c1819056804f0de41c2868a803b20140724015933a24e400e8015311e009a062c1fd3009009e06296ff154d005600e85af0b3a16ac2d289a113460054a6d861a802b26844e385ab0b4a16742d789a3003a009c2088015082e2a6409981112542421426a9080818b148cbac401d803a0764062801c8c372a9c2968a98897b617427784d723f9008e0fe8184803b007443b859d0b5629ec01187910cad007600e85af004e104420b95b330b25cda20ac7c929b1104e2158d58803b21dc00e851d14f5007643b801d0c35008e208841310f221fc20a84870046140c7f144158822104c20a8417097921fe246847f12e521e6209887910fe12042218ffc90ff104420984172462140c90d461b8a3a261a00ec8770a02104420989a70c3600744ae851d151212bc4c788bf304a140cb9d8aa110fe18fc4ddc4812435263e3fd89ba917f60942808411082e2a8454e887f0c7e22fa4aec02312e616ac20884130a063f8c23f844f1ffa3fec3c8981e8047104420984171fea110c7f3401d90ee02cc10589a70c36268400e82d3131e06442be85230a3a2a7c544914f311229340118a29028a606a30dc95d26ba26ec28e8aa1151262242578a290c362a724d3c8770aae105420b89a71aae4d744dd80b3041603442be8413082e14742158a5b1fea382c0c798970a0a34d24ddc51d1389269e43b898f08be25cc05a851d14052686292851d134125ce2098415082e3fcc281900090ef21dc49cc973299a24e454f852f134124e62958973299a14a44d348778b5e16742d584110b4a105420b8a9910ee271c9ae87fb154629f44dd84af1516117c295841b243e268c26c84db245224e483f49bb8ff62aa453e85af0b3a16ac20885a5082e2a94c12863f25024a2c4dd812b0a56268a43bca7d1532106c43b80b7140d21de208841710ee3f9c4e884db1f05278e0689408931f147454d4939825626ea45fc481246121fe2088415082e21e431f973b2002123490f48798826105420b926b0a06493243bc411082e162e80a8fe709b23fc225ed21f0a06484217bc45f127100762ab8413082a105c4f1801d05f20bdca6095610a2a53344b987b503fa155425e8a4d153e268454d95ad10fe20b43fd89c5032252a225eca4d153e268454d8aa12f6e56b43a687c50ede249c43c42f7803a0be44f185af004e16744c78a992dfe2a7c4fb86f70b16268417b82f3072a22fa17bc2f7097a0c3443b458b93c6162a4fbc9e3153227dc29289a093ef1e243c789e32dfe2a7c54c801d05f216bc01389f710ee0bcc1ca87090e8127de3c889e32dfe2a7c54c801d05f2263c2d780270822105410e94b514f60bcc7d0830d05ed27be87f917b053a3f824f4c74d0f921dba43bc413082e472428191ba897b104c20b90e90a06439217bc413082e4184281905c803b278c25e801d03ae0bda408c70929b90bde0138015147e04cc18d897315320bdc2098415082e148c22191b521ca46dc7e591bb0b921ab48b08f1885ef104420984172352140c8d2401d897a278c51f82f7003a0cd209ed4b129ad00761ae89e3027a2684b8689e9149a204443b889113de0ffc00e49ef84220fda4f4c413082e53041c78a990a4e2a7a408c33f293a1becc43413d86ba104c20b839707360e3400e8a9f149a1f3437f83f9112a21ec19f949d027a145454c42f793c620444d089e9062616bc0138415082e22fc17b8d57079a15e24f4c3130b5e009c1e782f7117f052cac2481193c620442978a9e902353342c5c525153112f64f1878f13a228fc193831d0b56104420b89e90b16140c4f790e31f92416c8cc80372e8622fc0b1881126024dbc46f883f236212f42c697dd303e46ba4f7c9e90886162e2088413082a46d48d290e520ba3f2c8cd858b0b924c8c9b588be93d3104420984172352110c8db49e38b5e167420b89e309ae13c44f4878f0dee0cc418e906093d3278c27784d7004e104400a84172e6e5fc48e449e3804e104400a841713c65cdcbf88411082e46a426c91b293c716bc2ce8411082e1e3c37b8331063a416c26d91a893bf615c7f449d18662263a4e6c2a31fb1272e35082d093871724b1149c18e120d524ded111088a449a260c57d0af6130228dc5c90a352676c46899c935f49c44d79221090e3fa24ddc5af0b3a1bda4d7c47f135d095e01b8256936b00c42e1934f254d26be24690029357188423f8646933b167420885a508264b1c90a498f804e005486049818b924a9a4bec7b50f5a1d024b6c7d12dad233e1fa82d0849b42bc272928280470fa41f58a1a803b0074167824d004629cc25789f714d10936c4c86a10499008e01189bd26ba29bc4678765003a287c2088413082a105c532897d0abe29ac4b68a71304a1f1c331863f25024a2c0ea86c929a6106cb16927092db008c4de8a6b14ca4d7453784af14d2117c4b6497d94ca008c4de8765130229c4c12863f12f9260691184af14d1)) (q (ReplayFast.packedGroup 6 0x3f224ecc213100a202c98c889712c21e641fd49d3804a004c09c49b985560b1a4d8c89907ed1a0e3e38683294d26660c789da932f08c41169876932326e4058897a931725ec4f9899b00f60eba4c4c23713070aac99e4975ae8256924b5c26d218d259e0a6977892bb40f417e90ee91e71f24b71475181a253622cad147241609ac87e4527a28609ac90043e59f820a7c7d243af845608bc45f433b84265af2164c3810c0a274211bc237059200842d6822d045e11dc2ca8527058a19b416180c903fe07e4101833b075e25c44b783e50ea202dc4b588f3132225bc2d6802108ee006c115859f0b4e08bc00996912582021c30b8eef0c120a748c548f392de006c115822d090a117c4c485750d4e282c77c475192de5f1c00d80130ea10ebe2d6802108ee0cecbe3801b00260ebc4fa89d9016a1d46353808711e50ebe2d6802108ee084c1d789cf016a517c07489e7100a202c2a988d5112e279422f96e30f3212721d7d7c7075e0f9400d859f0b4e004c043861711e602d4508807f148d0f96be385ad004211dc00d859f00265a449608087045608b411786a10d4e551c47997791dd212342438a05085648421d7c231003608b4009835d06ce0dfc1a98999010e062219dc231045a08bc4c189fd14ce084c05a895d07ca517c402880b152a221444b85532f422a3452b857b03261d44b719463075e1f341fb833b15260d744e08a4a91e708ac116883393165c64758482584265d5a3b9c26722f1165611b97c712fe006c115822f0026149c04389dd13f201fc75a86a10b29149e16484b0874b0dfcbc542c981be19dcbb4428591e62e3a11bc23705921a844f58a2112ea02d4be3822b0b3e00842d6822f00261a9c25792c12d2211dc7dc8fa12c4211fc14f8fbc850701ec0b642398b62167c37b423793d6274c11b8997047228644128a2d143a0094115822f06da0a0c1ff8a23142e0f4c4d88285145e59d44f742858472286411b899706da0a141e989b107aa28cc09f8a2d143a08b41988a25022215a4820826914b50a161e989b1046e265c412822b21fe0cc4419902e85070a0c11c8a19046e28b450e8a17074a288a141ca310472286411b899707aa0f4c5198a59136108e61ff8237132e08c4116916f145605045168a1d004a08ac117801313820d5451886fb0a4e08e451983d707aa26c40988a1713d6063c087837d205e4aa414e9050847308dc4cb8a310a4e05043e28237132e20944ba89d3041e01ec1c292f8846f08c4116823730ee286211bc21b104a28b450e822b004208b40098239073a0a0c50b83d507a628cc4d889eb0e9e063c4b394d7288625d405e80b1050a20b44ad89d3046e0ce47ca829f14aa1dca4b3ca2d143a08e41418a1707a626c40c789eb04362234416828512e90b863e386410ed90a16bd285572edd0a0e11c839d145a297c50e423987fe274c518836f046f28b450e8967046208ac010822d045e004c4f589751446285c1e989b1017a02c47d68fb71f8e3e6c142828305c20b7c11c823704a5288e16a8a2290670444512482587fe20cc50b882514661b445188a2d143a08c411689c11432297e16a89eb13a6288e118822b06c208d48704825904a0f5c4d84833904a0f4c4d84825906628cc41283d5142d20965118997104a28c40d3802500260be41be810f02620ffc118822b20b20c0c8174a23904a28c44198a33145a2874118822b045a0f5450b83ff18de28644f5836505aa438411a89d2904b20cc519823104560f5450b8825061a0c14087830b21c20e744cb4825906628cc1ea8a17034e28b450e8231004a08ac1168013027220941ce978d14320b54816830920b120965128013034e0094364883314660f5409c8a17145a28740c782310456167c4cb8825041206cc27a92c1227920964128885105221ec50b8a2d143a063c0d380250026265c0988a2f06ba0e4c50c813f05aa569c19f4833834e297c4198a23144928be118822b045a270419a8a19142e0d8c16a810f20b1288e364823104561b5cbfe8a1707320cd2419ca5f145a2874364823104560e7451285690dae285c19a89eb021a2984413882d12b62994517897510665e1c5154833841608b4bc68a19031e0f9c2be8145106603442578a2294cb1f1cc4e4a61836e02dc5104a5f94621b3c5124a5b84124fac9e04a2d878e28b252cd697144928b650b83c9136227ec5168191004a004c1e58a3313d6158c3a68a59132e04c4a54810f105a256c5198a170b6208c4115859f045e289437b86d7082240fc14f877294b30f2c5198a17079226c42d880250b3e004c51286f70272045c36b83ff046241a4116904d18de286419c907a93f7068c4fd4a558ad22892529c39b0ded19c633882c2949b293426b84db20d529368fc907109e2477a523c7cd29b11dd63ba87950ee5291600a955091e310ac46a88f1093e1e8caec4a418222044c5fd4a3f84e209dc8634a3b85660b2251ccb890c822e32514c09f1a95287e3dd87b10e79093682492ef2e6e093249ec047010d0fe63e4893d07f1286e28e89ae942b02fc6a5804129c1283e916900f090e499a505c087008e010492e4a0784e24312501c0150eb61d7cbe442258bd208924ffc3031e4527ee118822f0ec20f124fbc0150406036406e8189035606124e8c7cf1ab9271e2e5864e938b021477349a7a1f2) (q (ReplayFast.packedGroup 6 0x15ac08a87ed11865492115c20b046e27ec5558a0d0322158c05897a527b2511a012c013131a00844e4820b151e08dc1558a0d0162511c40293191c8e0a0443b8a5c802700840098237004a033c1558083135227844e7820b016203a440293191c8e0a044eb83cb058d004e0098025810625ba009c0211372004c1e382370106279c4d489cf13ae082c05894472c8e5352009c01301062752009c5b10b3e1bdc009401b88863fea009c231003608ac2cf85a70026274c960843d227a40cc353844521d9008601280210b5a11dcbe3889107ae0f4caf0823911b625c41ff808313ba17f4115822f1f4216bc7eb8d2f0e861c6c8474971847257844fc8a13152227b246dc59f22cd224601288db2f8e167c00987fb2bc24b04115822f1f720b362278d2e804b08dc155822b0b3e00842d6822f002611dcbe38a8d12e20b343fd95e10d4e4b048c98fb9004a11fc2469006804b08dc012801b0042004c5318a7512fe2a1447987c91122353c98c82a11c8d25c62d6802108ee2a3446dc97113f227f44fa88db0ff6284a46dc2370f92353cb7188991126236c493942528ae2824243848513f628c44f94a8daf8e167c00983c907ae0f4caf08239151a27e450989ed25822a462d786d714012a365488a8d13192a46115822f01061a9c4f389dd0c8a464a546c237045e2a0452e8aaf0c8a02d41408fc2951725ec0c14a898b9a1bda543c0712b412a0e2b1974894ff02cc8ff4a7d8162350a53dc19503b529de0548637052d29ce0688213016a50f422f8a7181d21e64a2e880494df12bc16848899112528a536c0dd005129ae1c6948293331d3c4cc4a698a26528438582f294cf07e403192f294c30ef41ee4a578f8e18fca534a558f761ec439f401d81a2050403e88f100392946107807d27d21eaa527c5f10c2929262f99770850b0a142ce4015802a61920d5c015035528de00a93d68bdb00542f641a1802a06820cac015032921ae00a886a946b0054bcb4197802a065a508c0151ac1281600a956693ff0054be449f1802a5baa4f2c01524e5271600a956893830054a6749b7802a50ea4d9c0152915265e00a93c6932b00549dc4955802a25524c8c015265d1b2e00a86ca818f00540634985802a4af24bdc0152575196600a86588053005401445b3802a16ca434d619287e1dd2418c5752a99134ebbf8fa8875f1b0c29f84d281c71e3cc47408d8d5e27fa041c3af011a08dc155801b045a004c07182c712e20ffc4348a1110622654041836d12f521a60468971130a08dc15582c707a626b40108013017a0ffc07183af045a0dbc7d680b313f120c60468971130a08dc15582c707a626b410583c713e6063c067840107fe100c16580e307d6262c502857d028a20c4434979f095e27f24c5c7072a7a0cc43a04985846e0aac16380e3011a27b41b083af0b6208c42cf822d07fe271489d82d5060627cc8a483cb0ded25ee03d8f0291b310ac46c4979a0ee09ac81749778d4e1dce2cf8a6a875f08dc12880e3811a08c400d822b0b3e08b42d3801313e2298463789c10106185c773408d811a25ec11b82ab045600841178013058e0f1c1ff83d3132e02f4071825112f229244db828101623e5c1338fb681c70084009808d046e0aac16383d3017a0ffc1e3822b045a08bc0718a6714aa42e47ca82811321038e115822d045e266c116822f0ee60a7c1518faa811b25ec11b82ab046208ac010822d045e004c4c58a6118de0b1c046825101c60ebc1e480bd130a25dc4d980b11f2a3eac14f8fb2930b08d44e243af946e08d44c240e38036004c1d58985010e29a2046c2370036004c51a823501c6292414080870119038e11b8979019e008400989fb07920f2c52780bd136e29441d7820b016206442b1807501c65e924e2c237045608b412883612179266e7ca8a6d2199262e11b82ab2519261611b8251045608b411790bd21720d844f2497b931629844e282370556006c115802100260b1c04182cb0d3629a41d780bd0792023414089e512f6266c03d837913090236115822d045e023485c43af845608b4b898a69045e0ebc52b826d1f2a29b615090b894d7169c30a498b938a08dc155898b29f508a607986af04510236115822f21a609b4046498b8036004c04283d307fe0f1c53589c514ce08dc1158021045a08bc00980bd13160ebc52b828104da42e2535c9c514ce08dc155801b00260b1c04183ff14d308ac116822f2e260a7c534826904e65c1a534c22d045e3c4c1338f0094cf08dc15585ad0d365bd4c0f4773845608bc3b9822d045e44e414e8fb294c308dc1558a5e938b08dc15589c514bf0ffc1634a5b84225cca52cc3ff073d2716116801b0456004c4e24a57845608bc86d4a55845a08bc52a827504ce3ec414e913694ab08b41178a4b053a44d4135917694973eb41358fdc946708043e041718a5a05c217bc55f05ed28c63e494ec945f1f7494244c38f965b3a16bc5a30985050e0a182d6945b03449a14a0b94163c3250cc21d1431260601f898094570cc48b24a258d865c2a174c14f05d1288e381977c944300541558237278913fe29584fe903714ac40d417186fa05c250ec3f5168106e610881b894335b14ad14a178f8a587a505c273228927be1b896d093d708349b049e5846e28dc14089ec90cf064c43349b9937208da4edd1b10016) (ReplayFast.packedGroup 6 0x551455596e117392aae5559540a0b3422482c4847af5e211a06dc1f90406036c0c491cb030946a605295dea34b01f456351a180fa2b92423c5d12b76211c0c34265a7565d84132519d8a161f025f9c6390b6506060fd820503012de62e586529203250c480472b8f961caa59ecbf3167a045c5bc519b8b9a1decbb64fff878a1d6c7ff5197849a079a8c5d013216109962f88264a30f3b04a5f8ff6a2f71eec3d88740a2ef17bc9d751678f7a081428c51658c7217b28b0c75b078944ee3da913aa2934d04b565145946a1cf21dec3bd0a8e6202328c6270ca144d631a9134a27718e480551398202357289bc7612bf9056600b8158a26b0eec14a5115af664e625ffc4a9040d2d265ff8b49176d444680c871d203944063ee93c8a1ff2a1c21f50ef803e0382875d7a70dea165c38a50e9a54a0972840c77f210143963da83b706ad438e0358262a1c343fc8708305205d1b36366972108a65b6a86dc3d507964b141238f35801e3cd286bc35906b60c4c1d45001a1fa400483c50d39ed248e4229929292731c241c78938a18f1f44be54f97a58a091c0068f96a18b0e346a950c1a73a098a366cfe31fda113475c42398d9a08e285ec4f7141942e650684fb250d124e2b08492a14f516c38785b2937b42844de4ab3b0da2acc875912a8037006c7f184491fd9006e227801aa143428488084492211428622784432225426eb618ec09fff1d7c2d94ff1826a086cad84ec99ffe3fc42238ec89fdf0a642d08feea1233dfc77181631ed1423ea6495cca1134e2475781631d814216bd98718a1031e243e05059a7123ada824cfd90e363f72555caab2091413e844909a9f0f3e0c7c8847f1f0d41261b88d62a04f13ec27c9234a02713c427984ed2481403e524843c9daf3b5c8438ee1088e424276bd00f08a6111476b500f9daa113483e500b8e221c342d94237855608dc1f9828f077225ec10350098c661f02800c30123413fbe2d487149fcb1cc439b87c09fab0854c3a4fcba24e441c22291109d7711542248eba82b3007c0ac4fc78a5a044c0b64fc39d6e3f4c2238fd48a2301c42884fbd814203827a7d61d2b9e3d0c2228f4e9f773dcc2248f4e9f674064b538fe89f575c8c7ee4fa78c4e1df432b4f9fa5e226ba7cbc59704c5264e2fc89929eff05940af90ac9e471ed43d6873e839f073c0e182069e270134ae24f0d842a4b52781c7812f4d3c062ea86529df35e9c2d94ee982fe05dcb5b4ecb82fe05dc1034eb58ece1d0c2e98a349c8f06541034d6981fa00a255acd691c8e2aec08b8ab49c8f04440898aca9ad32b0c582810f15a12e564bd934483c335a45ca81e09093171c01d8848817300dc05c4e0b8e0e59ca6bac6212625358605380a3261d16b62d690269abb51541794aaf955e35747fe829d230d357614f82a31f75353e34a969288f718cc23d43c387860a624ecc9d9145934d63ab81a4971f0fbc50187c08fff024c3ff4b41873a1f743a04ab3b0da0c3418091d095630c04183919c955f3e7c88a82a121ad14462889484953301240b981792d6e2a6405f81bb26f92ab62e5951695570da41c18d6e93b30d9c12889d8955307e4a134aa787e2052c1034aa5824a04b45104aa380f6083c1bf8fbf06752a86236875d2ffe12b254fc699153b172c45d4a9b87664cea54cc0132d6e01244db80be952f1f542b98586952b5bf40c44a938a1614fc2a08a8e952352249e88182951f1f04543868c951b15a44fc4a858d9e15a43ba4a81843a05340c24a758b9258ca534ca210585298e1598a7694bb1a9cb034a43860a56fa518c01f026d284e0dd8206941b283450990a709ea4202509c4dd09be422a506d0a1216125562e589552e8918962e9958329c61adc35c86250ca127f64fe8a09941205940b0902e94133bb40b18eca93fb5bb477b49fba56a3164345836b18b927e63e2966693eb063c3a7949293d70834bcc89ea93e75eccae549ed946a1d024f3c1bb2ba12786543843c93bb1f6cbf649d78d4e5e3a3ffd305006e1ffa4e9c5a30b361852172c6b505c9273e1ff83a69393168c37a49c381fa43024dcc3b307c126a6006949a931b0a847bf4989808604e2098c043026125fe1eb82d092e305f4045496f8b8e0c0cb8249698c06181c5ea48db93861724a15963291970e04aab48c381a2198432093749123093cbc6488db062362c5ce837d1a6d222e0209575010d21de00695748a774b6420f800d2695124e0c8845f0926232c46a88fd093a1e7c29d401d841e00723f6c67707e660f234fc6d70ad21dba339c7bb0f6219cc33782db0e81189634f86248b6358fc1868d748b5b3e441868fa68b3f409c14e919683731f242b580b303710b6e37686e70b650a1eabf94a0847329a40a8851484573e6c7f083031f8d08861869058822b1f1c31f94f081d31c1c3a04083854244ca009c013095e5f9c11b405f841615acc4b40139312004a012c28111165352010c083139d004e0108013151e0094557898d1392082c11b805f01d22aac4fd8a5d0e9e063c50680b1286e591ca2340e9931a272411b82ab03221d342b182cf046e0f1c5068a5d016250dc8ff888c80bf2abc4c689c912d2290c1158a5d00be02cc540405f831e082c2bf8237019e0fac11080e928c620144039319110a23544138e4727ca535ca2b93fb035e0a1c02f82db0ac6)))) (q (q (ReplayFast.packedGroup 6 0x484a87ac451089643cc87a85cf11752d9e5b387dd2f965214a54837906c22d92a54cb4d06c630e24b5c96b1ded52165b18c3706da330a909c7d905a1471608082f496cf52a45b39484a3571a9c168517dabf2570a5cbc02706f62e5a8a6c6a70e85445e07980f523893f9e7f390828823104488b8301061a45c27f3d107060246aa12bc4f109b644149098fe7229a48bc8be806104d6095aa6ac7372f4e53524c2c9852025488680c92212525533ea67843e847b09ac11e4851b066181442889470e55543e890903909ce44aaa78c5a1273e19c2a77c11702262d12a6ac7631fc9534e886910709b24412a67d365149153360d08554a2771eec89d4b7f8d162dfc3458c5906e22d3a506d5dd06da337a080c1012c5d265e97581368f671ef43d9874489c3265c50684f909c13f2e8508fcaa9931f6c3ea86f2a97f1f6cc1b54b187520e7c3ed94a38e121cf28cfd7b116ad445e88b90dea06740cc5594b7f870a2dfa83fd1ed2d812dbe5b7962b16e92dbe291852f16dd413e83b90fb0602467a7c3cf87209e121c246907ea0134024a5144738c5e11caa54ccc716c60dfc61b54a397060dfc69b49fba39a1af4082c105020227ec178549d8d161824bb5549b8c5e11e25cbc361172d31de013836318ed525e3028bac96cf0de41b98b66a927281450f50bb989642ec5a6473f8fa21cfaa48cd3b170a0dfc631500986f20dcc5ce46798cf25e9a317c62f2011131626297d2a91714f42665485abd22d32a31d4e33025499e33a95e505812d569338b5528c6520e1c1968ca8c761bc645545f8ef64f9aa2ec77927cd513ebe590c0a8871334126543f8c6a18c47f2543d86e60de45cf4b7f86de2dfaa1dc30d2a1d47b6a1d91e5088647b2a1dc449089e476a7c1c03f1f0550de99189c6a8571e7ca2054278942550cae054118fb61cf2a04d399049935ce1c2836d1ae54bbe38489c099af335c9774b0996e60dfc62447118e222c229f7c42d1e3653029f5cc970a5e2d5a991c5a10b32185266bd32319ae0db45b35237a46e42ac27d9294a4e300e49384f83806e00ec7c153e9806e55e29f3c7b50f5a1cf29f2c5190a260544c00442188425caa9ecc969186218245e953d7983e181461053c9a60e5b2c1434bbb8b522eea9e3d11b23820c0484c49bd883226f25c7c7d9171d262e1cd898a93ef07e44fb53b18f8a4ec212bc29d04ad065e10a8196a78b5a64aed502789e6409a89cc20522713f1e1be8fc694af157c52b53c38ad652424c6c03913194d163629344954319bc55043178d7a0c5a9dfc53d0b3211e400f864d8b361342325c64d0c96004c2d953b98f8e534a9d8c3712ab14be61519820a46b10349d85233820e5f424e0d60f138146466c58d8d0d9e360a85ed2f92e4926162748984a02742f4809985aa317414c27d9190a17b48d491d84f921052fce0098bf29197232c6b2836f1b292e461c68c00930b13bc8c5442188422e421abc3572c1e2612097d0bd24660ddc0978c96a467320c1bd8d8aa17b317c0978d3689c3138485e9232a757168400b92eca73b329c642838316b1401680292969423583c50853758a7a21f29b7c37d1b294dae1bb837517714d8622591daa3d74784797844723d547bebd98516a193329c8648c8497232e741b38b90844b1abc112419f803e067c8f7535d982a0dbc60251199e5612347994fa39f46121c88c5287af7a2aca17bcd371a8a0bdc69f4f598cb2145a5f9c99517e51ffe24387fe9d7b3d6475e847f1d8d3d6624684811eb142e637e9780932f4a1c85c93bf1419031e32687d3132e031ca2d50a7a14e1f029a5c66d0be940ce819844322794d161db82f0a687029c23a5341a54a4bb2997c3b706262692991c37f06ce2d92893d7a728f104be1b983810d15049e093812f005128feb778a3f22c609a489351658f6a4592092c12d024a00a2865caa72bda31ba675d0cb19d60d9c66f418b83163caa989d57f30f54c0687c920104ee3cba97cd2f919d60dfc5ba52f987020e145b352ef987a2d341b48c38a58309cc1338f08a57b097c95dd501273929161f88709148a5524511877b0dd2265486352b5949243fa954c7092a461cf2950ccf924294a363ec86950e662e3a143c28722dd4a163e4876d287e52da93ec5d324e50ac606a82b0a4ef513c11f4a5b827e296a862c2f32b710b9e1f183df05ce4312939d7a70ddd49c601e8f78a4cf009c933837306f62e8a933d2670d1549ae8a090f304d6479285fc26f04ea42fa8b5c26722d5499e1c283811701292e5258f9aa4bb28d45c749fb87de081a08cd2b513f5000608c800108365d0a861cbd5178e0dac5e44fc1853e0a8c7e04ef3a1863bca920c5970b461bba91fc3e307be0c4c89b497b92f600a49758184a45b18d414a5229a3ce3f4c1509172844b102c11249fda0b227f484852238546479a8e5c7d90e7a1ef48e552218546449a90fc27904e6464c86ecfa5054243728e5c7d90e7a5fbc8e551fda2ea480c1508fd8a3f3112c55751cb8f6a5a3a8e4d16f2f8252825aacb55169d27f615189fc96ab2d541bb8b5ca2f3449c13c8ef68fd33da43f4929293f727ec34583812be93ede8bc8fb705425cfa7dbcf9b053e3eda4e6d203139a43e28dbc14d0e29422689a908907de292484483b913c146d677791af9e9e0a8c3665089852a0a4c2d096a09557) (q (ReplayFast.packedGroup 6 0xa648c340f9939a3edc25e93cb23522e7c1038a0901f25c6cb18495f93a6173497f8a890c2a0f1c9b2464d8c9a02dc05a8ad08c9b30640588b1e8b4f1c644fe919682bf0f94afc815f043a06240a48187211a258c32688bf1a5e461c228843f1e3e3ee42d3805113c919360af818727a2057c10e95f90c9a258c0c4814914de10ecc218187211a46d2371c23707b519360af818727a257e40af93b530864dcc10e8aa7075a061c8468ee70dc61934aa687e303120524a8092eb12c60b2c15b9115236a10fc95a85970b461dfc377917d2516423c65346e3830e1f8c846821d095e0b1484493d123691936c21815f030e57e484689cd27a25824a8b82a31f55057e0af83e5939609e69aa954c82bf57e4c2183e526d228ec0af864d23fa257c13c92148c9b057c1f2823330862ecca8b8b552b3a257a13cca6f06b1057e51d83e5211a52bc9b498432bf219348fe8f1502be09e45ae908f16b23ecc150918b22fd09e613c8f148c9b46bc5d995f907ca52bc51d98430dc62eccafc83e526d252bc8468a3b1d9e55343f184013086540416584b10c9a037c33b9059232e5ecc3f694bd1e4a2a4c97346e3a6d2423476782c50c9a43d4ac1464daa9a42349b486e31ae6465c1e98575258a091c008864c9d9f48a4a6581e7270a41626b9c6e327161c7c847872105424652371c6e302c605941508ece94770f9484694af26d2610ca808a3b1ae60b1c15982b71efe3c245aa895f273a0c6417495fb049a0d543d791149ae728ec1f293693086436c776947b05663c248be90d294770f94119984327d635cc51d8fd69ae746bcc2183e526d252bc84693eb08021f8caa6947b056a0adc15982332a0212c45d995fb2a2e51f46b992e70a7a1fb2a3ed5fb1ae65854285853f0f8151eea8a83c728f94fae1198eed058e0acc7ebcbb32bf6257ca8b4eed858a55d4a3e43e5b08657e4776921f117e3edc697816516ba1c848c98b570c8a2d7c3fd905307c93bb6c2195f91dda4fac16895f930863bb44e693011fae4facaa69543135e51ec08f901b1062414aaa1d301139a2d5c64b89fd145656829f5d301139a12bc9788fd7135e48545ab8c9706b2568a7ebd301139a4f44a9189fd2b422d72776d8432bf23f5c9f591af14762eccafd895f2a863bb415195fea8f7190c8be83d530c14faec218ee72ad22eca8d7d1af0a5651ea8d7d5eb03cd3f5ec2195f9095e2ecc97895691dce57ec9f591af12be3f5c9e88a0916b251ee2948b5ca35f12bc97887df308657e420082c5211246bc20f947b25b146be8d78fa0a6834aec9a05607ada63f72affcfdd08aa3adaafec50f0e3157e6afa82d12bef1f7cafb55f5ab1655321acd7c106b157ae2978ca6abd33b9c159921eabc331cc642835f18c53cde22a8f36a1d71dec87587c0ab432734ad0908ea3f314442564a7d81a229f28d6d3b505a20b2c10d8677031246b416151879a5e47e445f4dd58bde12b261ecc3d1912320c6428643251519d68c382a31ba9153e4e993230fba08bc30a8a350cea2d041dd877b28d20cc49c8854eabbf07ec102818884b7096c16355dd8c464be261ccc4b18720d9461b55db98ea190c63855d9935e30faae8c403226a1f029dac1f927692b6656c8ae48d2b0d9463840db858e0b4406d86950585573e1399712ab9b17bc87f4273a89209cc1518fc2ab9745ec2e696929dbf0c6c76f496b8fca5eb44b555c399b60d846664cdf86f60d8466f55bf858a09748468ee68a9f1d8c1f081d70a9d569e33b92e701be5d9aad2cab9070a2be2ab1d4cb20d613cc8f4518d8fba0cbc3a04b75941a2dd41b78b6492d725acb7c4a8f8fba1004547870721fd0d66afd84392b5617dc1ac5053816e02d4563427984f24634ab14f09adee09b613690531e115686c3182a322214e2633b95a0a6571c1c21f518da0320a848c6426d84de09b47b3505384f209b48b14f7f9e5e4cac900415fa7123dfc0af82a120a5568e1b88c70aac74a4c13c8f689e2b3da476082a11e294c069809179a2f209d4ab148c7918e3bdaad0c0df0585567618c842c9f5b3eb4ac1d72d04f209b47d85575858a0f1ca8a53ab85660b1c1e3829527560a4aab4c2b330460eb2504d0590dc60a8c504521fa43e3edaab3c2c3058d35ce126895f1ae6465a36ed0c1001a1b740de81c925490eb615983acaa6b005c0d292a4a1bf09b4225845122953ace2e88a4e84e7099c13982a31d65020e7d4808321bd532e27784f120f53eb67ee8eb704e23eb2958d5ff1b110d462018401226a54d4b4f92b10f820d448a45091834a2a1a824d60b0a311b8e84894ca8dbb5a94099801925de098a2c6c6e30b1a1b72541c6410f8e2a0a7f0d0491fc1558e1398f66a70b4e1415094ca98ef0b4c2164b5198ee2d741b28b5098ef0df463b556185220b1a960c2b72d5d25ae960896aaab341041348ed2a43f487c45f5557a56e582cbbc5551912e24bca9c49918e6a1cbc4c846b98d721de454445f9a60e4adc28985150bf2582aaa2c7070ecd062e0c58f2d88a2110c7965543a4161154799499193225e9c54455418d4e3d9aa92d5252ac554e63208684aa4b1e7c17050f5b0460974abf825f02aa4eba776ceed21ea545ea8b845508a243ec9b491e4aa2f3bb47989369089e3caaa54cb5d0c062d6a85dd0bb004e2dd41bd8b62a1eb1a9c87a54858fba) (ReplayFast.packedGroup 6 0x3b2677f913104e2433a6b9c0b301cd34d69fe868499d70cec05993ec99bf0e6c0454cdb8f6a1eec3de90a6820b04141794cd7871a022a661d389256e4b9a626c481091a49e2622c25f25761d64a80825f04ba43a495d8017003234d261ed3671e86123c75c4c39abe25c7c90e844d24890f0e05283c298135994c1a868a980b301486148cb91964322602d35d07020d9c6044bcfa99e005c00c9090975b1c7c3909024972f0b1c34b82c28dc319143704b7f950e081c4f080d900512dd661c8cdf0d160dbc6614b6f8e0e1d125b3cbb9173e0ddc5c24b53887210ec2d0959693433ecc4d08ec5089e3ae24d0c45108aa3fb24c3cb752ba51106220874492e726844b9898696a314ac2948bac951f153c8f54a6f8e0a4caa51dc4a5040d28768298bcb01622b7250dc48d1e7d283676e84fb1ed528260588371943a30145a18371182926868f289a11e5527f6b41920a8c973c0c3bb8a490c951b7636e89fd0916123490349fd9fbe12247ed49e5af62467c5c1837b175905660ac8b9716fd25deb7491e68183027c060496b8d4e41fa4afd56f2d1121fe0598bce8fcb3ccc8a3827124151eceb5b80be8dbb479c8f1848f1fa512f625e92048bdb45dc2d985ed23dd1b6e2e1934f048519d6345851f18c9194e9ce9715173e0e146ca45b5af66132a2d3d7a73019153e79693611e5505665a88b7e81b75284824402182b2036c01041598d42008206dc27905a10086010815901b61446a91874288db4f440c340db80420564a9193d1030e11b401093d1030e4da40ac80db19fe4c02236c0db1896036c8d38b4d0a5e3cbcb548f6a81f30064a9a402181f20084168426d99d65ca2010c0212a0205641368187211a1f8c9da9373043a2a9c4b180db27064f3495a8ee7188a310c28e921484db03e4afc8021276a4dcc10e8aa712c6056406d846d04e609b46258c452cda148cb0b426d830e42344b1826c88db00840c3954d03ae57e40ac80db08da2b5461f8bc301663eaa236c021030e42349da9373043a2a9c0ac8ee7256e41fa136c0db1a0a4c02010c0f905a2056407c95f92a9a1f8c06d80210596469c258854f0cee09b43a193830e8a2d9ca57878f0dda1c1c1e98a350af233e423691792bb109b606d8159234e03e406d8cff1ece062eb368c4b0c0e342a07cc1590fbe036ca80826d12c64dcc0c393b5043a062455384af0b0e0524ad5869701f2144416385a70e864e0c98f93cd05863b9c978818a8b4f036c0ac826d043a062425789632b56341490a4511ab7e075c56a8c3f178602cc366426d82b2036c8d3826d0a2252fc66b854e8a23036c288426d81b605648d382c52bf212bc2a7826d0ece1c143838439254109b606d90bb07a6169c1368ad5169a30fc6258bc30a5e02cc7d945a781b655fc87a8b6f242909b606d95a51f5a09b45d9982304e628340598b3a8a9f3cc4795844f1e5d0566a8c81592355062e6228c43143630fa0acd8430fb6540406d84012a9a1a9c4e995cb1412062c0ac896326e6061c0c48aa7108e57349cd83bb029225f4a27905f235a12b49c883c707965844a24836d01b616d4ae1436d9892153c62641598316610c06d86a71412572c4e993232a9a10043ed9501059612c42d394dd12fa1c14383870916ce1c641b683d3049a1b740ac45a78b9a1e3c97f895f0c2a150c6ea454f8c7e30fa0acc1590585062e35398432b96274caa684012a02036c16584b10ca6258c9b98187108e46b4ae6939b0776153c15985a7011e062c6214653abf2036c8d38f2f1d6e44645b4852b19dd16d6126896b21be099c7b18f048b4f12f40474511a34e42f467f8f2e86db2db4621836d19b509ce6798c3f06de336206dc3e501b5057e3c5865481bb172c34d93230ca5036e0af80db0e86548c06d815f0e8603740c3931f0f6608743ed93730e8a1c1438390ff311e46d407cc1d5018503760af80db0e8652bc07c82d101f257e40af87db01b61d1438387052706442c3a187b3297e5534515878f04e646d421f851108724adc54780dd03520b2c8be82c32c1209fc1dc89fd16a62d5c5af8ab727862ce2139c0db2bd20b2a07cd5f902be1f6c06d87450e0e1c1425784392369036ea8c80f9276a4dcc10e8aa703120524bd695df12c657340c387e502be623c38b86a712ee572c99189d3273657e40eb83bb29ba28d42da85a701b63b7c13987652892573cb0886752b260a8c61e95db1d923f0c1af8241107e246c36d858d0d5e40547e445a782be03e40c395df311e1a9c0eb95f912c64c8c9da9373043a57343f285a704e60f2c7f8800f13c909ce07c81872bf21a9c9da9373043a2a9c0c481492f5a577c4b195cd0fca09ccb0845a782be03e40c395df311e1a9cae583bb12fa075cafc896313a64e6c9b9821d03120524ae687e5025a0f541e38579298e461a1c4c38910fe09021ddc3310d724bfa07cd51901f246aa139c27322f903e60af86a712ee4c8c07c813b0ba228d48c640f98d4e274c99195f52a9a1004a80815f07765374383870901f228242d381d702b222fc7dc84511a5d05668d482072c620564b0689a894130b2c06f858881f3537438487070e0a25f4afa954d08020fd47db93cb23522a3c1038159052e0a641e4858925ce56d407c43bb82be1a9cae595f52a021cbc2e692ff0c2a17bc8c383bb2ba24e44973858893cb))) (q (ReplayFast.packedGroup 6 0x48741f887ab049e57ec8b7983b28aa2f6c1a280c901d6202440e8fc717cd1eae9118be100fa1c5c4b080cf17b20b145f68bc303161eac1c293e104f525869118be1041e01f452880eb17da2014162931912c1488e107807d0a5e1f341c1979529b1487634b84b10cee1a5c165521b80fe2f0a478c0d126a223c4402520792ce2fa24b0c96117b148163028bc2892318fc3e386872dba12428fec3c717b547be87992231fa5437ea5590dea01340246418b5706ea317a145c6230515169e97f85a68bf317e4a228512a36b18ac9c94f7d9efa3e4414f8f78a35b3e0c938413d827a56f228dd1e10a3643e28c9d1932539467e29293f89fe7123423f8ff2a327464cb319238a33b1a4c97f9126a33712d4c278c64a32b022c01051938916122480d518d8bde46fa8c5c73b0d4618628c3d4bd300145fe2ba940a82074e649cd8103030945f601b92a68d1f004400c8086818f1a3c063517980c603828aac9ef294a56b2371c6e322aa49528bbc4330a313d362288f4ca2cb4de410e8a8722b712bc10e94e108753d362218f4c939719541ea89ca8363082c05981b09b434ac43228da0a1bb4a944c94f51a2b6112422a8f50918f231c86e8efa86db45f41b65163988e09dc7d04f2590663c94aa3515ba4c2112c7ba513ba2760d6a8a9c44b08aa492a8a3cdb30a5e2e9a5dcc4f3177144ce7c784f3204944963ce8726a22f52ecb004da18c8636826e4cccb08aa22fa052d16f02ae02941034dc59bbe37243208dc48fd3445c3f44fbb97da159c67e47e99f761fa288bc7e908aa112c92f50dd8896444a865c7072a9143267f1877da422121c90d4773935e311c0b08f868dc717942f491628bd7186499187730b9617aca1b8a350ef919e637182c68c27184c54487350cf142ce9e28d50a08b445cbaf4f2ba08a3caca694d538f3a1c92526ca4d30511c461a987111aa5412e2e193ff297140a6544877925fd3be62ec8737287e3be2792c4871e493b2629a90ed04ee09c48148ec8a08b4324a695037a9ce48cc6694f3b949210fa776c4d91e753af6c229478988f3af462345b98b8616e230dceed2d7e186a810d40306e60d846b24469812611a27edc6030e513f16825915f09ca45427e0d6df2e95266e7db8ccb04de09d44cd46758cea318a7a4c22d00e600a2628cc51191a31c4b2d8c909e87190c81049c9814e11da233c8bf1f72114c66543bf8b2e2722052c0a5077e119c8e24f27872231bc60086c121953bd65578d2f08863ee2777c26722a130e611a90fa92e725cc777830918713bc62a29342989b313424392249abb35747f690230912407a6aecd5d2486122c94c4d5d891e123491e45ad853a0a7c2d645b98b7244bc2df91308b7316f42dc85b72265333e7938efd06063dda5d8c6031761332e8c98ccb21b917562ea81f2918f231c22a84491de1332e7e09192844b03cc1124343889211541a18f489993052c0c14cc5b08e4d0c96a4cbd853e3f1206ad35101d6035465e454b8a9611d265cd0b3091a3e3a623cf431e72121c75c4239a94208e2085c0130052042c05e4c419fb63572578cccb199232e466788d7198929661c98a58940f281c77a40d5819e03545784c33816230ca61dc6a114f130d661f8c351876310446b8c46a03b02cc59f4fbdab362d0a76cc4d7206d039610780e48f6705ec024817502561eca552d01d0d150af615e8fbc93cf41141348ed8832b07e41018aa50309042e0ca810a8c1f183c4f3418197160602182c2010609230e3e388c2946f54c451b423d8b7a08f287ac38f25dd2dbe3d690f48fff0a8c3ff401d8a4a0072318c7db16dd13160a884c4857f18c415f4d698aae2592118c2311ad1344e1058d12a2431eec8b249e78fb24972132c785233506060c08264860b07d44f34229860a08a288cc7652f9d43d63db932e94b70da452d50ef8e164e9a141c3850505437e96087c0a1b74aac8f450d381662bca864c4ef2249430e0598c3ea17b5b2c26584d122de0ae4a5e509181623322847c0b515950afe15f9660a0a740d4aea814b2239336e3d78cda9ff31ebcb664c599ff2407c2268ec28ceb19d462c4b0d87020dbc5865049809e56c280ecbf907062cfa080c10105dd40567c5901d09ce4032783c04706863d7c77a826b1e0d3c960238ef306863c927f8ca7f113117d6033893c83934adc97385f4837b07240de937c85370a6c2564107820e00a27efc347076e1f027edc3ef05dd1a36034868c94c30f741f78a609faf00440219442946f004cab78a369e8f3d1c22a845124493d1e7a38f57088a3ce2530c20714c21f027e4cf6b09c63d727e1c5650ace300a7d9c4cb04993eae99395b121de04e2784d7b31e113dfe3ed91448ca316043284a33864a04d20e8c0a303a10d161a28347078228cc10345f5aafe09742fa806b0959089e030822694db03645364f678202525279fc78b2ab528eeaa58a3a9e5b072c0c14f2ba242138c89541cb839606fc1034a31801e28c2784d3a70a7e467478446839b261a0c6c84f259ea609a48ad4f1f8bce55e21e0c2070782471278ac7573109316662c8c5f18b63194633855905093c26bd9939a9e0b531465a4bd797ae15a42b38c9897af2f5c2b28bca9e07330c1674d359a6a5af277fd84f260e0e82776d23d203e120493a4ecfa21a3d141349152862b0c5417981470305) (q (ReplayFast.packedGroup 6 0x1f6c383858703ee07ecbbc97d30fde14ec34b97b30f8227fc3ab89dd08e61ddc4b24155815a030c009833d19fe1f6c67c870702aa161c0fb81fb2ef25f4c29d84330d2e0faa219c53b2eea11ccbb9865712c90fae3ed858703f61f04bd985490eba25944ff8c3b1d69055667c8cff015a0cf43ed87070af20b5c1f597d30a26382c0aa85970bde11044ee83270ded0fae3ed87070a7e1a5c1f9433d815a029419e852b15720fac2578b770166082c5b9863f28ce2d321f5c4af015a33fc67c80c307d6469c24843eb99fe33e43ed80ad0186469c38383ea87e754043e0433d815a33fc67c80c3014a1f6c3838b6d15e6082403e833d095e12441f5c3eb00261c1c3ab87530eaa58f421984a1002a0fca248c0130e0e281433784a307e755245bc951912050cf60528af3095e34040598cfd0c7e519c62140ad99fe1f6c67c87070ff60864a6d917f0aae0cf42958a011a0233ec3a683f30f6e1ee424884af0df633f432a8af30c7e083c03e84c70eb61d7cb1e8433095216ccb0a9307015a277431886c905b6176c666928519ce581462195572a8d02b657995191886022ca3380ad188d131e25787b90f6e1f6c26397a713a62772263c7db22fe1fec9b19365095e18544ee97510ded12463dc87b70fb645fc10c87fb0e0e12449b296732f665854b58963c89231ee438387db22fe5dd467b87fb1a02280410c81990eb61d7cb1e85b3150e17bc22089dd06ba1bdc1e98ce718861f24040875115e50fce2958cfb1a021f6c383853719ee12443e083f307de32fc46b8ce089231c1cbba895319ee33ec500865b092233f44ca86690d26131cb39986713b91246340844f092114de68087db0e0e12bc67e8af30c7e1f1c107807d2ad61f0432d86770d0e32fc49980cf31290cf667f87db22fe536c3fd8cf90e0e2db45bb8b7108361d343cb8847095e2dcc32a8ab90c7e1f1c29b833d07d755ac3e0433d96e215ec33b84a70d0e2d84b1e8513294224a41f588650b361b1c5b28917083e0cf48d8484796e2155c5b5845f2a021f0432d84910d2e2dca3cbcb6d083633fc3ed917f16e2536c67c87070f2e2dacbba974708be107c8d3808b1e711e5e67f8cf90f2e080c25497788f2f33e467f87db043245fc3fd8b77095e2dcc31f86550f721edc5b696150f2e2774a8c928a8f2f08643db87b919fe1f6c8bf961516da536ca918a2b25011bee3dc87b7308e1284b0a85128a6f196c33187c107e62d820c9c5870fbe12c2063c9dd0e0e613c31897750d76294a052c0a516762b244f18be703262fb43ef80c717de623c2578be517c61bec3cb98710a3a2fa4bc38707309e2f8444e82130a6d1e5e3cb86fb83262fb40528b3b018e2fbc2578be5085210ac90340c797c62f9c29489e30836031cb288bc2818f211c0528b3b01862f9c0c98bed08361bec5f28529043a26b445a88eb0f2e10ac5f4814d22ce334ca7393af152212cc2ab84fd0d9e2fc454b80c7198a26ba3cbc8bd101e22cc46a8ac90df62f94068819317da278c3cb484797ce064c5f6841b15921bec5f280d10a52278c2148457116622f446a880f0f2f35645ec82c517c2084c07546fb832612bc5f641938326198633d82d083272f8c5f381930f321e7c3308bf10aca18fc9dd8be30cc22fc431f9703178519865f38be3014a2cec0c9866117ca106c3318bd90f461e6433d89e307aa2f6c37d8bef0c061e5a37dc3cb0df51e5e2948fa70da622e44a387228df70f5406f87e307da08741ce988f14a25e4454b878f004253f44e98847020a1fb4a6996813059064e0528b3b17ce1f8c1f680c317c6087490e8fc717de0e74c4782790aae43aca8c8b9b17e20f5454b83cb21021e3c5ed8beb2f222f7ca8286fb0e061c1c5ee82d51232064c0818be9028a1e5c945800b0b152e6e0528b3b17ce3f1c5f7839d21d617f4c47855717c618fc3e386851256249c5cd965323fa2f7a875c0a51676623c2ab8be30e8629443648bf10c7e1f1c9ac87749f8f48143e58be717c6278c344892d116e3e9e20d852908b5333e5d8833a954712d49154a51b11e1e3c3a149e3a4362b224b0c1410a4a52b2428d0eb0de50296564896117c202945f4814117860dfc29294ad1546207c5f6880b145a21424b0c15b0f570ffc8ca40a5814a2b221c9c393304504561ac94a0814b1eac168815b014a2fbc3d5807d09622f8c5f687070fb648741f6821f2a9a1f0408a80df1786022c8ca860707260e643bf8bdb17c62fb45f886550c7e3dcc4e98739027604146674115a43a02945f787db0e0e0fb43e0954d00fa1eac5f6820f17b2033c075880d126604543bf8bf08f5702945f787070fb6056c564820f00fa12bc5f280d1113a2584aa6858717c207dcbbc842926a2201446a849f0f321eaa44ecac9243a1f048c183ed22ce2f645f08429113925860618be3095e487438387db0f725d1c29b96730b2e18347d394112a46240e0458c468a6f1d242ab8ac9095e2f945f184b30a7e2fac22f853713c6240a3d5c3a5178502963d58ac924462f8410f80a517da0b145ec866510a312bc5f240a587da2b2403e87a30a5e1c5c0ad867b0c0616ac331866117ba2f645f280df1786022c30c838510a23cc4127838b014a4e223d5cac900fa083c9118be10f562f742d589ef17da207c162880b25722f623d5d22317c21f8c10f820f00fa) (ReplayFast.packedGroup 6 0x605c635839d07360854a5a83ef068a08cc9b4824728fe166c9f383d1218a1c6413f824d188632a456f8c8511e6224c42f82a5075b19146474345832e31ac1ce839b042a0fbc4aa8a1f075a484c1a243ad92aa4f9c0cb8215296a06641e283ad0d8125560cb839b042a52d4c0a8147062e0f4436083b12bc9254e22a8ab28d83184c3ec839b073a065cc0a981718d60fbc163866d05860a3c25795ab018e572439890de8c270e74168419f8aae27a46564197832e04a40918175223a288452f41978252048c0cc83ef042a004c4a380170042065c0cf978d0e122e2c43c8744833f0fbc0cc8021261e08540918129128e0f240098a6d002e065c4a983d1025625540cf897d1406184a0cfc19f2b721af436088790e8125563a1938326fe067a4a9c21507de06640918129128e075c04e80a11faa00824a3c013136627c2494c9fb07891b5685f926a8c1b332c55784451f7108060fe820122910d16a2a8344862b0be44dc424b849659745e2424b821e5a52063c0c718be318c20d8c5f0ff631b46318565042a069c306857518ce092ca9186f3062a48ac35d84ca862b12cc8cd424b98be092c91d98511251092e633950118c6056c4ea86d52caa1f6c4a3984f18ca12d4915824b27a2546420f94892a1e52d484f87430b360c548224947899616a42cd97b31a9e4512265c4d109964e9c34794e0925348ec941841f2862503c9df90048c1b1feca6d86f32caa4a42063c0c712521a2a063c7fb128e1f64631852b0a3a0864257917f169e3194063984f12ce286430695012d6258524a3cc630a5614743ed821922fe2d3c632984f12ce2864a8084b109525852494c52918c5246656b80b5186d0d1e3d783471881239e3569332916b1f341c095f281db4e0c885944e80df0acc07682c700d601bc20091488a6f0b0c53481f9040614da459c1f904060612147c01f001e0a3c53445d5877e10f211ec7390c3107ce66b939e83bf099ca3a4107916a43c4083913f03be09ac8eb82691e52099c52e91a283bf08f48d981df2376110c8e841df83be20e497085d51fa222d4878883d267e07cc8ec82a30b8601dc8e1800b2a5212848b884b10cf64d322eac8b521e208f48d9803f03e647640ef8841114a1754006804100923ca483488b32386589c27b958b23a922ce11e91b308a6111c8eb918d2375175611e91b3116a43c40f991d90b86077c41e933f10724b84ae29171053e03048e1847f135654fc86c423d847a50c47e8423d847a5224794423d916a43c411e81df10724b8441e933f03e647642e180772386471c2ea91ba83e7503c0f945d5889a54648eb45cb81861fec32a41f3a36617548eb86a103be20e495f8107227e2a748dd97e70bfd077e0ef91d7116a43c44598fd1297247642e586a7020e12c40f99389059522ce0ef91d70d4e22d487892cb236617244c088b323b20a7c8b8809d266a41a4a3a8a79234522ce06187fb2a39077e0ef823d2366175622791d0847b22d4878823d1fa20a74151917123b21a842ea423d916a43c47899171053e109c8ec41df916a43c42de8107227e398487b823d21ce45f40ef8f2905f200ac7e8906915320c14042422d80825712083c22d14f2041c35391d6845b468c48c82b322e20aac0858f2900ce08b44a391d8845b041c8eb93e30be21a6c9de82d112aa28ba085c0750041041e48c82b322e222d487881071e52042c14e89291fa1042e45a90f1020e3ca448c82b322e20aac87b883925ba24fc8e18453089a46cc8e391ba820f22d487885bd12320acc8b882b9055639844d6829f12a6041c7e895b700164b7441c891f2972181cabb410780ce08b4020945311ce05dc0bf88b30216041c1034953935a019c48c82b322e20aac4a949ad80ce22d48788919056645c48ec8c3b234609d404391a3116a43c402080431fa241a419a829d2a19254e8d18947810e22d4878804100863f4483483071289246648c91d72afe46ec22491d08e7f1c2439f492988a650c48d949198d4e0b2a481c5f10d365bea46bc045010d22d646b88b5004123ae2f792c691af235cadd91d691af01149b491b32e9a11148dd48b5ac063ca4191824b236611448e848b39dd24d7a182c9a900c6003418281c726f9163ea5c92f91076163caae489d808255b4988933490cf219c7ba8f45089e3daa433c86708a2114c94a4867a48a115491d4865a14e3cea423d49b003e612a365d4810dea1b2c35d8f588fdf2d9c3f7936b26dd1fbe34583831a751e5e35e832120a63b423bbd0212bc11d76b1e8fb28eb701f456e42558026004400c825514f51bee5d38db3163e488c6c146c78afa15ec6db46879aa2219c6994681a9f24e9c3a987928cdf5cbc20e46699e461e4a32bc0372a5645f215fd4ab057e1f022f6cae900fe30da2edc20323f1162e8698cee8a93162c4ef43eb94da0fac508453780860612263d5fd040d124610580b127b5110656d87210e3e44c2219c3ff00410fae3dd98790959065e0b98196868b0d14082433d867a13c476c433da20a136c8184205808a5d320fdc0b12ef50556a91951913b90546b088c470896114490884871fc502b619e84b1067a02b467f8cf90026030c0aa87db03f615cc34b8707040a5de4289916702a2612a102c3eb2fa6382c10285ef28ba29221f5c7072eea1434bb995010e0e1f042f6945c83f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10648d640d981b211ba053c0a70a950af603582bc8b971ee45b740bd809202f40e395011425014e0298f068b1f17344c843f187e242f21f6c3ed2ba1158e7b18fc887831b141e045178fa6192a1ddc3bb2af914363ab96c888f7287405290c315a910f6104820b041a2afa213d00921aa24e421043f98a2e14542fb843c86933bbc884427184e21f3c3e48dc684e336243e38d8c839b04949db41c1a706442c31c404da15e01348458451089e14320aec4a12b810136a8c804d29123b92060c487012652e46ba8621090e0a8c32b8563209501be2de88c925c2210c48f90e70c0e4b4a026c04d281e42da026c04d1f2642d49b4903f054616dc87b8839107a4b8499f844d0b1e424a026d0b50bba40fc026806f01823c4c213909d20ae42dc14f90f710724b74bf4406f80de422c0e68ee50d4e114c85a406f8b9601bc82b9369207e0734772815d089a5fec849406f839a3b9435390b503823e4c2ee903f02ba1134849806f2afd070635090b70d4e42d4311827105420d2435090b7039a3b9433d89b5089a121c0e0909286934da481f42718b9607347728277207e0734772936908f50736307806921260d24b9a81cd07f240fc13890b50c1e019c826826b00d2424c2f280570b7a19ec85b86791f2600dc97c82a32af2188c31082ab0c5919e643b860f8c1e424c49e83488c5b415c53b909c8c1f09c485a97eb2116113c85741cda912422c20c8349212601a4bdd81cd1f2617b6020974c839b004c24690b70d3a07321a4d08b04e2111485a41cd9c6a122c24090b1213a566431584a12e8e21920e0d1c7213901be2e580c311160ae471a9337039a070477282b3069201bc2f6434984ee08cc336844d212617ec95b95e528ca0d2419a8c368bdb1a8485b45cb8d4e42d2037ce35053e01bc82b450d9dca09c485a43f9a6d2422c13890b5008a5d34222909284e309c4a7e908a84e342bc13886a70c32022cc398b4105a109c6221909282bb05747c984532862422a0aed04d07f20574018827121ce20f499f883925c216f428690b708f6163e8e3807721391436229940f21150fe61fc8f9305460a7485b90570d4218b4780847a87f314341fc90b68a1b0a7c82b8f1308f7114c84543f98d42172a1a4c349069a41ec1a2c2fb020d073e0e7834487df3fd475f844d20210f169278f5d089a49fa0e7c3c5083e165c96c800d087e14ec6a68d550022166c9e895192a4650c40e789dd0d1614a480b901509a214342a095010b062ffa1e2cd4d161602d466a4345a5b20044007841f0b3616649e8985129125464a07952328620d143f48d4d1aaa0fbc5c6852b078a300c2ba847909a24034243926487df35346aa8b0b07de02cc2438c030aea11e4268924924d211347a943ef843a0fe41f78ebf29c24e621fcd13321350fbe22684551fed0f166a68111161601f40598eae86a7121c84b4345a8624f446aa8d4d039e5224a8c8c59068a300c0598b0a868b4b64008841f0b364f44a18821903b659a41a241cf9f8608640e74345883e16649e898512862106450792ad03b5073e2ab855903b6066c6ad4065ad8e54cc0318065039d0cf6b428dd50c21054e0a98352862f0c5c86d9208862f0c5c8fd84e323c50c5e95584df23bd0a963ef940a835f063c0d74257b09e1b2a0cbcb9705a105ae295816a823b00e48ae40e1867a61a2050c21507de06640cb80a1023a060c88e818526fa0e7439982d100262e3c335866d262a038208ec0a1032e004c08e8187251a065c08e8613030d04761e680a1032e080c08e8215296a06640bb93e312fa45ec12b83c5058621e489c4257823a05dc1e4917b0142004c16895610c1d04761e680a1032e085439c8185030e52d410185cd03320fbc00989fb07a2538c1d886f71ffe26444e993150cda0a5a050c215032e52d41f78717014206140c3910b0e864e0c1018065029a0474116825707920f343ec876707a20eccbd387052a4e098c10a8185237a061c9d9867b028e053492c956520fe1ddc7e582bf018e0a94147841b1fcd0afe13382751f890a962dd9281051e2efcc34858f2c6d0a3e19e830705f6416c26b906084af0f24168411d83320f3449440a1833204740bb911d051e02849f383c501af0ad452f40a1851e08540cb94b5023a05dc88e83d103320fbc9be87310e6e0a940ed80a1078a4584309839b237a1d241f787310e6e028489b85570d924d1c0bb839d06ba496437b83b104c612bc9ea8a5f2ef20aac06b975d08f63bd418b8f87135e095c68083f919cd028605082be862f33d41fc8ce4854b047410a819907de4fd2147c39d00260a3c2d4859b0d7a484c8a2428f823a08540cb94b507361a3c179411d87a2065cc0a8147029231ac1ce839b042a52d40cc811d062e0a3c1e287b70762098cab3428f823a08540cb94b5302a05241ce839b07de0ec413182c7056e0a3ca558fe4823b0e741688a1f27ce04741528197302a051c0a4981718d60e741cd8215296a06641f787d918821cf49e683c51d921c0c51f86792bee456c350871900aa20ccaa38f070bda091e15188c6823b065c1cd941b28fe012c6358215296a4f9cc0a814707a20e74123859b218a29e49b483ef302e1c6412682f32b524b1401582a502920eac0ad915b0aea047c43392152c223d1c76b86cd023a121c78e807f163d0a960cb9815028e) (ReplayFast.packedGroup 6 0x4fd2076d50101d90d46a8083508b4f54042d34b97aa02437a5c8d50122c92e3ea808f3a971754048c347b3aa021eca5bfd501233917aea8085ea96f354048244b77aa023cb25b8d50120510406a80810096df54046624b6daa023f7a5b5d50124f91946a80865096cf540478441cbaa02072a5b2d5011f552d86a808f669477540451d45b5aa0216d25a9d501179d145ea808516969b54045bf4b41aa024d0259dd501299d163ea80858e95b7540488a4acdaa024712564d5012b9903e6a8080f8957f5404a4d41a9aa0206a238cd5010e3118bea80862e88e754042394ab9aa02513a54ed5012c292a66a8092729527540495a497baa0225ea543d50121010996a80826494f7540487f4a5daa02403a52ad5012181294ea808fe4949354048744a3faa023c32517d50115252876a8092a48c4b540431249f3aa0227ca4f0d50113c12856a808a86942754045244627aa02189a3c3d5010f0d283ea80984a940b5404b564a03aa02516a500d5012d0127fea8096e6934b54044d249f1aa025ada4f1d5012f65277ea8097a693ab5404b4749c5aa024fca4dcd5012b6126d6a8092d49367540498749adaa0256ba122d501048912dea8084b6935754044d9499faa024df24c8d501265925e6a8092fe92ab54049754207aa02081a4a7c2bb2e6124dea809084824f54040dd8127038e2a1a498d5733019215619092c28f8313dc3e047f785f60c1c832905b088a417214bcccb052e5272343c30900990f06688868716090bd6107943285cf003c96d425580864b0a0c0d75b072a1c240c0986b30720b9a0c0d5012eb6453c1e086bd2bda004c39a82550436060442a80fd262a26ca12ad14f07821af4bad87f707b60f6417a90350f1e09523fbc70907821cd4bc685f1229e1af400985cd0b661fdc16843c1aeb60e543848b410e821f44173c2e701420f6a12ac21504a90606bc685f10296453c1ca821b030201ac15d83c12f950bb68a783950e121f6cbad97910e8252fc1768a8892530844a364905a1aa2e44b9348eb973a01ec6414133aa02010c4d981790265239e2de8f1e8a37293428d48df8416083458b48b5aa0208547234879a912579a425c21d10950d5e0d38357174e53bc5c14357821e04446a342eb80220bac1ab46818f261d5c340487789422d4a14dd54f0535219627784f10099211ea8094d50de50a7e14f95768fd3540489347d3a2b220e23e0c4f500991ef60408c488f73540434c85ea8f6f0aeca0f4201aa020acc89a82c70802100c10093408f2b182445a4789841606dc414882b103a202cb3881688ecf2f4c0588c488c9b271452a458b8c9a162c052470f9b06365c31f8d928dc32cc4597863f163d1106220986321f11b2e38e804c8d8b20fc48d88e6887b10f45668fbc8d8356bc3a246ad85864e24b9c46a592f24102325c31b2bd9180603f80811581175e2e888ea8b6314f408f45ad944a0932299d013204e261427b929083df175c31581ee89a714f49138846899f4c54a13446b8d4a1cecc22441198da190461b43edad3e0fb214bc4110b5a020c26982a10b6108ce1ff8fdc845f0ffc799422994ee5ab4916969f0bb61f020eed3572e05073e3ca8d5282c3001c247800530a2471c92d9251005b4efc20f4007800e00b202cc5c311d2237c42189370c96090a003c46b000a471c7fd82330c765224762805b2a46614496c841f204a404400780110b32166c9df830d08ee4e6480f84990a0201644248931000e20ca02cc839107e22a448d84310b22204a003ca631995001631d8005081a188423f848700b208cc0b084cf1fda001c3228ccb0b864f440e781dd064e0c4c7e790251f1e4b6420f800f0b320a641d592e920310776119952325b2107c0ee8f34839f52242e18021045e385c0e7902525921e3c9b6800f07624b0477c41cfa7a23e3c70b830d30a24b6420f81cf2022003c00885990b361e2454d939905320a5c86f8fcf07560acc285822925d21b8a003c00508fe121c2678fed00b2170c310800708d74f447c74007a032001ca919024800f0c3449886011072210480892e1102a52247628e69000e03cc7e796cb0a6611ac24c844b0a763fea0eac1d52ade4a8a325c6452e01133eac58161800a11fc241923d090e50c480f4059800a11fc2418059247a4da4896405980b2001423f84872b163fb202cc005090e50c4016d3691f490016002864b200e18ec626952324f61d0c8f9926f0e3e52247ab816527a242640c38bb8800b192c803848f24ea00b4b4e864b200e18ec626936924de18ec3259007189a426488d85c3054652247ab8035005a0584a91927b09e60c344cf8b8500b2001c00283130d5900b632590070c763134a44864b200e18ec62693d10c96401c31d8c4d091e49d47ab909926d2446c15185c3005a056c748926f18d64de4a91927b09e6253c02c9269000e002400286ad099e160c96a46ada236088c84c91c1278e03cca264679829a5adc50a464b818650c4912848903b249d2273c30d0b7e1ab4273981d11d2237c42189370dc224c2300c83f1236210401d830d0d5a180447340c18b860302100c1ff04010c16a8083048b8317044d546398f7a4372316c21b1e4d0f063dc83c08777561c1dd460faa022a622eed501266114363ea850c868f1eec1a3406b80d624122edc7bb0bb5152e387917688df)) (q (ReplayFast.packedGroup 6 0x904420883f102a220c1c3800118f6324c648851d05090b6608c907e854b0854080812303960a0c0c2814b036212bc152800f0aea1fec2c082d107922cec16592e708f2047ca7842a58246072c04381008003000420d908320fa1124843428f949a038414782fb1562418a0e5c013001a005c0a481cb17290a0e009812902e622d20dfd48902030404091412b865e4852091c2a52ea904062ba81230aea08540958283020202840cc82d903ae06fcc21832f865e113c7a6432f865e112c2248f40865f3cdc90c410183ae040216ad4e30d2e211a080c2d509621a9c0ec82150aea04ac141937905b206fc0c3810107ea1fec36683db073630ec19196111a0a0a8c85042d9a5b2107ca8c98510b2e29ec1a1925108963d7a16ac4af119e0402141c1d7042a15d4095810107ea4de414181bf235648520dfc10107ea2e4416841018aea085408081d7302e4de409581bf0507107ca8c98510b2e29ec1e241bf8ff615d408081bf03ae605c0c3835d302a052c0a4821502561604141839b01422cec90a8739049a0cfc69d4283a6f2061c141824d1b2a0b545c88a7b15921c3c6c9955f2d350b5690a84b72c221a9c3874283a48224c453d9214820304040dfc3ff037d08ee50a843a837f075c0c3412b910e31ac4ff4123842a048c16c41018aea06fc080814d0a32334c8779816820308ec1ae812b0aea1fec10a8d9b01420bb4197820313fe0404141833f0a3a367458c8d991ace321c6bd86d700fe0b5444484db1e410cfe6c78d911af222b46b2432f83ae60520dfc5750ff608540df8d9b0fb6028459d8069029201b45bb41bf825608ec77f8575024604ac50c868f3099048e0a68013042a60545bb8123025206fc0368a6d169a0fe42d193a6825708542ba823b0736366c16c812b302e0cfc1979380867f08541e69315071a15d426585a30b520a64ae0987d08f23c0a197c12b042a08ec1cd8d9b302e15d416c8069029a1ebc3da8a5d095206a216cc14d0a2a146438584ca847715d40d88d9b01421fec3ed821503ae06140a48b3b030e5224129815b04760b648f6874305f21f6c38b87fb03b20cbc85098411f065c441c480ed05df2f3c1a442d9842a061410181870ff60bb405087db05b245ec5b095bb06690b663fd8575014206c43ed8215030a052459d82030026417c373872f0ce612b44bc8abf08e21d8a11dc5750362366c05087fb0fb608540eb818502922cec10189ff028e061ca4482ed05de0a0c16c93a520661ae411d8b7f096108ee00983b10b1e196c0c393a50bfa52242ab84af04760cfc526870f20010cfe1478d970e1e1a0a16cc743221647b43fb89df2f463f2a141cd3d0a3a34ea129cd830a3a361211dd463177619343a18aad095906c62ba8013042a05349798a810256048c0948a0114ce29b41fc93a70b461c2cb3d4143aaa223ca065c14306ba032c8ca41438286346c11d8d291a3a2bfc0658b7d00fa06c211dc1431a3608ec57f80d101962df417a8807104e23340658b7d15fe55342ab8d1d197e125422f8d2310622fdc02f96351a2e0f1c688423b9a3e347457f81431a36032c5be807d095e34940d88d290c7e08ec6908961103e24bcb818c52836355342ab821f01962df457f83d50ff62a5c6888bf71a46043c6b98191100e209c0d8423b8286346caa6855715fe032c5be807d05061f1c31f823b17ee35cc40689332826094a11dc63f0286346caa68557050620c4691874d0476094e3e3893312b61a143b585fd0d92277211dcaff01962df403e8bec82872bfc0658b7d041e0a0c1fb88991126203449387db00fa4d440738d1f1a3a02cc5fb87fb22fe12bc6948d2314ae3492065c28315fe2f941ae839d1a36084c1fb8aff05062f94629839b1a220e5468a839d1a360d745138899101a28b468f8be7112e24bc44a887b109e01fc30387cf0d0a5364344827d04f6170c0f580cb0f46187c11d833f02860b641294be585060b1c3ee8c53197e060401082cb111653cc35387430e8a52bca8198730daa41fc7e582a30d422f6a141cd2717de2df42978aff00fa2fa468f80d117ca0bd4404881d11ea213c4a189ef2b3e34546908c530c120e14141827d04f61ca4186824f307634423cac2130f292fbe5f28d2717d22bfc629807f0c1212c4c2186a11a3a32fc05a80e7100e209c5f78d290c8a3dcc445902297df55342ab821d15fe1fec54b8bf72f6a348a5f2cbe91a4e346c3e68aff1a3e03445f294d900fe314a4fbc14d0a2a27dc2564bed901a039c05a8cbe97d7053410e84a1094a40dc1034be9a67a2f9e2578d2497cb0e046294be38c8658025c9c27b049e435a5c2cbe317260d7c5c24be386ea0da46964be18f8e53425efca1d14a92f766a8916d1bb52af6368920c847b1a9c11e4a09aa26282455e4bd99efa0a84151902a84434384110804d0602041a110c3030441292e3c68b6a8dab2f645254349a4d61b541a44bdb97ba099c13a916897b32f6c13382751f61272e35089ca979f2f645e78bdb091a2f76897826f21992f6e7d2826f1f292f662ca848d14952f3e13382751f6212348b44bc39ef63de41358f8e8cf3540433c44d3aa02134a360d5010d8108a6a808228977f54047654997aa02265a4a3d501128d0196a808064977354046b0489daa0222720ded5010379131ea8084c690a354044284b9baa02) (q (ReplayFast.packedGroup 6 0x242c4918f111cae029e08f850d1b6902362f48e6f0b62395c04885890c4614f49139847011a0a542df85810b06278c73989f3274e389401a80a7094212bc73684491cee03f47598e5b044a393207ec239064603a430c40a7814e11cc2878206811b17a473785d70b120a5471c813d091e39d407e8e710a7a0234b658e5a811b0a5471c85890bae17a4737813d01fa39c42478e75026220fc48d853d054600dc2bd808d12de18fc6eb82950d4e39dc38d8e7282634c141818f1b1cb503f62478e75006e15ec25c84e711d2238402c8e25108623e417c8303061252e472d8e6501fa075c2e583471ce604c438b871b1cee462c30c869307e504c62be853102b602040988dee827b0a8c01b85bf0d2239c425c856d11d2238c73a885b1006210c99f85e3260a389418183091cb639940eb83ff03963b7c72b92cf00f204f4a8846918d0639d43b49595121e242c4868843124624ec9828f1112de0be472b8a9b1cb51a0e3d3857b03c607c43cd853d08fe12bc5918dbf27be324a2f4c5d7052a1624243857f01a6231448595950bd239d42bd8daf0c8f15d42c545e98afe034c970891f1192210c40184870c4216fc3d381e303e21e6c2f482a3017252e49ef86468bd34da472095192912391422a8de48baf0a542eb85e908c65fcc9e88e748bd3162414a85e90d221c2c9e880ff0d0639bc29e958d2916489c361858114051a0e2bf868301a6232442185bf05465f92385c6910d9a13cc2bf8e2526d254640168e1f2912601c71482a32fea1f4c87b46cd8afe39cc9b493d1005a39047168e8d0fa6178a348c4ef09f638b407f8691083216fc2bf85810d9a4b34746853d244e283a366c57f0eca1b5c0eb95b30af23904c0193050fa63a32348c2a32b6639022f4c5e90d2200e42778e99091a25322f4d3d130a217a42798e988d2339cc26c8e708d0756cc71c46738afe15f4b14464d890e1234737461f8afe390c982883925c2034c74791c72a3252247418ea5089a37e22f5c44d1cfd17a6c288e2a8baf0a5427584f50d224f44739458987ca1624750458f812615fc2bd84852fae0fb22c4c3e50b1239e42f48e870b1e37f42248ea90b9e175a2f4c3e50b1239e42c797eb1bf9175e1f28589084a39e22c7c3e50b1239e422a95191d5116261f282950b8a3a84277844f06823aa474a853988863a1cae384511bf912de2479594895738f4721802d1c7d11fe2bf8da288e3395c04b8e6e88c713bcbfc445f8886384a1f6c57b090a5f6a1e6c44f1c250e1e2bd8df31bf21214bfb4341890211949948f18865f1aacac6429b9086243a14cc7db01d10a5614a8ead0532503c73d429985320d046ff4299852a3ab414c8a9f1d565cd414d4299852a3ab414c8eab0d32022cc2185eb311d0a6674482951d5a5cd42228e7a852b0a6414a8e4b0bae3aac14a8e4b070e37fc229832e870f0a6414a82051c950a6614a8e4b1d120a647558445065d0a6674482951c960a646ff8447065f4da473d4299a9fa0a6473d4295865e39ec14a834188a23a8a19fc47f2fbd0cbe19794311c390cbe19795191d550cbe15182950afe43dc41c92e1089a034c74491c71d2d0a566ff82951cf60cbc75586a70116610c25887db0002623c10e82990d1a12a4c079873029a5e1c543898b14c10a6614c8e88865f37fc14a829b9cf6113c7514295852a387401b82a30b8653f4755829b1d2e471c744832f0bea3952197c5e50afe15f41358061254e0a964578430853753f475582951c3a15fc06988c9108617d4a5c826b1ca90a5614a94891cf50a5614a88351d2d0a662218ea2852b01042bf857b0afa188423f8463118222acba689111d12015c03384310bd23952149c8d511fa127c3cf853885074e04a4f821d0fb628bcc4741cb8f4e1e6c14181cb1b110a1603e82f5285e05a2141c57f042b12bc6c041cb83c607c458b93df19050716000808a837f0a541f68a050b4216a40a591b683534f146688d490c8a357a0ccc9ff0b6a12ac258866d0f7e59142664129847610e44ea819926c9048e01d930304850406109976281af075ca6d40018ff6085408081bf024615d4000817d02ee070c0e58283072e1a3c16884af0fbe1a5c507980502520c8c1ae8075049a07140d4899f0192035c1fc828516763bd2142caf31a0210546734283839600043fd83408397070c080800102ee048c2ba87fb014244741e483cd05a2580c0bb80130fbe611c52f80d70d4e1a5c1d082b910f22db489d41c38ff661020d8c9912f71065e973829a825301040e189c48003040410a80010406018c0c28129010d000609181010396244415284b10d4e040409181cb050608540c281b1054a205c0a581bf0002065c1e483cd05b1065e0008101262a048c0e588d70d421a9c34b87df050608540c282a5029606c42ba81bf0ff609040cb930926ca4e7a120cfef172d065e10a81cb050606140fe89c5102e155c0cb82c3050a0f4c9b68fd68003040410a812303960a0c0c281fd138a00ac98a88d70d421a9c34b87df0cf606c41528817029615d44ff8557037e1fec0d38717014203b45b0800107a616241498241051e0a161428ef518690a16177899b19dd0906578899b018d00060ad819707b609fc14c82f90c3a00047e5907f04820bbc36a8bdb05461b6a120cc8f18fa328ca478c9a800316ec52680e1057e) (ReplayFast.packedGroup 6 0x2fa22fc41d0d4239e220ec03d083a11cc22f8def262a11f425196b888fb4c548e984cf1cda00cc23e84839cee1124739447d8b9a1a8c4bc89ad0c2d117e22f86a71ced11ce0198471295e38e220ec41d096111c6737864d0171117e22a8e72883b00f420e803d0066117c2388e6f0c9a02e471c84730d561aec35e980b1cb511cec2c8032817315fc06992e1123e232442188030f4e078c0f8879b0b860a8ca5c80b927be4b4a238c5731ce6160401984a10946150c73685a7089239da22fce730b0200f4019857b0af21de422f846317d65b1432683f31b5e1c1c2948dc088c715ec2be8c2f0d8e02cc599445f807a15ec218864d094239b4225808b1bdd107673985810b0615ec2be8577000215d420e8dd30a562ef220ec57b1ce610c432684a10066107438393e4886336bc2958ba8883b00cc4988e77089211547368def0942129c21a84a9276e193454e8e25228e136c73841db8aea066c10c81da879b11943fe95208683121423243338666013c2c18b790002265a19fc033053a395c350948c85371a848da8032807b00cc01e8e0105364f3c704429b9c2600f4700845f1c1a1144bc18de0852b17bca968032844b1ad407b84c0827b1e3401940798c561e34c0f403d9c26016c704803d089e386201ece1300b6382401e80791c2a13b4112813d05350896709805b044a382209ed5c71c1e023454f8e1a80f300cc03c95231c1101e603c84f11c2501e602d8e09007a01e46f0813d08be38320ecc5d30d325a1c05f413d9c121a3409e8e1b011a383c0ae84a10bee5d1c0ebc58107e504f6019878b308102fe34c8931138e18a44bc407980b604f4704405baa4600ce03c803300b65464a448e191bc21154709405ba86200ca02cc0bf02ea05ec4f84033852a0164019805b03b239d202dc03300b2118c14a403380b2016c0eb803308a20f9414a83cd1d39016e02c807907ca0a542bd8e091cf239d43b4805b120e0cfa02dc0791c120a541f28e7900b239d43b4857b00b60cfebf0857080b70a541f28e7900b239d420e8e6f00f23824486893b067e0a5445483e51cf2016473a841d1cde1da40eb857f0af6389402d8e6d094237342868dce80b715fc2be805b089a10c473b85e10b22204c36c830d0e2e51bc71c41d780b201e41f2829503ae382473c8e751bde0d0420e88351cdd107624197d48683075c02c8e75052a07662758e7283af016414a8463068201641f281d71d4e37e40ec8e2f23ee390c01f808d1d1e0cfe0e98a2883b30f9402c8ea7007a023441a8e8e83af0d041f28295067e00f40ec8dfd00823a8422181d6867f0d0419f841d007e39048fb8e2c883b0f9414a83cd83b23a8219fc3e5052a0cfc7198dfd23ee39242278ea9285a25c42218e531cd63a1c13383092b8e236c23e8e94867f0a541e681d9089e241c01f92e1067e110c20e84711bc647dc6f2447188e238f4ae38e3a88e347dc1028e26883b38c48fb8e4486830a5402c807907ca386c70a8de1091213d4aca8341120e00fc45492e11c060cfc70797cd1c0a19cc7098e0d089e571c70c41d98b8a07621e6c4892b290d0614a85c500f20f9470d8e1503b31224337959480b307640618058865f027c04e847083b3076402c432d88a2110c6fd8df1094217bc77889e0860737ec4908de483af5d34743406580ca000451b405980f20f9414a8e1b1c120164700803d09f602347078e13089e386422881d71bc10a6e2218e0c811b0cfc994962680b301e40468e031c2601e402c822588a2378202cc079052a13bc02c8e1107ca386c2df89711c0e1c7c1848225113e228c970891b067e1b7c1978e0e844b01e414a803f09de113c70c83e51c36589c70781d78886571c7064059807e01e41f28e1b052a138c4a684b900b20c247038e1308a225c46f0408d80f202346f0813d88a2384a046c079065a4e941e68e1880f30a542c485bf0bae023401c848d129a0d0403c8e8b01fa3a62053c57f0af6369c22184a11cfd01e62eb808d052a16242df848d0682029c03c86831c523a342df834108a2110c6f997831cf901e601c85bf091a1074451890b096e229c421889f11524b7409e930505f20c0c72f933b15360eac03c8e58814f0a542c485d7011a029c246876508fe12bcc1340a7807216fc246841d114e210c2f188a3121612dc44f88a90af6029c09e853d1b5d04f67218e9d026211446fc4131840a5f3474186731ca1029e2df83411d1a00e42df848d083a229c42185e3068238f4451891b089e3a4c053858d0e3e5ebc73340a78ba20c2c4388e66811b04c404685e90bae162414a9369027a4f440538e1f1c5e1da425b890f12162434421892312764c14788896f05f2388454d8e22814f0a542c485d70bd202349b48131027a4f440eb84b3014e12ac186861e814f175c2c483e5052a1da424784b7121e242c42189230bc63c440538e3683af38f47478e29096e0a6c2f1413d805a5464a448e931be611543664131811a17a42eb8589052a04c474584b911d2210c9e893691c52178c71e4131811a471ca8c948930a23a6c2f58df4811b0a542c485d7011a39c425c88e3121212dc73a86470bae023473985e91cde15fc2bd857d1ba637345f584a1176a23fc2978dd881fb15fc2be8dad1b4612845f588ff228d02362f48e6f0bae16241f28295011a39d43b4848f2b2a)))) (q (q (ReplayFast.packedGroup 6 0x128c25080a70682539c37d8daf0fb61c1c2628786814f00f409e8079091a55340e580a10afa1b1c6dc81db0536306a03cc13d00f20f440538e9d089e3a92053c033017218ac053940b026204f401e848b035a306203cc0b9027a00cc03c85391d4104c609e813102ba13dc74e415d8262028471641318142057409e40b9814204f405c815f0262057627884e91c5d04c601e80b9050a057423292e1113e2304455815f014204f453a844308a204c41998e1e8263163c0e88131070d05760af80b9050a028409e803d0af63a3c714815d035a15bc48588a314ea110c2288e3d1cfa08141c3415f9d1a02e4142803d08ca231448580a1027a00f474e8e2d09ee0fb205cc0a1027a00f40af81e31c5a3a342408465118a239405c8e9909ca5f6205cc5730b0214fc0f48e9f0d4e02e20f4c53f0a8216042c1813d08a637dc222899f1d022e3c34682d6817300f409e8481006617342d389ad2d0e3a8405c96f11c81078e0af85730b02155c050813d0066078c22781e909e2135c12c8e2b0b9a1a9c29f85a7135a5a1c353803d027a12040508e3301725bc470f41e9807a04f4240803900661b243d387a10afe02346d18db5277212bc6d841e382be15cc2ab813d007a00cc36487a10afe078c0f8879b02ba07a474a848d1b4636d4257876f0dc2256c228989483d3057c2b9813d03da00ca0afc13d007a00cc2bf857b0afa057c1418481091a3a542e9878b1ba637340f4955b0e0e1942141c57b1b5d057e01e813d006615fc2bd833f02ba12046d384af1b7e3074000815f0aee2ea46e1852b05050576050813d02ba38a219fc033034e1e3c2bc43339c4e08146f142d78a7e142c0eb429b807a1e9c0d68e83067e28f2141c03d027a00e47508e8d0c820f3212cc0a1027a38c42788e9e83d31e2c2e9869d0cd61a6c54c8c3b2a8905762788e8c825b239411240a3a5a20892050c03d0afe15ec0518001025a02845958c270166369a050c0330146087405086bb2736068454b957a814300cc05080a3025a0874086815d0ae60efc16b814d0342334c37786f327aa2a520aec00104b2153423887b5270104b60ae80a301420a6c000821d00662a5c0f496c5066603fc09686f303431c1c141412d829a152c009832b025a27dc5a6843503410cce009984f19a64e0437984350f6a04b4a6641e9821a00cc36487a103d2078c3cd857d1b5a6044b2b8dbc8537057425780a1027a00f40198481091a0a1474a85730ba6614c79f8e8d2d0e18a44bc844f1d25057625780a300020874050813d007a00cca7c8463309e334c9c084a90f5e161c79f833302ba12042468e9482bb15ec6d78dc10a5205747204285827a00f4240848b1d1d028e050813d007a00cc0518481091628ac74741ed889e076474940a3821a028c0198a2b014211f4a0c82190f5a161a051c57b03c607b40f88ba908620a1459140a1814200cc0518219066253242c340a381420a6c05183bb094212bc239847da9ea00ca239c0330d921e9c3d2879b0afa539cc478dad1b7236ec301852922050eee0198331077511c601986c90f4215fc0f481e30f3615f46e58c252cae37421ddc0a10536028c019857f0afa117c1dd8471026a539c6d2447180661fec00094e3146211da22fd3270002554a1ddd4c907761bccc47940b02690eee3fd8135311e17521a0c5131ff21452053c5d30f021a7432740a1814200ccac7845f0946129425084af0666029c1dd878b0c56604a053c0330b02277c01e80a71d3239047408e5d044a0cfc4748e9f108612fc1a040a7807a04f42468581006603f426b80a71cfe150c2b9833f0b4e3a6a1ddc03308be128c1dd83d088bf00ccac7845f077e23fcabe445f9de25d1c2c18581083b285452e43d1827a3a842278ea8877f04f42bf857d1b96106c6d240a3827a00f4246848b1d4d02860518033027a10647da83210d7a4abc050800d001e010c1df870907a21bdc3ac87d1218e18bc251847687a300cc2e985cd1d52114c6fe43bf86421af4a259479077e174c8df8f4e81433ed419088551da20f4405086f2814700cc09e8419083a00f424680331f6a4abc22f8471001e028c3cb885488e30c8435e92af27361c4c0ab847109421462238c477299218ba22fc57f0af615443638da70942530220ec3210d7a4abcac789c300860d04095930710ed0d0654494792d562dc200ac73515121ae44d68014867f111409e41d19c86163c71e415d9d1a02e4750413d80b600f4019841d1cea057473b85cd0d4e293c72681d11cde0d0446088ab0ce639b42f796f10c2238e439a872f08e239e409e8627303d0746353803303a246d473c41d18d4e00cc2e686150d4e00cc2e68a4f1c9a18642f78e6d0ce622c442180330e723994a578e390546099cb37415d883a39d401e80331ce611542248def1cda117c98e8e39006e057473c833f03a239bc24283cd034e06b48878e2483a318ac250987f139207445df935e82bb00cc98e8e390d1a11c4250815d27aa168c19386f50dee1dec529445f9ce611546f784491cda1a342fe803308e6117c28b869d08f911ce019847302ba12243bd8785142511ce01e84731cf1122601984a102ba205c318924088bf39cc22a8def089239b42fe845e88fb2dacc39874488bf00cc3c680332abe556c3189526883b00cc20e8e790f16117c32a40bf8f16) (q (ReplayFast.packedGroup 6 0x301a160c641288107760528bcb0c82077432087c7058255342ab94ed1816306436b83c717f50b06a61829b8aae553214ac52f0c063f6c14a8c23142e306214acc190da60f545fd428584ae2d12141cb45070a2f2a12bc283183e180c38b8285183e180c5678391072e301c5fd8bcb0dfe01fc12b894b10a609f411a80a484af180c12b872a850b2b3c60f86191796029403f8f31050a2fec9a38c38850b02941ea89cb2f26308a141cc1f04b3180c5e580a506f62fec1e383d51816308c3a795391256249c17086cf183104565678259095e305c08a822500fe2f2a08ac35d06d60454603425984b209be1c08bca84b3307c5678ccf04af14a460c42318a3a3062112c21301a21d449a88a470f32201461088d528c2259a011c1f5004507c6b9e920c83db09bc86741e98faa50820a7c4cd10fa16d400c814f2e1e0d6a0f1c21b0296546a0efd2bb2bc9076e65b8c7906ca31b20ecc013029a4bcc9c0818500d24c540d541d58e3209320a8c151135d074662f8c370c8631a20e0c39b03820b6a0e5c7b50e0e2e3a0e3d5030e8506ee75d8ffb08963b120b1c0630959057e81c84fb225505765a8914680b33e8c8944049809201644af413da6be0104b63956d1226267a09bc3070d0d04c6ad382ca824f2b5c0008b4f041e049c63482c51232313c61b80cf026231843329447100a4c6415782810792316a098c127095e31a2096c2f511a6593a093c7fb18da2b5c31f8c37016a049c40388cd2c9e318a093cad700022d3c05a807d01cd03be1a782c0817f2d2c5a18377167d02e63fd80c2814f4aec97640a3894e10e2050c0131329027e0ba8173004100ce01992e4813700cc3fc40978066245a046c9790fd101e650e826280e3261480985330f8242a202dc3f9087500f613b8ed2806700f414a803300e2016c2298e9e80e3016c6fb808d007b016c03c8e808067016c0198e730bb2016c01e93d31ce5016e02d845100e2028c0508303007901c605180a1013e01c402d84f1006615f42e4809b1bf617340538ded02c61a9c52780971bce1c5c0ef88fb0a61029e04d80a3014200cc11e8dfa8147113c02d40a1811a027e03c809b1be2022c03c809f013637c401e8071021a24440a49584813f01e402d844f01723a1204dc45100b701e401e803300b653a4736405b80b600f404d85ed1bdd026e02d8455052a39da04cc21b29c101c601e803300e2029c01e8099038e030a04cc071013e00f405080130132026c0dd8a15136d026e03880a1007a352c04cc03d0066026404d8aa7136a4abca3494e9065e39c40518e5a814300f405081d32d49028601980a1279e00cc01e80492d7602fc73882f906420cac72d8e65013e00f402480f70d6a0894474887305c60ce4ab78f491c9902fe4af803c8143074c01e409f80f200cc9e78e6c80e300f401980710d76027c024939b014202fc4f8814d03a65aea05fc03d009200cc05086bb2736004c07f802908be0cac05f92f3128e01a481b40bf802603fc024802908be0284b1296bb0b0e049c3d7947281430874bf1409f813e028205cc23d0065027e03c8e27011b17b401e407180f200f40388e2b1c4e135c05c809f011a113c718408d80f2389c2f782052b8e603c70f8e29309e00fc04693bd1c6502e603880a188a2378a04fc0692d8d025e2e685ef0c2101c62278451014201c405c8dfa80e301e401e8033017237c40388017013e0274a848df31bd24c1c04b92af118a04b46f5407180f237c400980330b9a00f40248071231a54249cb86592fa612a4257833c80e301c403680bc8173227401e40a1807a012403c80331cfe37d474d8069301e17742e68013010a073412b4079814201e405c84451d3d02e622180a180f2016c24140798066547c03c8ea100b6110c73c407980b601e4050815d1ce1028601986bb0142004c31d85cd085200f405c956f146e4bd4a9993992242527a05cc03301721a3cab240b9807a02e404c809b147e4d7a05cd3490079028602d80a11ce6112c6f740a1888e110c6fb4079807a04dc05080791ce5028603c803d006602fc26a84db017204c411293cf1cea028472d40bf80f202fc47088ab0ce6016c0774137a9d200ca098c8e1115601e401993cf0ce603be726803d089650b46f740bf80f200f4019857b0afa5f6411284bb01de112c2248131279e02fc3078dee826300f471292cb1c6102fe01e80330172012409b8321279e396a05cc03d0066029ea748e2480f3110c01e803300f2139426e8e2d1d3a0cc40ea40a1864258ea03cc0792fb20894223803d006638b46fb8e5d00921774190860f060a08c203cc8e1115619cc223803d1bee50b4727403d807a04f40508131014e01e405c8e2d09ca5f6422288e111ca3a7c45588a30ce6102472789031d4102e609880a7088604f203cc131014e00cc05c80790b0602fc09e815d88863a62098c0b900f203f62c1858109423bc4ba3841c814f029c74040bf8a7a611c5c540a7817201e42c180a1027a00f4019844f065a133c7138e8509e2029c2b9853d03b203f42468e86814f04f405080b900f2160c227832d099e389c2788e85007a00cc1419227091a02fc74340798172028409e80791c5a113c22184511c62389cae38de280f300f409e8079091a04c425780a6826304c423f40a7807a04f403c848d2a9a04c405c857b0962) (ReplayFast.packedGroup 6 0x2f44c0867b107a4cfc2e091f1099e41fa174c08f02161094797409d85ae042c79783e5013a4d244e640bd82163cbc16b82cb0556450c04782e32402179c87c852707ca480c2e191950d1e4c54174804302e6021c5108057017a3f644e693e885d3042c79782d705a2465410d90f9011e0b8c293920107ca52244598023173626d44e682b10316146c8859485126d0b8e00986a70116610c6a793230d1e4c541659485146a2e5c29b409d939a02744d342d782163cbc04782488563042c797808f084a59e2157c68f13110a768f595090a9d0a562b5885d14fe218a143c21301a229c46a142858c021d6c5ab428397b23df481e829d20a90a06bdf97c280b712a402d427f8dfa1e52137cc9716ae488c641426387e60edc4d2425fa4a64a242268f6084b70c6caea420586120d1208ecd570a161f9a037cad9161a01ba060c0f904c501dea509307145e5b2c14387ed239101be5728b1b06ce2c4201ec5c30546195a01cc03920d600f4a079078807b00e4835803d26d240ba01ec0c1007a01bc83b85b7007a00e4835948905463b4c87b8839107a4b8499f807720de00b4c289070818300e4a8c906a80730a5401e803900df562c7c04039818241dc22980c120ee00e414082ae80733b4c0609077007241bc267828480733b4c0609077088a41b4102808b205e00e406984991502205a01cc48d007201ba060c6a70182096c76940c18182123420c8205117640bc2e690730546532c08e40c1a0e6110c836403d818241ac01e8283018241ac01e86a72de217bc83684472b763b4a060d369007b030401e8ed30562610a01ec03d04bd030601e906b20ee03042298ed281830b5c83684cf04de41e483b82e305ae41b483a827f1f0200f4835848b205e41bc06084b10d4a072404596f30ee25e7417642e385ae41b483a827f1f0200f4835902f0d421a9c83c907708a63b4c17180c1099e41ba171c6a70d4a12bcbe042d7807a41ac2219072823b047478b42b1b11e022a01ed40f20f240bc13f8f8120ea00f4060906f238e41b4a8c907729121134769403d807a1a9c158403da0ee522401e42b18b9e293ca7e9558855f40bc151829587ca41e2145d34d130656da142c44520d90a0e83b828188a61114769820520d909fe839943120d611442218ed30bda41b2137c0dd20ee5cd4835844f20e5097e835825b88a241ca08ed06b009a40bc2e3822105f20a8c246825b20a20ecc54d93912e1241bc20480930c42228408e933f034e19243b2831484b741ac246902f054601342e3822105f2188c048825b0c92247c49292dd114a0a2c20483ab26765c2212dc2f90eca1b5c4c69321034e0eac1f042598836105a12bd5710de109469a296b317bd08c612f8a492bde4af20eec7790f060fca00bc00d002e096c50841bf8282083c03e88f0822b08c40df8acf1796077408a8c1b0dfa182403f8795181a0b145fa825111b2305a128c4af037d08c608a8231183506fe08a8c1b03ba09440ee871717964f5c60f81bf022a306c37e872b1296226c12b8c0d159e3d941424257837e0cec56742518a3e30620dfc257180e06fc60f8251181a09640ee425783ba0dbc5e541bf84a230343f0835d022a077438b825704de052c10d8c0118de2f2c16280a50f760dec5fa8bfb078e0ba418c831b063a302c0df94590502522460c8adb208e099c785426f8506077212bc115049e094460681dd18361bf45e582c506f62fd45fd83d5078e308c60587c50e9e0ac42578c1684a309bc0ee411583ba09446068115168a488c5674251959e077412b82510505095e0ee8251168a14bc03e8257183e0a544a48821101a2f2ca5681eb28ed095e0ee8251168a14bc5e5808b0c125502128c21f04a2301c389815703ba0e44a4f825725e60b14989425183ba2b3c157827f181a2f2c162860900fe0dbc5fa8251095e09ec60b884d26325e7a13fc27f168a04540ee42af84fe2d140ee8257022a303213fc1dd04fe307c2d58ace84ff077409f83e9159e27bc107915510320b4c98c82d70f321f343e28c0d18460b145fa80a5019e0abc04d827f05020634bd08c0a85af077456792fb0c122f2a0eecc21044a2d140ee8acf00fa0b8c61184af182e03445e582d7181a1f241bf94d885af12bc60b8acf044a2d1403e820f26a2202445b82d70bfa467c60d8bcb100a4c641628bf507265e7c60342d7959e12bc60b8225168a01f41079351100a4c6406882e318460b5c60682c530722fd4603979f17950b5e1128b450f9253641ae82d685c708945a28acf00fa083c181954d095e305c9a88809103a2d141718c0d168a2b3c03e89bf125229146034303844a2d14567807d041e1f6c2b98c1d183214ac2578c1726a2202447a86a728ba1a5cbe583f3180e1c1c2ce8c1a83bb308460f81dd05a10b8e2958c1885af0da4a5f8c0683bb2f2c1128b4503ba308c1ea8c19148204d4567807b168a022c2958edc844b1f6c10e988f1796089460f82d7181a0e74bc381dd18460f5454b8a510f1e2fec09d8c19014a0084a7e917b046a16d479542d7919e08965e58acf095e305c03f82d717ea0b146068a2d100a202c46a8897044a0d9c1b98c072eb62fea112cacf042603441fd82250f32501460d42d7895e305c5e58acf05ae3034bc38c1b0302104c60388dd10da5e7a16bc665159e01fc4ec88811122))) (q (ReplayFast.packedGroup 6 0x2be405b8ad283a30a7c05b8ae8836f3714679412da55e0ac208dd023000e357201fc3ff01860fd409683d508f600fc08d901f13962f5c8118c43075a32a208dc71708f63f7417c811b204a1c7c80c411b82b6087cabe94af1f1e3e940a190110236548c7f6414395025d74ab284c90a821c6400889c5155100fe0ad80f10e86008437394af291200fa096c3ff0186056c3f183f5025a1c5c3a1910b14a20c0c4ef91bd08f600fe7ee8fa51fda172401f8389060e0bec7c7825b1f9d04b61ff80c301e211ec7ee81b701860ffc0a1847b1fba0f2c10f81d1178a318c2b3901f0f2215cc811812d0cea00142578b6e83a303c41b28bc718e61b4c08b8567204a3e3cabe901e828711ec07883ff01863f740a181b78d2a317a0a1c0c307fe3f740ed80f116ea1914811825711de4092096c1d126a6408a078cc97189603c46598643025a2f5405b81e5028632dc1ea8ca7050e159cb2692df036d050e0968bd515ca082c64b8c4b01e232cc32180b703ca15ac3e3835b23fe3204653895b078e594c34540f1992e312c0968bd5016e07941628ae518ae082ca2380cf100e209c42f88cd124e050c0ad82c1196e19142b5885d2c9e1dd40db8d13092e171418680f12a150b06625812d17aa2b941058c97016e07941628c57288e201c41383d5194e0a1c2b381b68287312c0968bd515ca082c64b80b703ca0b1462b9447100a235498c80c316ba022c8d086a1095e3b1c64f8645284a515cb7282e1196d04b664b8c4b03ca00043fd8b5d196e19140a18cb3058a2b9462b80b5019e04b465341438002022c57287fb0cf6195430c8c4b192e32dc322800116ba07940a1807d1ee50a1e34587fb17aa045c65341e5850e322c6598ca7058232dc0f2800116ba084464b83cd8c7e1594a1594148583322c1438cb30ff62f54a0b8899192e159c53f8ae4850f0a1c5ea87fb196e00045ae8c9719162b941098c4b016a507444c880d2342039a143cc4b1916325c6538567058232dc5728287095e327a143c0b114e60a1ca9d82e1995e11746408573270d0b065728c970426507444c80b10ad647fa0f2ccb717aa32cc6458ae50fe2325a0a1d4a900fa180c0a18807101a249c49981e507a60f5ca4e8c4b1e0a5994a9241e5a952180c03e81431012207410793d91f8246bc088816903ca1244625414381ce312c05a96f2827704ec5d783cd17562da432a864116ae181c0a1815d0c324a4a0a1c3cd17562d5c303813b175e2da43208ba7028604542b482e1173a237cb6a879f05810b8609d8baf174e050c08a856916d20f345d5864105c224ac493877514ca1b5c5cc83c717050b861e68bab16ae181c09d9539175d050e1e68bab16ae181c09d8baf16d22e9c0a18b9d07a62e0c36b82e1125654e2170c13b175e0f345d5892705c21d3c1e48b9882872b043ed821902762ebc5b483cd1756190432a8ba70f8e084c479882502865d944498ba50bfa1e7c32d8663124e0b043b68b7b0aae156c36484f509be037c5d489dd033624dcbe2923082771fec1e68bab16d204ec5ce81150f9e2b04142937a870f045409a838682770f541e682d116d20f5c08a813b01622b0209dc3d707960ffc3eb8b8316d22d5c1e68bab07a2030c1f494af02764d1cbc492c51f5a004415d8f97134a1cfca4b95d687d304545c18b57046a0d5c09a8f7887a30b2c1e6c7ab095e2e941e68b9d15820a144ce43cd8d4e2b045ce821316ae109c5d787c9095e1f0c5d243bfa91211b21ddd48900410e4e482812e870f0d5c01c4377aa3214421b9c3a90742087466441cb83961cf21adc63f17c10d1604784f10071006e00d963686833cf47768f44867f367ca418b8906ee2f0219ec52b29bd0836106821315950cee5a5837518290ce662f8c8306be31c2171c2ff1f3104ce009868f262a04ca081d563011d00563ed808b002a1a9c08186ed149e0e6c1714103811600541cd86a726464c54347801312fa45ecbe593e3020605e44d581ff05a20f1cba782ca8207022c00a839b22f625f4be580130d4e4c8c4f685d113a61a3cb2082d0802b1a9c00a960505a1005600986a713a64c8c045988f002a087498a868f12fa45ec3a080e92f9661cc08181ff135622ca081c6a713a6022c10e810300264c8cc47801529fa28040ea84b10116623c10e8a0100461a3c4e982f300264c8c00a917b0aae00049d2931529fa17f4256847925ee40cc8598b051aa22ff46a3868514fe24ca0bdc17502f6081a199d29f08de52247c18f9d006a40c2197c7cd0f9633a2196c455135d0cae4ef91bc86331b144244315872a022a182c6a105dd058e0348162809f013c0c380231389013e022804f030d0c0e98f94f7030d0b5e9e889728563086c0f188b313f50a7e05980b5014908a634293711ae5042e08a908f014902f6b358135007102763eb83cb0451023e0858f2f013a019c49e810b1e5e0274033891107ca023c0858f2f013a092405e82cb0566269c8ba82ab2406293c90091e121f2172401f8fd9056256dc96e8839123e439c303829e817b1a84047810b1e5e02741248067017a1a9c354920101da0b5c02089cd05620ba63048cf285af0274085940d1e5d02f687c80bd02163cbca16809c817b480c33d809d1fb20ac497c86230c4245d453191f0813b042c797808f05ae43e41f2920305c6149c04e82e923c2) (q (ReplayFast.packedGroup 6 0x457b8ce9012a342cc478181309e1f6c4b38cdd024233441cd953d12c61a345b341218aae0294105835f07ee226408d91fe812b33a405e8b7300020cbc09083e319d20cbc09080bd16e600041ef809506ba0dac0db4095817a2dcc674832f024200040528d0d2b7a224c4938af7041615a4367876f0f3a14a404a4121817a2dcc00080a5043a2bdc54b81e91a12046c2ab81912b1103261eb8d0c817b02f409687e3043220c4aa68af70962059c06480cf19821fb409080fd023e17e20b3caf700fa083c67e8cf1083614ac18180eb0bfa202440e88b708ae10a4a508cdd296627bc1ae86311a1504860968af700fa02f467888310fc633f429582190fda4b9c983842919ba61c445e882329660d8c090412d99d233f405e87fb1a1a1f2410883fd112a224c40e8943124e04b40b58d0b0fb645fc68489e90d921b5c14c8cd106ba0e3c66e8c49027e02049fb84f302cd05ae1c189f90a5a4492096c0bd0ff634342b28cf0817b02940968d0d017a33a40cd8cdd06d205ac67e419b8336342c09680bd07be620c1f1419b825a343405280bd19d25a8c67e40bd87fe066c668812d043e1f8c0ad83e103a233741b180bc83a31c4c0ab95fb085a0b848728263076a0aec5a0419b8336056c8ca419b825a3434052838b07323374685969719f904b60968cd1119e066a0dbd64319b9066e1ea8ce882e30de4624412d82b60be409a80a5021e05c46788cfd014a2bdc09680c30f1e59f41ff82990da6342a0b8c2f902b604d467e80a5021e33a41ba89eb1a1215cc096caf7014a33c4061811b1f763e32090c3d319a1046e14f80b119e1042e08581d103b5040611081e5061207c2072cddf036d035688b8d010c7e33ba053d08d043e013c8ca4025843e00948468433009e022a012c6a7004a10cc10f84af2bea022ca44800108f6006c40b95c1086e5e140a6850b07f10096aa686a7004a0f1c21982c50fc6022c3478697014e53cc1158256814f10cc25782c5262a45e4a44808b2bea00941e380e50daa25d418283490c5a113c06a402581ca10cc10f82c50fc600942b9878f0efe030c05386a703da1b542c58975291213bc1a440258d4e039406183e108660b14a44808b262a040418d81cd04ae019c01241018866022ca44821f01860b140f180231492009636a8305004903960e28432814f03e405340dd816201f43c440cb967a032a01fc3810c0a0b241fd87a32b01007600e87fb003a155c01f80dd0aca00045af8ae703360864be2808b08360cf206ec29b003a00042ab8b59190a2b7ca6d922301e100fe01f8ca90ab232c201fc5650abe328a00ec01d17ae2f342b58ca8803b03742b085671946007401f80c3095e0b141e586a10a1a548c6b4845d1886032c64d812118f900fe2ab801d01ba159c2b08ca30eae2b7c20480b3007e623c1ea808b16b2092c09a807d01863aba01fcadf096218647e0803f01162d6403e80c31d8900fe3ea803f07aa0e4463182cb0186037c33b811b0c3618b41f98a4b03de0d3c096401d8aae03742b38561003a2b7c64280e501e2488c0f48b5881cb321465287cf311e2d6403e937b188500766428ca315be02cc0f48a9716b207d40fb84af00fa501c64d845d01a200740728ca1100a235424e849b0f3210a4bbc8653020103762ab8bcd0ab22f440b8988f01ba04d459c824b179a106c04591a508123b5206ed88f16722f34375850d0a560f545e480dd12722f1c8d28a5a82e32f342ac8bd10aae05c40f48b388813548ca07850c82e32f3420d815b158e022c8d2817117a611ec06186a11d72548c286417181e21f2c4b4922302e22f241ea8bc487db624c07343e9987a0fa21a0c56306810fa67618a1b1edd0f4639080f0875b447c13b8f5a86cb005430c43518cda29a200bc01713810c0e03e82f528d6116a16bc63905ad00f6243803c844b000411241bf8a4a06fa175c7050d810b8e1598350814717cc05142e1803e0baa16bd26716810b065ed8594839b004c0e642b18fa219a2143c26b11cd096e0dd909a84af052c38842318d7e131a115cc41069e098a0f8c2ff061640b20f6c1f104ae09d40f642058416519a0f2c04d020e0bf411040c798ba2b5c0638c6d18be084c3e48bc507fa15ac7f8416387fe3eda099c3ff025b08ac10282e31f5103561ff81150266076c01f80c3043e1f8c096816300424d1c16583bb0692087c3f18279095e25d406a8443046a266c844911282c73114118412d825a045409981db007e087c3f1816312c6096c77392b704a20aec42882d721d9058e01f8133025a04543479347058a076c10f87e32a9a09e42588677188209cc876904f0f1e058c0f2427381be280212bd16b226104b608a813303b600fc3f1839d27060ddc3a2874300424c24a57812d12ea0d24c3989bd088641fc17d91b882c702c412b8b0f164e0dbc905413387aa00fc1e38025058a12c401f8397043e096c1cb8021262a55343f1821f078e0f54012867701be2d8416281150026162c2bc83bf04e60cd409981250a8a058a139d54d07aa0e5c32a821f0fc60cc4c028143149a052494080e1057e095c076827284b742340274025822a0b2c25780d501622bf45898b29004a2c7206acaef19b232ec676807f04165e7ca1480d484af02c459286411651079666c836519e5076e8488b0283a3074408540b7853e) (ReplayFast.packedGroup 6 0x41c061858b035e2ad4579864304f23e420d7c08107ea2e7c3fd83d50796162c0de820903a235cc4038827038652640d78ce0838702046b9880710be0f5432181c31a6607ec63e41c3831e0204321820907aa1fec2489467049506f65688bfd014a190c5e6807b07d906d60de988e824f19040589466820f2cbc0e18c29002a06d46a88219024e041c1ce81f7311e0bb4053958b1ae202041b080b303ca3e6a083c219002a06d46a881c3020d049e0da81ef0436376c093821883df06d46a880150432070c6148b2f012a07bc11a8ddd052a02020fbc1ef0431041e5a48135287a041a0dac219038630a459783c72a9a35fc04a8557031e02c40da41f1a7f251ac9a841ef838630a40fb81ef0101049e0e18c290102049c0f881ee824f070c6a88bb7026a2d24093421b83862f743798135169201320e1c2190386025210cc8cf1b2507de04081f18aae2cbc05985731bae06440dacb2f041606d4415880b01ce01fc00a41ef87aa354400a8b2f0002623c6148fc11bb601fc1bd8d731012213c13e81e5846a33f20e1c3d7002a0f4c6a88b2f010202d488b977b0002218c4068b2f176e01ec07340d78732035a034c069171d002643795370d5e002448a419b826a2ad401c412786fa041a040c1271b0602041ae80251b6202040938d8319de323c0cd813b287a351c1e983d5022a445c1048b1f0b16519a0cdcc8f1b62181c040835d024e360c6778001014e2c7c08a80c30b1601fc1059467222e0f546a382351f4a0d947584081824e360c1ff80810276323c58f807f024e360c0cd8db10c0e0004061858b04660d9475b419b824e00946c14081991e02040ad808b0336070c0f281271b0607b61ff802483cb049c6c18cef0ff6445c117419b82b6022c6478081024e360c061858b07fe3ada093ccef191e2c7c109819b024e04ec0f28115131e4e520f2c19b191e0fd458f807f05a21fec6da87c90ea212bc6d14127991e2c7c03f8cef03ca36cc3e6937b024d07960cd8b1f04260004c4782250b16155c8ff89b08337323c0cd837f06ce04ec0c08d6c83b707ac1d241d183a2020403f8ac283a32b7c03e8b5883730874a70407985722a9c03c4139a64e26e409c80ff00b5067e1748c3e824f000408a40dd8002262206bc01514b20092067c12718bd005606780151911033e0ed80dd16b632940cf8c7503a231a41b18ae3041e044c9d880f107ea033c1cf8bd301ae00e20cfc1db194a074463486d701ba2d6c0898ae3041e005464487c9296e0dd444a8875061e0b4c0cf80f1075259dc2168caa833f2b8c65280dd16b6076c0e88c69002a3224067819f17a5033e1ba86d7022652dc44a88750622224c4938899105a1f242b488692c961a7c0dc80ce833f1f6c06e8b5b03b607446348015191252dc4498927194a1b5ca6d917f033d00560ed801517a60f2463f874f03a231a43b280dd16b6329464a836d09fd074616883d303a1076e1688cb512fe074600a8bd281bb03740008bd281bb005416840cf8e964be200acca5002a03c40d38ae30ece025410580cf196a1f142b486cf13ea31fc1e38c69022e592464a40cf992a00740d380c3194a00540788ae30ece087c3f18a97195a064468994eb019e03444158c55193a202c3f680e70c3201d429489a130a2403200ac1a715c6025464a80c3194a007406e801516b506f6ac5801481bb044429580dc836f0f54168419b991e0e046d941718c6a0f0a0b5d3a3004100561ce8021002a05ac198816882d70e7401282cb0042553410d816904e612c20b4c0250fc6086c0c2818703c605ac25885db02d105ae01282cb030e086c011899f127a553426780a704f21f8c00088b303c602f425893150946474c5ef82c32b4e0ecc2d883c7079605ac940858b003505ae0d4836d051e162c36a416985964c545cb8cc2802b00543a1416780020aba0a0c25729e502160218085037a26a2096c0431239046e04182a31979032606494fd25364a5c22497eb24c503269239297017a113c94d40bd8d4e0d92003c007204502561688cf1019233f42b380bd16e6044404a8d030a4208240a0811b078e338c9e08829103a1ef40b4411b819202f45b98cfd022202546818521034e04d457b80c302363e2a083c3ff00710326052810719d20324052810719d20f4c66880bd16e605c405e8b73014a041c67483d319a233f467880951a06050440d820f15ed041e05e8b09025a041c686412d8ff60292083c7c9017a2dcc10883fb112a207404a8d0312c22bda05ec0bd0002029205ecaf719e2069c7dd80bd020e030c08d8cfd012a340c20d851d1fd20ffc1df41079a1a33a47f895bc817b02540d38af70236030c3ea80bd19fa340c68484b5043a14740cc900c817b069c0618af7023633c467e857308123faa04ac0bd27a2025205ec095017a2dcc0a6821d2912060a04accfd017a2dcc04a9787020d048650c8b66820f02f45b98001014a04846688117012a030c10e8af71a161b4c0838391189204b402693251d7a0ca408d8bc2825b025405e8b7302423344685810718922bdc0be8619031614a4c1f41078da6553400080a7261a2a049b6984304aa010c083844102720bec07f84bc824302f45b980952a9a155c3f18af700020294105821d07aa0e5c1e38d0d1502338c4c5810d0e9e4f04685882f1519025605e8b73043a))))) (q (q (q (ReplayFast.packedGroup 6 0x15e40628554820b47340828fcb067204be1a4826704ea455c2218974820b1a847cf82251f42041422782fb13b504663508119025e3e7c11282ef07a1046617c81052e4e31bc1908a6a820b3f2c00d80370d4219ec7cf822505de113c3908105013101ce08c921922a248bc8c09087081601ca0a9c6a10cf6113c221925f230a1234aee40799f720b346654069824e52244b54017a29a610c445808b229a01a4000821d262a52240128079024e41fc00d801704da3014058806e802f004c3508a6b0086073400b806702a6402c18f85de824f022c10e84af30fa205c2fb81d880f312bca4485a12b8241fc257808b043a033c2cc87df0d420094163888b229a01a40ca807904921684ae0866700021a3c98a94891f96006c23d8275044a5c9ca508a6b15b607340408067044234144ba40798b423bc403c812680d30094a4493470d4212bcc2185df00d20b1c0458001262a071c23a850d07c5071e2d485a10d420f643af829117e501a634b93470d421f7c01294890bbe022c000801307b20f8c3a3875919b6402c03482d8836b2bbc03f8c3e82bf02cca38414f8e9e2a3208cc60b020b17942f3914a81eb02cc05f40dbae4e031e60280b3003502662de927680e703d411340538b8e0c62028c0730736014c028809903f2046204cc0730736014ca8c83950026087408289fb0b52166c7bf4053a7a201cc04c80130736053ca8c94892616014c87689530a69014e039809900260e6c0a780db2a32522402984af2395014e4b380730736026406d95192bee014c3fd8a870e0631ac10e871930a2042c1f740538132546403980130736053c06d87d9018e4f4402940c7a5b200340e54053802601cc1cd8099029e036ca8c930b27ce5fbca4487d9073a4b64c28800d00222ae456d95c9018e014c0af915f04d2448a0afc277140d053e39887370bb207744ef94e3076216ca08cc1ff18d6011c4e240db8c2601ca04cd5192a46287a039c0730e864f3c2ec8425030d01ce2e78423030e53f40e3406b89b61364026401983ae097c0af904303e609dc135807300d64b8cbd682bb003202643999842813317c412680db04e611ac9cc406b813217c40358071069652841c785ad048a61142c181d48133093403881b501320d2ca50827305761edc0a78541143a1014a7d4099836a093497197ad057600641398adb0e66617c04c811880e7057c0f9827704d61a9c2fd95e5256e55fc0af81f304ee09ac126807100d601cc39d98450b0a081c2a083f0836b1cec203837280e709840398993256e4c6c0af81f304ee09ac126807107e6289429f8a0f0022007c10481b90369082687a8618836b06d414041f384123d1476a84f31e79075e12f80bd04d6410c0eb85fb26364adc0f981b5062a182434541d784be075c8214273849a01c44f183f30a7e1d72135d23710ca61520ebc06713260934038894f03ae53cc9cf82b90b461d742a08bbf0115075e03894a10b5a075a12fc24f02be09a412f827304d602f48c7426b849e09a4139826b04fa02f4843427d89e602f491b42739e7a3db4767425f82be09ac1348865246e1a9c1b2820990ca28320afc20902be441a12bc0fd02550956040813b02220452125c71d01e108d617c8f311ee63b147ab83230ffe3bea119c6030c0e03c2117d4bf0e120354a6e422ba2c60896002961a825304a4095841f30a24b642cc83c504be003c23b8343000904a64ea823b28ba151c094857884434a2c2a482a31e55086ea91812a81ef03dc1724219864a4b5a028c05100024b0a104c865206213cc88641fba0fe0d9454741f78d26128c25841ef83de3f4c75b8451011d07be0f281ef0f7207920f7d1f501fa2a3a0f2c3e50db905e60bc93b683a3257487e41c3860e0bec83341b7a92250f45ac8375190905e60bc804302fa004c5dc84a512f5059e0db8166837b1a3c4e293150349046608c83a1020506d689e8865156506be126804a824f18dc33840bf954a02fc1be833a821f22fc69781651f6d035611e80bd0041033e3ef9420815b29fc4d8407b802621ac4bc405f843a19e2025c3f5036a2e7c08381af00be0f4c0258d55166234046548235287a01ec303827d109e24b406a97028097043c083805f035e06d4040865501aa012c1fa8b9f00fa02b40458f68809702041fa8b9f041e0f4c05a808b03a23b1c0738807101a215c02589271266519c7718efd019e0c34a92410f80be2bcc1e98b05035e06d408386550c822b7ca1e81d1011608ba02fc1af07ea06d45cf8107021e0f1c093820900be2cc40de8b1480bf041c1fa81b5173e049c104810f078e06bc02f8d01016232a45f1946680bf01f4104805f19c206f6040858b06b5017e058864128ce039c403882718fa017c0404127835e0fd40da8b9f020e2b440938c2c821f0fd40da8b9f037a2ad40878107035e070c093c20f179a020431f829f28cd043e08383f5036a2e7c0d781bd03862ad4107810f199a049c63141c3985a043c6aa41bd836a04d40d783ff007206f46aa943d195106f61ff81b5026a00e40de8bfd287a2f320dec1b5026a06bc0de8ccd020e19040e141bd87ea06d45cf83ff026a00e40d7943d06c606f20e1c6550186162c7c841bd87ea06d45cf82090fba041c56f8c730e12310c1f082cb150602c465188c30fce19dc64d41af81021fec0da83d5026a) (ReplayFast.packedGroup 6 0xdbc04783231522182403984af1b024d4440488b712861164393872908523634364949f19a62a5c877801880e7320c304808f064630ecbc7922119c901c603f8b168063362458b82710f9604a46c54007800e00c4580800117f2082c0948d4500e2350469b863f01660652018c0711a8200c43038c5c80632e04580807d00e204a469b803100e2350458081291a8a18fc3ed822922fe2fe2003c073000e2d520eed5e308b1001e34580711a82180c0ee8933000e1a120eecb0100022fe44688d37000e02cc0ee40738d1601c46a08b0104422e04000807304162fe2110c6030f9614bc0af893512961be20afc80f10460bd40f594ac80e734dc0008bf90d1601c46a08b0101660654003c00117f201c46a086030c76001a038cb0100e22e0410787df00fa12bc34b86a71a7234dc0df93511a7a201440388fd104e057c09489dd00e61c1c6a289df14a608845fc80b305ee15ac9fd87611a6108863ef917f2eea1bda0afcb0100e22e0403e820f095e34e49a88807124e201447e880911da20740df8d3d1a6e1a5c3ef868b0a5e27bc695871307e6057c3fd8d451a761bcc20d96550aca13f4c28923a82bf1d245fc815f1a7e1d5c6a28a8d1a75057e2b0942280e301c42578d3880e32c040008bf900e2351469b80b302be201c4668d3b2c9e1914663407181721a8458080011a6e2fe469d80b300e2106c34584af0a5234e412c80d12a46124c2868d3e800f34dc58080b31a7614a4bf082592a32001a0eed6391a7500c669b8d411a7e35142af863f0f8e2c04a53935b12b6256432e8663101a2344430892f0d0a331c1ed80b5092a0aa415383ab01ce11840188277047e4ce41464195a8ce3172094c07b0ff604a4038819523561d0caa48c3b0736337c9d4958b13420a7c09d4195a35601c409487fb00f61f443a1839b19be04ec09792d9053e00340e5825a80e31fec0ca843d01d204a43fd807b026a01c49b494892a324b6409d812f2a9200340088a6f068e096c943901c80e31fec09a8c3b00f614341ae87d103ba01c4126877f025e160c0cc813b13ba1c1c353808b1322134c25884a702a107763fd8b47173e077409d419581d230ec1ae87fb00f61f4410e988f0a1a155c3bf8051040606640ca821307ee226440681fd049a02040568bcd00fe162c07341fd80f6623c3bf80510ff61f4411086a71322602433b84b0832b066409781fd049209342a48971016606541a04249841636446429401010108864b89327039604aa101c9dd143226420fec115181e106c6098c110332147455141dd815a159c2b08bb481d307740fe807b0fa21d0438187090e860f944be879322f603a43fd8135087a155c094813b2a3206745a38b9f00d202b20cec07b0fa20934a0495550b6a06742a941fd80ea01ec3e887410e861a9c1f2917b0ff6061c9da932714de12c4256850d043a26e4007932308f1077603d83e50fa225f43c981dd00a21d0438187090e861a9c07487fb06ca061c993939b14de0d043bb822083bb01ec3e887410e121d0c35381290ff604d409d83652a3207cc5a38b9f00d233ac083412985a201f40ad807b0d4e1d0c04586a12a924ea450f90cb01721fec3e8850d095e160c8e58a330b6a04ac12d812930a2162c08a81111db5038e0ee8fb880f7038c01083ff00f502861ab811480f70b4437286e9014201ec071945f14a60082071c0e3011507d60fa81fd03fe06145009372809707b4025415f8416057a02dc20300b5074e31d85b880bf000402f404983a60122064c0c91eed091618e8ecc844f186414b4221853a04aa104c26f15b903be1a680ee80db011c1a1405b80da016a0fcc8eb162d077614184fb0105076e06f82ce83b30cb4623419b958a066a0ebc529223107463ea81d10f22161a0e8cc3b043a46520e7c1e5062e02020e6cfe1175a44420b3c1670115071e05b811519e602c459341c3839e4e3a0e0c365030d06ae3658038832b01fc6414005800a236a0a9d0d105423e620a1c279014e57d401083652c0d04beafb8a78825b00147b9925f0896049e00292928027004ca4941258026049208dc01307d5046600982da820b004c54540ff802606aa014c0130051014e186805281db190c040407380e60a62027d00103860742022c08b008a4624096804f0802005c16840dd950210ea06dc0ff00860374a8340838106046c2cf40c583b605ba039c0d50c6101a65c28b9f1aca0d8c69d402baa06183200bd489002d00966658d2f08922aba00bc08b043a005c096804e802f022c10e81270d1e4c5444586a700d2005c0628025029631bc600870d030a010c3258946804b01a435384af1116049c00b80c50116033c000821d0d2e00943ef80130d42036c3a1938305d600ac0ff8ef100460b0c0e0804316c900ae03486a71116049c0458017018a087434793150d2e004c4e289ab005622cc16180cf043a009400080db0e86050c350807915021c5c7e58073025e12bc6488c510a3a0202039cfcb00361a842dd867b05de4a9c41c883b0fd601cc24681530dc6182c94940db81b601ba062c08b043a00943ef86a100ce021c0768043004622cc77a8aa704d9005e045821d095e005c03382bd0566021c12e8aa70086008a00bc08b019e12bc9788001043a049c347888b0d2e1a9c03480250fbe005c08c94bf2a8a4e0c08286eb15b6)) (q (ReplayFast.packedGroup 6 0x24c7e980af22e6025c073803b01bd025e1dd8fd31072025c06140e784860c0406fc89d0071025e1dd91e5004203e41f291e701f6005c04a867d0cfe3f4c02081190c421034879982b0446398c96e891526ee24fc35986b105ba0aac04b82cf100a0f4c0738ae8815f466407d90f330564eb497a8039034e03cc180812302b604f2049c3bb004203e41f291e723ba1884206919901f643ccc1591e50446398c01b91f5012604848b981251072210441e92e110024cfc06980df017602bc969864901a21d3410580eb0cfe19f41568805012e17943588914824b43cca5c8201069104861dd80f921e6466401083e523ce03ecc1591e5024252e4982834905f20c040338039276e010c06d81410232477c15586b52469048641c883d25ba4cfc145411ba3be478c267853d23b6102c2f287f5122a0184357914123d253cc9f7975c82331794ba691da821350341a440fb87ca47bc116897681f301140104035891e00d206fc48708d100d60d680351ee1036606381e32329033e0009194819b00840b4808a818f00c48ca40a38f8a181405187a30f3e5ea439240a38f8a1a24496892b1286249c0e1409f93764932024cf551d82121c7b44031806200cc037809f00924f4461d807102a225944eb80c71432028a063c58102ea2d9c06397d33085031e2f7845f087d01263d98048813f00cc0ba8001145201bc01893d1018e30ec10e80cd013e064c8c983e9094211442259257242e123c7f140cdb11e095c0fb8990813f095cbdc809e818f08743d686332842027eaa58a3b3032081a037c033064a027c063965f018e027c037803127a21bcc30c8866818f027c0378001022a00cc0ba8031021a08740f484b1152e4f442ab809b095204e44aa817b001e06340d2835d0796006446f979a813f01bc0198175043a0e74258809f031a076c103409f80020454019839d11be0064c478557073601bc1ae810d03fa09c4a9783fa80df00cc0ba87df019e027c1cd806f2ef20484be9406f8066033c9e88557000204541ff88df00320874257835d006204341fb8899105a06cc0c6823b00dd027e01983250066033c9e884af0fbe05d4018809b013e28645b3845f07f1027e01893d1013612bc22f843a8137610c095407780f61d0a038c1d9044901be353812a80670874018809f031100c610e8043138a05f400b81730086087400080fb00625084258806f02ce021c03393152e9a07fc019406f82fa005c01884b12842010ca0680172e9a07d41e38130806715e40d18545032e046c781403183fe05f400b83650c1e00043d787b10fc61f6c01885812f0612b40bc806718024f44019839303f500ce0f280c700dd00c600b84b080332c5c00c8d85190601dc09d8001043a045446f807f019a35dc1f3803100e21f6c09481811b1a358c3a781450e02026c040825311e236042578d8904e2181cbbb80331332346432d800701be24dc06c842903ba142206cc39b01be014497380d91542150c51d83f305d605243818119024a075204dc077027601c40c08b1702521f6c0188557019a000408a88df043a320c00c8d8716a6026c6c084af1b1209c4bbb8d1925ce047c9c480f901824d9452a4071803236146c585231906182403b813b043a04243ea8a970102361c0cc84b5027d00c600c8d8500ee04ecc478d8b0a46320c3048b1700fe000408a88df00e200c425781f11b0101c603b813b311e362c04080711292320c3048001022a03346bb818f162e01fc46f80191b0a539467280b1092213e49ee40718032361429186fd019a2c5c641807f00ee04ec000811511be20b447b888f101a594407581eb0a0e137427280708213020400c8d851b16148c37e8c830c1203346bb80770276000408a8d8d23221f144a0814e819b01dc09d8001022a320c00c8d850212361c0668d8d029a623c6c586090dfa148c3e28081232215744808722829b04240668077027600042bc40cd879e033209fd84324fd042616881a30ec2033458b8c8300fe01dc09d8001022a237c10e80191b0a1f7c5498253095e360421588f11e96051400b8cd71ac5033600386611b122c5c641807f00ee04ec000811511be087400c8d85019e12bc2ab8d8101a210ac9a88805100e2354493849f0f321e7c04d8d87152e020434f8d8c813700646c2842b162e0344641807f00ee04ec000811511be4d4440288d5093e1ea440488b703220a4c04d81450a0a358c9fc81810c12362a03bc2d1162e00646c281bf04290066168807702762c5c00c87130fbe0334a508429095e36041ac97c1239203441c7810905ea201446a943904c5033603b8b17190600640ab87131b160854304813b21aa01fc06882f51012213c5c940778032087416887df00ee033a038c11511be4f046bb4019962e0334000821d00321f6cc478967309e28bc0384019810200642948d8a819b0064039c0810a5604ea00ccc831ac6140458b8019027607e4210820f027e05bc40f880b117224bc03982f9011e30ec04583a706463da477b814d162e36249a8812904e23684303868901d6116422d8f850cbe0334152414d98763da467282a32bee3b02039c01908420e7c04740199906358c58b80010032001c1b0808f0742623c0d08071825215e200cc21d0032362c383839b2f09006664180710002045446f805f029a08740408b170dfe) (q (ReplayFast.packedGroup 6 0x5c02386a700360024afc86a1135e049c00f930b00b209dc017801d007900be0048047002e007c35386a1024e006cafc89af2616016413b8049095e1f6438b867b0b0605549e8952300ae00bca5894a30e7a472c80282f90e061c1404c80530bca1b8c92790e30e310166afc86a100b10126afc86a1311e01444d740478d4e016c02384af311e005c0288048808f12bc00d805b07fe000408a88df002e011c086801906ba06e4040811700c60fec44a894300ce2b745938b210c1242e2033c01b00b60ffc00c8001022a237c1ae8047021a005c03183fb113220340dc808700ce323413f8da480cf006c02d83ff0032000408a88df06ba0fec44c880d145a1d4403381b4810f03c45168da880c706e43cc87cd164e36a46dd868b286a212c6b740478036016c1ff8019008e1f340788b27095e00c46d480170372018c03f8dbb0a76268a031c0170d4e12bc024c0350255011e031801b00b60ffc00c835d095e00040188017022a06e446f804700ce01fc0248b2717422c82033cc8d14fa2b72024c07f0091011e00b86a72bf23b840238eae80c7016c3538031002e06d40cf8ee080b707b4043806700c6045414287fb0276006c1ae808b00320ea4108805b305e0fec44a881d0189021e0318115050a1fec09d801b06ba02040438b2903da006410887c907f6521c44a8113103a2c0c494838f161d021e00d808707fe0062043c13b041e018c08a8017050a1fec35384af00360d740af88dd010e36ac3e4841507f607ac7df408781a21d440df84150f3236f424f89dd0852086a033c063022a0a143fd84af00360d7433d8c8d15ba3264068806701ae105400c406780360ffc104406382765eac0f682850032006c1ae808102224fc40b6405b8d4e006c1ae80092bf21a8456e823500931824593404788f618240e3403da4da405c243928e803f57e43508048801312bc01e801700364bc4336801f08ee16842cc86330011007e336801725e2003c00f8a690d4e5f0496c812a801300240d8841f0255006e01080178036005a001c3450005006e04583ff038a4c543ef84af2842006c97884750ae648fa00dc6a7010e071403180470d4257e44d782250892021c25787df038a018c023800d2bf21a8400d8a5d01123fcc04f8ffc8037022c35381c500c6006c5df8087008e57e43508225135e022c3ef9421095e05fc22780892b82019c02d401babf2021c0e28063008e1a843538225135e006c25787df001a07fc224844f01125f0452e81710d59006e043808b0d4e071403180470fbe508425796b5177e3bc400d4089abf21a84864401babf21a8411289af001a112422783bd14ba1df400d408794be07141ff8019095e0d7403a8087011233b457780d1148e10540e3812919e902260e286a701160ffc0bf8063008e011498a868f01120ad45df83b907be2a5c0d24089abf21a8403c4087838a022c3ef94210d4e12bc0bb817f00c6011c00695f90036205cae08a5d07f2019e2d1853f0995018e00b8a5f0116021c0318017177e019c34783510fbe508410e81ed011215ccb3f4089810e018c045823703790186097802080af3e2c1a990ac80833724697403b9df60a8c76240378a56020201ac031043a06e4ba9402981ea2b12004d7c12d620b0a001c021017a0eec07c802100063f4c02080fb21e6479444e974d0072476c01d942d2282018414382ab00ad000e00480030776008407c83e523ce03ec879982b006e47d401a820122e60214155802912890216165803d83da0b1a01ac00900420eec07c83e523ea479c8ee862101f643ccc159141069245f401e8ad525f220e4105867b257e4b8416580d3055617fc156400980060eec01080f9001245cc01a8057802e0b2a01ac3e523ce188c41a8fd3012243cc01b80fb3056479411182ab128a0a2417c92dd10b620e4a5c8349057200a426791db0816179441b86ab006a029400b82d10792085c5664035906a07942678fd30166476c047823915ea140c9ba91de8053188c04882ab05124b7448f885910020be405d92cf269a069c3b2867b05a20f842018401076e0ed40778250801310bc001c3bb004203e41f291e701f643ccc1591e52332024c41a8fd3006e0024021803906024c1441c8841257e2004014917314c629dc8a083490556179cabc85ff0006476c07e91e303ca4c5a014d0f3106a3f4c1f291e723320024021803906024c14420880110724b7407980373056479411180910c4656dc15580292282179c057803480530aac0a0808a801320d47e9919907ca479c07d90f33056479404b8839108220f496e933f010a00241a48a63011245ccc248140801304640578801257e4b7441a8fd3006e088c004803901e600a48b980910c4656dc1558035806a046a014c8351fa600dc5318a770152450415595790bfe015c8ed8029094203749d040af90de103c35a80f7241e0eac9c89172801321bc96e88351fa600dc11180af055629dc8b980910c464e34004840f29fd00268ef80db23d235ac00482df0235036e19880da815f00dc4a2917314c64e440549141075655e407b805701fe477a042c8351fa6025c41c91e5023246641f291e721e660ac11182f9060200e406d91df081e1ad448a920f0c3a45cc9e591a91366021204bc3e523ce43cc08494b881270eec8cc802101f203ec879982b23ba) (ReplayFast.packedGroup 6 0x121c852402d8e5a015cc28802d213d004e023803707ca00a409785730b061f5403d89dd03320134009872d30a2427a026d0a3197261448434013806e160c3ea857300f627740cc8a230032004c01d8455009a067403594891db501360258129165a14945614047806e00642b985830faa0204023807b002627745118199033a5224c288edb2146115484f40478076057402390aa8053013401d805f007200dc03b85570ff601943458095033602fc03780290f9e3fc4b714095807200dc3fd80a72b16071c3c781371ef100a601d87fb0fde02fc0148ba32d1614aca188f8a80cb00ec02f80370f1e02a202fc03700ee1fec0508ab500b2562c14f878f0399013601b878f00ee00ec2b987fb0142045404083872f5602a4026888d0d160f2c058403b806e02d405e8045291248743c7877f0ae6160c3ea801900ca2a04101805f17d6280c01d808109960932032c037003202d405e804529124874543878f0ae6160c3ea87fb0b6a09340408095030a01dc0a585db22720194080868b17fa2c1405981cc812b00dc3c780b5291215cc3ea921d0b6a09342c1809502ee04bc0408019017a0114a448a870f1e00ec51d85a10b521c540f18016816b00dc2b9921d150e160c0c180190bb6047c3bf87d5030e31ac1ff81df2acd00ee1f28f87135e16bc7d0943b044900de0e8802f03d202ec01b9519007602bc5aa80d902b100ee03d82b0806f00dc05d87d5015e00ec03d8299016a012c0db403b815e02ecaa68b54806f02ec01d87fb026a0f54198831b27520d544b6803681771f543fd80bb01860eec0f240bb81020e1c12a803906621a049e88316806f030c4658371006e2aaca898a090ace3d0a02ccc2b0d1500ee05d805900f61dec01d87d514aa00349649309256e04aa02cc0bb0faa1fec3c9850d0eaa1d643a98017043e0f541718c4501820bc47cb80190186330c2cb91010fda11e420f82e7039e01645ba40bb81b2005a00ac609002902d63c98f1509c102c636982ff1b8221146be40998ff60262057c3d5002d02ae81d830b2261007e3028abc8037006c058801e815300e402681ab0e3e42aa04fcfb7060e0a0a04cc9e5070d025e0768088812b0e7400b40938a5e2ec200ac233002900260048142812300240e0408f801206ba044c009020d00560048014810f0024072407380120252037c009067d019e0048b4880c700246e2405d801206a202dc00907810166004822680ab0024859405380120db2028c0091f810126004818a808f0024b79403d8012527201dc00904c900de00481e0806b002451c402f801229e2012c009160d007e0048b34803b00246af401b801230c200cc0090961005e00482d08017343c6198b36801357e4350801b0d4e00740178323006e0e6c1c6803d002e0c949bc86a9001212bca1081b9043a00d43bf8d0517be20cc12395468013006c017832706461a9c00b86a1007a0064aa381d32bf220cc01b800b064a4a7c17c801d001219ec2578035118e3d4415182430db620fc41e85930c42246c99f89e722a618f401d4019803600dc1ff800b0032000408a88df06ba00bc1cd982f07f62254427801d002e0c949bc8c6b007a0e3419186a7001257e4350824f03925f0410080ab0fbe50840dc821d020a0b5c0088055075e009403681b504f5002e00587df008d002e00d802f064a0c4c1938017007a00dc0ad8323003a1a9c00495f90d4220ccaa3848700163bcc4f3801f01e60172023d5f9002e0024350803d0d4e006c0178323045600dc00e832526f231ac000838d07fe0724be0934b040202ac0dc821d247e04144f9806d002e002435086a7003600bc01b838d03925f04096403d803600bc01b839b01e2007400b8523007a324401881b8807b12bc01b802f2bf21a9c350801d002e002403893d100360e6c0788523000200d40dc81bb10fe2b8201bc047005e006c01e86a119be00dc00e86a7001257e40248ab700e2548c29297ef15c1012635086a7005e006c01e84af19be00dc00e80092bf201c4a9197ef239606ec05a8cf8808f00f435387d9005e006c35095f9006e002466f83230456548c39e87032fde4b64006801113264e64792403d811600f400d801d176652844e7403d8d4e12bc01b80092bf21a8429d8070806f04ec01b801c805f006c1ff801b005e0e7c1d487d90d4e528c03d8047007a19b41954047805e1a9c00e808b001257e4350807100e500f601e801b005e0ea43ec839f0012011ca5093c90d2e0472023c01b005e0ea43ec86a7073e528c03d83b1008e022c25784390255011e00d802f073e0ea43ec86a7255100f600d802f07521f64353839f294601ec1ee917f05a900ee35380092bf21a8433d8f731eae00ec969402f805e005c00d83ff0d4e0024afc86a10fbe5084018837300a201c2017c01700360ffc35387df095e01bca10803506e60144095401f875a49ea00ec0090d4257e400e89af008d0076017801b2616011c35380092bf21a840938059044616f400b801f04ee007417c838d064e0c4c97e844d200a000441c847b2bf21a8480d90031f9a3fdc20686210d5e4adc48a85e71f5d007600d801707fe00741b98031005f006c1ff930b003a011c35380092bf21a841d483a701160864a2882f906260cdc0938059003e015c80292fd107221bc5218fcd0016473a00ec01b07fe)))) (q (q (ReplayFast.packedGroup 5 0x1a2c004822100fa0e1400e8011000e000c00686f318121044064402780020074008800700061a2c0048b632176088200ec00d003a0096008800700061a2cc21803d03ad008e008800700061a2c004808904420e146314019801a31b2008c3f5002d0026008815b232a0d740068b0b0012000c00380110422009456b86071a6a18fc58140118012000c0038025001a2c2c0088b05079a2c0a004c01907fe1a2c0128ad70c0a006457480231576009c0044023801a2c2c0128ae90c82000456586032a7224ac4938a8516090066003868b001a2c2c00c820d160a59540038025001a2c2c3e3803f15ad00660008ac51576001c345802501261692009c6ff06de18143954011841a084c0008aba80070ffc05380030095003eafa80cc80070ffc0078011232a0ffc10f87e32bea0ccc11782790e2e0fd40ad8185030e22cc0488023028e01d43a293830e8616ec5ef823100061adc07082bf07120be4179828e80230ffc01987aa801f0ffc1bb400d806e0034007969d00620032007c00d006200343fd816a801b02bc01b878f0026003c0178039002200dc00680bd2a3200ec1f285730faa1fec12681f30e825b2c26980b91f0e04ec446905902ca029c559810a802700bc008800f006e0034a8c803b07ca15cc2c187d50ff61ed43dd808d049a16d454e8a0f0532611cab78f870131004600883ff0022003401d803707ca003c04083a92a321ccc0978a872d563e1a008c00f007600e400887ef00d201ec4084011806e003405e803b0ff6079cac5858b20b1003e3fd803b00ce00342fe80370ae6160c3ea8019001e1fb4065866300220d741ff843d13a25642008c7fb0076019c01b80190b0615cc3ea800f0fda032c33196cb0332003405e95190bfa0f942168011014e0274ac5966b0f1e0f2c08080e3021e016c5c34011956a019c21e959101d24acc4e8400f8ff6030c01d87fb006e028400680bd2a320f9400781ef00221dcc4d780130f1e465a009cab501d2016429487ee8023003401b9519017a1fec01d83e50f1e03f41269611012e59aa007c03b0ff62ad401b80a1001a02f4a8c83e50aae0d7411e824d001e1dcc07e8011011e610a008cab50252026a007d197173e2d1c21e80ac801b00ec01b83e50ae61f543fd8029025e004c050802d2912107cc2892d92a4616642cd800d001e004423c84d1008e04b403683c4808f019c1f28429039601643018161251100b601d87fb00260284014812f005a0f940458070805b00dc0458256802700ec01b83e5005204bc0238013005a2ecc0268f8701fa52841d1404d806e15cc20f985125b216642cd800f002211e426890951f12) (q (ReplayFast.packedGroup 4 0x2c031801c801703c4c2183e50032011498a82c10fe61b5400d8641001500761f280191e1e1f9200cc00d308208040168025003a00ac00c8029002e000cc21802680570064364802d004a005c10080030bea503405e80431996038c0284019804a00b40148019006a0f9404180d5005617d4020402b804a00b40148019006a0f9404180d508ce5034045802b00862a043b84035805a003401282b3006a0b1c00193ab000e1bcc0994029805a00941ae8c3b010a0acc00e4019805a009401483e50402020c00b8331001a0062014c0372a4603540148035005a00941228078806f00a4016800d004a00da01ac00d006900dec208083006b4eac1d982e31dd500a60168023001a00d417c8625006a00b4012820100520a0c17e801c806b00b40118007002e0f4c00193ab01aa00b401283e508f6071c3048cca805b00bc07c4029813e054c0274027a43e092c6654025a85a0182011c3350202001a00ec163002d006600186f280230f2406140098da2028a003c0190112004400380030d1600643018009001a318c03f801d00022ff404080550451007600c801100462e7a00cc025004e0074004800d1806082c00c810b00ba519a013c00d3082009c000801d0022001c00186f30d16180c0148b8d006a5964c21929a8053007400880070006) (ReplayFast.packedGroup 3 0x2a00cc011002a0004006984300a6030c23d984120450046008808b3086001400b8019005e3cc406c8986803300140244011800a469a005c6f3003d0016042801707fe031c006800b0e2e001437980a70802100c1e3801b00410016053800b002a1c5cc2180050032004200dc00b002a1c5cc2183e501164c544458a81199629ac1204019826e02aa008c0a70046001c1e383d30186029c20084030016005438b984307ca332c15a82b701b22d82002c0a70016005438b984307ca0064b0389fd241643ec01c920d11160044a18939114160c34081800523c9005638b80148017005c001801707fe033c0789843001a))) (q (ReplayFast.packedGroup 2 0x1c1bd8009002a0ffc0094009800e0dec3f180090aae508200ac00d1a0e130c4a4880d1ae633d2007c011002e0e5c018800e802700cc540400b80321f2c00b801500220034c21800515f6002c1e3839715da2bcc29486cf029e255c4a8894300262214a728aeb29ae31dc57a400b801a2bec003837b07fe) (q (ReplayFast.packedGroup 1 0x1c0088001016e001c078801100020034002800915f202940438204801300140394007800a01cc0088001000a0294005801900fe005c0088005001e) (ReplayFast.packedGroup 0 0x2e000c003800519e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35015 : (runProg 6 (evenMask 217) (s35015,get4 s35015 0) p35015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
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
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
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
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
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
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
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
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h72 h84 h86 h88 h94 h100 h102 h104 h106 h108 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s35015 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3378,Z7010,(R u1 Z5 1)⟩,⟨(R u79 Z749 79),(R (R Z4286 u86 86) u106 106),(R Z7679 u108 108),(R u79 Z749 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5113,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2656,Z6031,Z2656,Z2656⟩⟩,⟨⟨(R u36 Z161 36),Z3582,Z7131,(R u36 Z161 36)⟩,⟨Z1025,(R Z4610 u102 102),(R Z7835 u108 108),Z1025⟩,⟨Z1931,(R Z5256 u84 84),Z1931,Z1931⟩,⟨(R Z2880 u40 40),(R Z6583 u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z446 65),Z3737,Z7248,(R u65 Z446 65)⟩,⟨Z1296,(R Z4815 u72 72),Z1296,Z1296⟩,⟨Z2189,(R (R Z5402 u86 86) u106 106),Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z6764,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z612,(R (R Z4016 u72 72) u102 102),Z7450,Z612⟩,⟨Z1412,Z4968,Z1412,Z1412⟩,⟨(R u112 (R u104 Z2494 104) 112),(R Z5717 u102 102),(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨Z3214,Z6889,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3437,Z7032,(R u65 Z29 65)⟩,⟨Z811,(R Z4334 u102 102),(R Z7743 u108 108),Z811⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5163 u102 102),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u49 Z2706 49),Z6111,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3635,Z7159,(R u65 Z232 65)⟩,⟨Z1086,(R Z4672 u106 106),Z1086,Z1086⟩,⟨(R u104 Z2004 104),(R (R Z5292 u84 84) u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6683 u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z485,Z3813,(R Z7278 u108 108),Z485⟩,⟨Z1324,(R (R Z4870 u72 72) u102 102),Z1324,Z1324⟩,⟨Z2246,(R Z5488 u106 106),Z2246,Z2246⟩,⟨Z3091,Z6812,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z659 79),(R Z4096 u106 106),Z7576,(R u79 Z659 79)⟩,⟨(R Z1442 u84 84),Z5009,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2530 113),Z5751,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3239 63),Z6909,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,Z7056,(R u65 Z62 65)⟩,⟨Z888,Z4404,Z7765,Z888⟩,⟨Z1817,(R (R Z5200 u84 84) u86 86),Z1817,Z1817⟩,⟨Z2768,(R Z6215 u108 108),Z2768,Z2768⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3663,Z7179,(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1174,(R (R Z4742 u72 72) u102 102),Z1174,Z1174⟩,⟨Z2109,(R Z5324 u86 86),Z2109,Z2109⟩,⟨(R u113 Z2953 113),(R Z6726 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3859,Z7333,(R u15 Z519 15)⟩,⟨Z1366,Z4908,Z1366,Z1366⟩,⟨Z2328,Z5539,Z2328,Z2328⟩,⟨(R Z3120 u108 108),Z6845,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4156 u102 102),Z7609,(R u94 Z705 94)⟩,⟨Z1492,Z5054,Z1492,Z1492⟩,⟨(R u49 Z2547 49),(R Z5809 u102 102),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6943,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3531,Z7101,(R u1 Z104 1)⟩,⟨(R Z966 u84 84),Z4512,Z7795,(R Z966 u84 84)⟩,⟨Z1880,(R Z5227 u84 84),Z1880,Z1880⟩,⟨(R u63 Z2814 63),Z6446,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z349 u72 72),Z3699,Z7215,(R Z349 u72 72)⟩,⟨Z1248,(R (R Z4778 u72 72) u84 84),Z1248,Z1248⟩,⟨Z2143,(R (R Z5356 u86 86) u106 106),Z2143,Z2143⟩,⟨Z2990,Z6745,Z2990,Z2990⟩⟩,⟨⟨Z580,Z3881,Z7387,Z580⟩,⟨Z1396,(R Z4937 u86 86),Z1396,Z1396⟩,⟨Z2357,Z5586,Z2357,Z2357⟩,⟨(R u127 Z3166 127),Z6872,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4222 u84 84),(R Z7647 u108 108),(R u15 Z728 15)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5077 u86 86),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2594,Z5955,Z2594,Z2594⟩,⟨(R u127 Z3299 127),Z6981,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3394,Z7014,(R u1 Z16 1)⟩,⟨(R u15 Z759 15),(R Z4294 u86 86),Z7684,(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5125,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2667 36),Z6063,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3593,Z7135,(R (R Z191 u84 84) u100 100)⟩,⟨Z1046,(R Z4624 u106 106),Z7840,Z1046⟩,⟨Z1941,(R Z5265 u84 84),Z1941,Z1941⟩,⟨(R (R Z2884 u24 24) u40 40),Z6599,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z452 65),Z3745,Z7254,(R u65 Z452 65)⟩,⟨Z1303,(R Z4824 u72 72),Z1303,Z1303⟩,⟨Z2214,(R Z5409 u86 86),Z2214,Z2214⟩,⟨(R u127 Z3051 127),(R Z6774 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4030 u72 72),Z7460,(R Z616 u108 108)⟩,⟨Z1420,Z4976,Z1420,Z1420⟩,⟨(R u49 Z2509 49),(R Z5722 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u94 Z3219 94),Z6895,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3454,Z7037,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4344 u106 106),Z7747,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1765,(R Z5175 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2731 113),Z6139,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3642,(R Z7163 u108 108),(R u65 Z239 65)⟩,⟨(R (R Z1102 u24 24) u30 30),Z4692,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u104 Z2010 104),(R (R Z5297 u84 84) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6703,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z496,Z3826,(R Z7285 u108 108),Z496⟩,⟨Z1329,(R (R Z4875 u72 72) u102 102),Z1329,Z1329⟩,⟨(R u36 Z2256 36),(R Z5493 u106 106),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3095,Z6817,Z3095,Z3095⟩⟩,⟨⟨Z676,(R Z4122 u84 84),Z7591,Z676⟩,⟨(R Z1446 u84 84),(R Z5024 u102 102),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u113 Z2534 113),(R Z5794 u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3245 63),Z6916,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3505,(R Z7063 u108 108),(R u65 Z66 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4422,Z7770,(R (R Z913 u84 84) u86 86)⟩,⟨(R u36 Z1826 36),(R (R Z5205 u84 84) u86 86),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2778,Z6227,Z2778,Z2778⟩⟩,⟨⟨Z300,Z3670,Z7184,Z300⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z4752 u72 72) u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2128,(R (R Z5331 u86 86) u102 102),Z2128,Z2128⟩,⟨Z2965,Z6730,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z543 79),Z3863,Z7342,(R u79 Z543 79)⟩,⟨Z1375,Z4918,Z1375,Z1375⟩,⟨Z2338,(R Z5556 u102 102),Z2338,Z2338⟩,⟨Z3124,Z6850,Z3124,Z3124⟩⟩,⟨⟨(R u94 Z709 94),Z4178,Z7622,(R u94 Z709 94)⟩,⟨(R u94 Z1529 94),(R Z5062 u84 84),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2551 49),(R Z5816 u102 102),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3268 63),Z6961,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3540,Z7106,(R u65 Z118 65)⟩,⟨Z973,Z4524,Z7805,Z973⟩,⟨Z1896,(R Z5232 u84 84),Z1896,Z1896⟩,⟨(R u127 Z2837 127),(R Z6474 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3706,Z7221,(R (R Z377 u24 24) u40 40)⟩,⟨Z1264,(R (R Z4785 u72 72) u86 86),Z1264,Z1264⟩,⟨Z2147,(R Z5370 u86 86),Z2147,Z2147⟩,⟨Z3002,Z6749,Z3002,Z3002⟩⟩,⟨⟨Z587,Z3963,Z7395,Z587⟩,⟨Z1400,(R (R Z4943 u86 86) u102 102),Z1400,Z1400⟩,⟨Z2367,Z5605,Z2367,Z2367⟩,⟨Z3194,(R Z6876 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z734 15),(R Z4252 u84 84),Z7651,(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5082 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),Z5971,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3319,(R Z6996 u108 108),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,Z7024,(R u65 Z21 65)⟩,⟨(R u15 Z764 15),(R Z4306 u86 86),Z7733,(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5142,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2694 u100 100),Z6079,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3614,Z7142,(R u1 Z200 1)⟩,⟨Z1064,Z4640,(R Z7845 u108 108),Z1064⟩,⟨(R Z1945 u40 40),(R (R Z5279 u84 84) u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u88 Z2889 88),Z6618,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z472,Z3756,(R Z7260 u108 108),Z472⟩,⟨(R Z1314 u30 30),(R Z4836 u72 72),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2235,(R Z5424 u106 106),Z2235,Z2235⟩,⟨(R u127 Z3062 127),Z6778,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4042 u72 72),(R Z7482 u108 108),(R u15 Z622 15)⟩,⟨Z1426,(R Z4982 u102 102),Z1426,Z1426⟩,⟨(R u49 Z2515 49),(R Z5733 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u94 Z3223 94),Z6899,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,Z7043,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4362,Z7757,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1791,Z5190,Z1791,Z1791⟩,⟨(R u113 Z2739 113),Z6159,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z261,Z3651,Z7169,Z261⟩,⟨(R Z1154 u24 24),Z4728,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 (R (R (R Z2079 u72 72) u100 100) u102 102) 104),(R Z5306 u84 84),(R u104 (R (R (R Z2079 u72 72) u100 100) u102 102) 104),(R u104 (R (R (R Z2079 u72 72) u100 100) u102 102) 104)⟩,⟨(R u49 Z2927 49),Z6714,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z506,Z3830,Z7291,Z506⟩,⟨(R u94 Z1333 94),(R (R Z4888 u72 72) u106 106),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R Z2265 u48 48),Z5521,(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨Z3101,Z6826,Z3101,Z3101⟩⟩,⟨⟨Z693,Z4130,Z7595,Z693⟩,⟨(R Z1471 u30 30),(R Z5029 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2538 113),(R (R Z5799 u102 102) u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3250 127),Z6929,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3512,Z7070,(R u65 Z70 65)⟩,⟨Z922,Z4466,Z7784,Z922⟩,⟨(R u36 Z1833 36),(R (R Z5213 u84 84) u102 102),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2801 u86 86),Z6279,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z309 15),Z3677,Z7189,(R u15 Z309 15)⟩,⟨(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88),(R (R Z4761 u72 72) u106 106),(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88)⟩,⟨(R Z2134 u106 106),(R Z5337 u86 86),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2978,Z6735,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z551 79),Z3873,Z7359,(R u79 Z551 79)⟩,⟨Z1387,(R Z4924 u84 84),Z1387,Z1387⟩,⟨(R Z2344 u111 111),(R Z5569 u106 106),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3140 63),Z6855,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4192 u84 84) u86 86),(R Z7626 u108 108),(R u94 Z713 94)⟩,⟨(R u94 Z1536 94),(R Z5068 u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2571 113),Z5827,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3291 127),Z6970,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3560,Z7112,(R u65 Z129 65)⟩,⟨Z980,Z4544,(R Z7810 u108 108),Z980⟩,⟨Z1913,(R (R Z5238 u84 84) u102 102),Z1913,Z1913⟩,⟨(R u127 Z2847 127),Z6547,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3716,Z7226,(R u1 Z411 1)⟩,⟨Z1283,(R (R Z4791 u72 72) u86 86),Z1283,Z1283⟩,⟨Z2151,(R (R Z5387 u86 86) u102 102),Z2151,Z2151⟩,⟨Z3013,Z6755,Z3013,Z3013⟩⟩,⟨⟨Z591,(R (R Z3986 u72 72) u86 86),Z7422,Z591⟩,⟨Z1404,(R Z4947 u86 86),Z1404,Z1404⟩,⟨(R Z2371 u48 48),(R Z5635 u106 106),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R Z3201 u30 30),Z6880,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4262 u86 86),(R Z7662 u108 108),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5087 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2624 113),Z5995,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3323,Z7000,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,(R Z7028 u108 108),(R u65 Z25 65)⟩,⟨(R u112 (R u79 Z788 79) 112),Z4318,Z7738,(R u112 (R u79 Z788 79) 112)⟩,⟨Z1712,(R (R Z5158 u102 102) u106 106),Z1712,Z1712⟩,⟨(R (R Z2698 u84 84) u100 100),Z6091,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3618,Z7149,(R u65 Z221 65)⟩,⟨(R Z1074 u86 86),(R Z4652 u106 106),Z7849,(R Z1074 u86 86)⟩,⟨Z1977,(R (R Z5284 u84 84) u102 102),Z1977,Z1977⟩,⟨(R u104 Z2897 104),(R Z6655 u108 108),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z480,Z3773,(R Z7267 u108 108),Z480⟩,⟨(R u94 Z1319 94),(R Z4853 u72 72),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z5455 u102 102),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3073,Z6792,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z647 79),Z4070,Z7568,(R u79 Z647 79)⟩,⟨Z1433,(R Z4993 u102 102),Z1433,Z1433⟩,⟨(R u113 Z2526 113),Z5738,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3234 63),Z6904,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,(R Z7048 u108 108),(R u1 Z42 1)⟩,⟨Z877,(R Z4388 u102 102),(R Z7761 u108 108),Z877⟩,⟨(R Z1812 u100 100),(R (R Z5195 u84 84) u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2750,Z6195,Z2750,Z2750⟩⟩,⟨⟨Z270,Z3656,Z7173,Z270⟩,⟨(R u88 Z1161 88),(R (R Z4735 u72 72) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2104,(R Z5313 u86 86),Z2104,Z2104⟩,⟨(R u113 Z2943 113),Z6721,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z510 u106 106),Z3847,Z7305,(R Z510 u106 106)⟩,⟨Z1343,(R Z4904 u84 84),Z1343,Z1343⟩,⟨Z2318,Z5534,Z2318,Z2318⟩,⟨Z3112,Z6840,Z3112,Z3112⟩⟩,⟨⟨(R Z697 u30 30),Z4142,Z7602,(R Z697 u30 30)⟩,⟨(R u94 Z1481 94),(R Z5040 u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2543 49),(R Z5804 u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3256 127),Z6936,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,Z7095,(R u1 Z91 1)⟩,⟨Z941,Z4484,(R Z7790 u108 108),Z941⟩,⟨(R (R u36 Z1843 36) u40 40),(R Z5222 u84 84),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6335,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3683,Z7196,(R u79 Z341 79)⟩,⟨Z1239,(R (R Z4771 u72 72) u84 84),Z1239,Z1239⟩,⟨Z2139,(R (R Z5343 u86 86) u102 102),Z2139,Z2139⟩,⟨Z2986,Z6740,Z2986,Z2986⟩⟩,⟨⟨Z562,Z3877,Z7369,Z562⟩,⟨Z1392,(R (R Z4930 u84 84) u106 106),Z1392,Z1392⟩,⟨Z2353,Z5579,Z2353,Z2353⟩,⟨(R u127 Z3154 127),Z6861,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4210 u84 84),Z7632,(R u94 Z717 94)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z5073 u86 86),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u113 Z2575 113),(R Z5845 u106 106),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3295 127),(R Z6977 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3574,Z7116,(R u36 Z150 36)⟩,⟨Z990,(R (R Z4593 u102 102) u106 106),Z7815,Z990⟩,⟨(R Z1922 u102 102),(R Z5246 u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2855,Z6563,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z434 65),Z3726,(R Z7233 u108 108),(R u65 Z434 65)⟩,⟨Z1288,(R (R Z4797 u72 72) u86 86),Z1288,Z1288⟩,⟨Z2155,(R (R Z5397 u86 86) u106 106),Z2155,Z2155⟩,⟨(R Z3017 u106 106),Z6760,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z602,(R Z3998 u72 72),Z7432,Z602⟩,⟨Z1408,Z4952,Z1408,Z1408⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5656 u106 106),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3209,Z6884,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4278 u86 86) u102 102),(R Z7673 u108 108),(R u79 Z744 79)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5104,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2635 113),Z6015,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3327,Z7005,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3380,(R Z7011 u108 108),(R u1 Z8 1)⟩,⟨(R u79 Z751 79),(R (R Z4288 u86 86) u106 106),(R Z7680 u108 108),(R u79 Z751 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5114,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u36 Z2664 36),Z6035,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3585,(R Z7132 u108 108),(R (R Z188 u72 72) u84 84)⟩,⟨Z1031,(R Z4612 u102 102),(R Z7836 u108 108),Z1031⟩,⟨Z1932,(R (R Z5259 u84 84) u102 102),Z1932,Z1932⟩,⟨(R Z2881 u24 24),Z6587,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z447 65),Z3738,Z7249,(R u65 Z447 65)⟩,⟨Z1297,(R (R Z4817 u72 72) u102 102),Z1297,Z1297⟩,⟨Z2191,(R Z5405 u86 86),Z2191,Z2191⟩,⟨(R u127 Z3045 127),Z6767,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4018 u72 72),Z7451,(R Z613 u108 108)⟩,⟨Z1413,(R Z4970 u102 102),Z1413,Z1413⟩,⟨(R u112 (R u104 Z2495 104) 112),(R (R Z5718 u102 102) u106 106),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3215,Z6891,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3439,Z7034,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4338,Z7744,(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5164 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2707 49),Z6119,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3637,Z7160,(R u65 Z233 65)⟩,⟨Z1095,Z4676,Z1095,Z1095⟩,⟨(R u104 Z2006 104),(R (R Z5293 u84 84) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 Z2902 104),(R Z6687 u108 108),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z486,Z3814,Z7280,Z486⟩,⟨(R u94 Z1325 94),(R (R Z4871 u72 72) u102 102),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u36 Z2250 36),(R Z5489 u106 106),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3092,(R Z6813 u108 108),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z660 79),Z4098,Z7577,(R u79 Z660 79)⟩,⟨Z1443,Z5010,Z1443,Z1443⟩,⟨(R u113 Z2531 113),(R (R Z5789 u102 102) u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3241 63),(R Z6912 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,Z7058,(R u65 Z63 65)⟩,⟨Z889,Z4410,Z7766,Z889⟩,⟨(R u36 Z1820 36),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2769,Z6219,Z2769,Z2769⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3665,Z7180,(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1181,(R (R Z4744 u72 72) u106 106),Z1181,Z1181⟩,⟨Z2121,(R Z5327 u86 86),Z2121,Z2121⟩,⟨(R u113 Z2955 113),Z6727,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3860,(R Z7338 u108 108),(R u15 Z524 15)⟩,⟨Z1369,Z4910,Z1369,Z1369⟩,⟨Z2329,Z5540,Z2329,Z2329⟩,⟨(R Z3121 u108 108),Z6846,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z706,Z4160,Z7611,Z706⟩,⟨Z1493,(R (R Z5057 u84 84) u86 86),Z1493,Z1493⟩,⟨(R u49 Z2548 49),(R Z5810 u102 102),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3264,Z6944,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3533,(R Z7102 u108 108),(R u65 Z115 65)⟩,⟨(R Z967 u84 84),(R Z4518 u102 102),Z7796,(R Z967 u84 84)⟩,⟨Z1892,(R (R Z5228 u84 84) u106 106),Z1892,Z1892⟩,⟨(R u63 Z2815 63),Z6453,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z374 u24 24),Z3701,Z7217,(R Z374 u24 24)⟩,⟨Z1259,(R (R Z4781 u72 72) u84 84),Z1259,Z1259⟩,⟨Z2144,(R Z5360 u86 86),Z2144,Z2144⟩,⟨Z2991,Z6746,Z2991,Z2991⟩⟩,⟨⟨Z581,Z3882,(R Z7389 u108 108),Z581⟩,⟨Z1397,(R Z4938 u86 86),Z1397,Z1397⟩,⟨Z2358,(R Z5599 u102 102),Z2358,Z2358⟩,⟨Z3175,Z6873,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z730 15),(R Z4224 u84 84),Z7648,(R u15 Z730 15)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R (R Z5079 u86 86) u102 102),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u49 Z2595 49),Z5959,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z6992,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3395,Z7015,(R u1 Z18 1)⟩,⟨(R u15 Z760 15),(R Z4296 u86 86),Z7685,(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5129 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2669,Z6065,Z2669,Z2669⟩⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z3594,Z7136,(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1048,Z4628,Z7842,Z1048⟩,⟨Z1942,(R Z5266 u84 84),Z1942,Z1942⟩,⟨(R (R Z2885 u24 24) u40 40),Z6607,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z455,Z3746,Z7255,Z455⟩,⟨Z1304,(R Z4825 u72 72),Z1304,Z1304⟩,⟨Z2229,(R Z5415 u86 86),Z2229,Z2229⟩,⟨(R u127 Z3056 127),Z6775,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4032 u72 72),Z7465,(R Z617 u108 108)⟩,⟨Z1421,Z4977,Z1421,Z1421⟩,⟨(R u49 Z2510 49),(R Z5723 u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3220,(R Z6896 u108 108),Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z35,Z3455,Z7038,Z35⟩,⟨(R u113 (R u65 Z847 65) 113),Z4346,(R Z7754 u108 108),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1770 36),(R Z5176 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2732 113),Z6147,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z244,Z3644,(R Z7164 u108 108),Z244⟩,⟨Z1129,Z4698,Z1129,Z1129⟩,⟨(R u104 Z2013 104),(R Z5300 u84 84),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2912,Z6707,Z2912,Z2912⟩⟩,⟨⟨Z497,Z3827,(R Z7286 u108 108),Z497⟩,⟨Z1330,(R Z4878 u72 72),Z1330,Z1330⟩,⟨(R u36 Z2257 36),Z5510,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3096,Z6819,Z3096,Z3096⟩⟩,⟨⟨Z682,(R Z4124 u84 84),(R Z7592 u108 108),Z682⟩,⟨Z1447,(R Z5026 u102 102),Z1447,Z1447⟩,⟨(R u113 Z2535 113),(R Z5795 u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3247 63),Z6917,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,Z7065,(R u65 Z67 65)⟩,⟨(R Z914 u84 84),Z4438,Z7773,(R Z914 u84 84)⟩,⟨(R u36 Z1827 36),(R (R Z5206 u84 84) u86 86),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2781,Z6231,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z302 15),Z3671,Z7185,(R u15 Z302 15)⟩,⟨(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R Z4754 u72 72),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88)⟩,⟨(R Z2130 u106 106),(R Z5332 u86 86),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2966,Z6731,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z544 79),Z3864,Z7353,(R u79 Z544 79)⟩,⟨Z1376,Z4919,Z1376,Z1376⟩,⟨Z2339,(R Z5557 u102 102),Z2339,Z2339⟩,⟨(R u63 Z3126 63),(R Z6851 u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z710,Z4180,(R Z7623 u108 108),Z710⟩,⟨(R u94 Z1530 94),(R (R Z5064 u84 84) u102 102),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2568 113),(R Z5817 u106 106),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3269 63),Z6962,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3542,Z7108,(R u65 Z126 65)⟩,⟨Z974,(R Z4528 u106 106),Z7806,Z974⟩,⟨Z1897,(R Z5233 u84 84),Z1897,Z1897⟩,⟨(R u127 Z2840 127),Z6487,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3708,(R Z7222 u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨Z1273,(R (R Z4786 u72 72) u86 86),Z1273,Z1273⟩,⟨Z2148,(R Z5371 u86 86),Z2148,Z2148⟩,⟨Z3004,Z6751,Z3004,Z3004⟩⟩,⟨⟨Z588,(R Z3978 u72 72),Z7396,Z588⟩,⟨Z1401,(R Z4944 u86 86),Z1401,Z1401⟩,⟨Z2368,Z5606,Z2368,Z2368⟩,⟨Z3198,(R Z6877 u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z735 15),(R Z4254 u86 86),(R Z7655 u108 108),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5083 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2621 113),Z5979,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3320,Z6997,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,Z7025,(R u65 Z22 65)⟩,⟨(R u15 Z766 15),(R Z4310 u86 86),Z7735,(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5143,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2695 u84 84),(R Z6083 u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u1 Z201 1),Z3615,Z7144,(R u1 Z201 1)⟩,⟨(R Z1070 u86 86),Z4642,(R Z7846 u108 108),(R Z1070 u86 86)⟩,⟨(R Z1946 u40 40),(R (R Z5280 u84 84) u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u104 Z2891 104),Z6619,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z475,Z3763,Z7262,Z475⟩,⟨(R u94 Z1315 94),(R (R Z4840 u72 72) u102 102),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R (R Z2236 u108 108) u111 111),Z5429,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u127 Z3063 127),Z6781,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4048 u72 72),Z7486,(R u15 Z634 15)⟩,⟨Z1427,(R Z4984 u106 106),Z1427,Z1427⟩,⟨(R u49 Z2518 49),(R Z5735 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3224,Z6900,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3462,Z7044,(R u1 Z39 1)⟩,⟨Z864,Z4366,Z7758,Z864⟩,⟨Z1808,Z5192,Z1808,Z1808⟩,⟨(R u113 Z2743 113),Z6163,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z262,Z3652,Z7170,Z262⟩,⟨(R u88 Z1156 88),Z4732,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2083,(R Z5310 u84 84),Z2083,Z2083⟩,⟨(R u49 Z2930 49),Z6715,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z507 u106 106),Z3831,Z7292,(R Z507 u106 106)⟩,⟨Z1334,(R Z4889 u72 72),Z1334,Z1334⟩,⟨Z2295,(R Z5525 u106 106),Z2295,Z2295⟩,⟨Z3106,Z6827,Z3106,Z3106⟩⟩,⟨⟨(R Z694 u30 30),Z4134,Z7596,(R Z694 u30 30)⟩,⟨(R u94 Z1478 94),(R Z5036 u106 106),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2540 113),(R (R Z5800 u102 102) u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3252 127),Z6930,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3515,(R Z7077 u108 108),(R u65 Z71 65)⟩,⟨Z925,Z4468,Z7785,Z925⟩,⟨(R u36 Z1834 36),(R (R Z5215 u84 84) u106 106),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6287,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z317 15),Z3679,Z7190,(R u15 Z317 15)⟩,⟨Z1235,(R Z4766 u72 72),Z1235,Z1235⟩,⟨Z2135,(R Z5338 u86 86),Z2135,Z2135⟩,⟨Z2981,Z6736,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z555 79),Z3874,Z7361,(R u79 Z555 79)⟩,⟨Z1388,(R Z4925 u84 84),Z1388,Z1388⟩,⟨(R Z2345 u111 111),(R Z5570 u106 106),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3151 127),Z6857,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4194 u84 84),Z7627,(R u94 Z714 94)⟩,⟨(R u94 Z1538 94),(R Z5070 u84 84),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2572 113),(R Z5838 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3292 127),Z6972,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3561,(R Z7113 u108 108),(R u65 Z130 65)⟩,⟨Z984,Z4552,(R Z7811 u108 108),Z984⟩,⟨(R Z1918 u102 102),(R (R Z5240 u84 84) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2849 127),(R Z6551 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3718,Z7228,(R u1 Z414 1)⟩,⟨Z1285,(R (R (R Z4792 u72 72) u86 86) u106 106),Z1285,Z1285⟩,⟨Z2152,(R (R Z5388 u86 86) u102 102),Z2152,Z2152⟩,⟨(R Z3014 u106 106),Z6756,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z593,(R (R Z3988 u72 72) u86 86),Z7424,Z593⟩,⟨Z1405,(R Z4949 u86 86),Z1405,Z1405⟩,⟨(R u112 Z2377 112),(R Z5636 u106 106),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3202 u30 30),Z6881,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4266 u86 86),Z7664,(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5088,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),Z5999,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3324,Z7001,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3433,(R Z7029 u108 108),(R u65 Z26 65)⟩,⟨(R u79 Z790 79),Z4320,Z7739,(R u79 Z790 79)⟩,⟨(R u36 Z1723 36),(R Z5159 u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6095,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3619,Z7150,(R u65 Z225 65)⟩,⟨Z1075,(R Z4656 u106 106),Z7852,Z1075⟩,⟨(R Z1999 u40 40),(R (R Z5285 u84 84) u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u88 Z2898 88),Z6663,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z482,Z3774,Z7269,Z482⟩,⟨(R u94 Z1320 94),(R Z4857 u72 72),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2241 u111 111),(R Z5457 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3085,Z6808,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z648 79),Z4074,Z7569,(R u79 Z648 79)⟩,⟨Z1436,(R Z4995 u106 106),Z1436,Z1436⟩,⟨(R u113 Z2527 113),Z5741,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3235 63),Z6905,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,Z7050,(R u1 Z43 1)⟩,⟨Z878,Z4392,(R Z7762 u108 108),Z878⟩,⟨(R Z1813 u100 100),(R (R Z5196 u84 84) u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2753,Z6199,Z2753,Z2753⟩⟩,⟨⟨Z272,Z3658,Z7175,Z272⟩,⟨(R u88 Z1162 88),(R Z4737 u72 72),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2105,(R (R Z5318 u86 86) u102 102),Z2105,Z2105⟩,⟨(R u113 Z2946 113),Z6722,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z511 u106 106),Z3848,Z7320,(R Z511 u106 106)⟩,⟨Z1344,(R Z4905 u86 86),Z1344,Z1344⟩,⟨Z2319,(R Z5535 u106 106),Z2319,Z2319⟩,⟨Z3115,Z6842,Z3115,Z3115⟩⟩,⟨⟨Z702,Z4144,Z7604,Z702⟩,⟨(R u94 Z1482 94),(R Z5041 u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2544 49),(R Z5805 u102 102),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3257 127),Z6937,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3525,Z7097,(R u1 Z92 1)⟩,⟨Z960,(R Z4488 u106 106),Z7791,Z960⟩,⟨(R (R u36 Z1844 36) u40 40),(R Z5223 u84 84),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨Z2806,Z6411,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),Z3686,(R Z7197 u108 108),(R u79 Z343 79)⟩,⟨Z1241,(R (R Z4773 u72 72) u84 84),Z1241,Z1241⟩,⟨Z2140,(R (R Z5345 u86 86) u106 106),Z2140,Z2140⟩,⟨Z2987,Z6742,Z2987,Z2987⟩⟩,⟨⟨Z565,Z3878,Z7371,Z565⟩,⟨Z1393,(R Z4934 u84 84),Z1393,Z1393⟩,⟨Z2354,Z5580,Z2354,Z2354⟩,⟨(R u127 Z3163 127),Z6862,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z719,(R Z4212 u84 84),Z7643,Z719⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z5074 u86 86),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u113 Z2576 113),(R Z5850 u106 106),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z6978,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨Z158,Z3575,Z7117,Z158⟩,⟨(R Z995 u24 24),(R (R Z4596 u102 102) u106 106),Z7816,(R Z995 u24 24)⟩,⟨Z1923,(R (R Z5249 u84 84) u102 102),Z1923,Z1923⟩,⟨Z2859,Z6567,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z437 65),Z3732,Z7235,(R u65 Z437 65)⟩,⟨Z1290,(R (R Z4798 u72 72) u86 86),Z1290,Z1290⟩,⟨Z2156,(R (R Z5398 u86 86) u106 106),Z2156,Z2156⟩,⟨Z3018,Z6761,Z3018,Z3018⟩⟩,⟨⟨Z603,(R Z4002 u72 72),Z7433,Z603⟩,⟨Z1409,(R Z4957 u102 102),Z1409,Z1409⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5657,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3210 94),Z6885,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4280 u86 86) u102 102),Z7674,(R u79 Z745 79)⟩,⟨(R Z1629 u30 30),(R Z5106 u102 102),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2636 113),Z6019,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3328,Z7006,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3392,Z7012,(R u1 Z9 1)⟩,⟨(R u79 Z752 79),(R Z4290 u86 86),(R Z7681 u108 108),(R u79 Z752 79)⟩,⟨(R u88 Z1649 88),Z5116,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2665,Z6039,Z2665,Z2665⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3589,Z7133,(R (R Z189 u72 72) u100 100)⟩,⟨Z1032,(R Z4618 u102 102),Z7838,Z1032⟩,⟨Z1933,(R (R Z5261 u84 84) u106 106),Z1933,Z1933⟩,⟨(R (R Z2882 u24 24) u40 40),Z6591,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z449 65),Z3739,Z7251,(R u65 Z449 65)⟩,⟨Z1298,(R (R Z4819 u72 72) u106 106),Z1298,Z1298⟩,⟨Z2193,(R Z5406 u86 86),Z2193,Z2193⟩,⟨(R u127 Z3049 127),Z6769,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4020 u72 72),Z7458,(R Z614 u108 108)⟩,⟨Z1414,(R Z4972 u106 106),Z1414,Z1414⟩,⟨(R u112 Z2496 112),(R Z5719 u102 102),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨(R u94 Z3216 94),Z6892,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3451,Z7035,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4342 u106 106),Z7745,(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5166,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2719 49),Z6131,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3639,Z7161,(R u65 Z237 65)⟩,⟨(R (R Z1098 u24 24) u30 30),Z4684,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u104 Z2007 104),(R (R Z5295 u84 84) u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u88 Z2903 88),Z6691,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z488,Z3816,Z7282,Z488⟩,⟨(R u94 Z1326 94),(R (R Z4873 u72 72) u102 102),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u36 Z2251 36),(R Z5491 u106 106),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3093,Z6814,Z3093,Z3093⟩⟩,⟨⟨Z669,Z4100,Z7588,Z669⟩,⟨(R Z1444 u84 84),(R Z5021 u102 102),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2532 113),(R Z5790 u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3242 63),Z6914,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,Z7060,(R u65 Z64 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z4412,Z7767,(R (R Z911 u84 84) u86 86)⟩,⟨(R u36 Z1821 36),(R (R Z5202 u84 84) u86 86),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2773,Z6223,Z2773,Z2773⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3666,Z7182,(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 Z1217 88),(R Z4749 u72 72),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2122,(R Z5328 u86 86),Z2122,Z2122⟩,⟨(R u113 Z2956 113),Z6728,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3861,Z7340,(R u15 Z531 15)⟩,⟨Z1370,(R Z4912 u102 102),Z1370,Z1370⟩,⟨Z2330,Z5541,Z2330,Z2330⟩,⟨(R Z3122 u108 108),Z6847,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4164 u106 106),(R Z7618 u108 108),(R u94 Z707 94)⟩,⟨Z1499,(R Z5059 u84 84),Z1499,Z1499⟩,⟨(R u49 Z2549 49),(R Z5814 u102 102),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3265 63),Z6945,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3536,Z7104,(R u65 Z116 65)⟩,⟨Z969,(R Z4520 u102 102),(R Z7803 u108 108),Z969⟩,⟨Z1893,(R Z5229 u84 84),Z1893,Z1893⟩,⟨(R u63 Z2826 63),Z6455,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z375 u40 40),Z3703,Z7218,(R Z375 u40 40)⟩,⟨Z1260,(R (R Z4782 u72 72) u84 84),Z1260,Z1260⟩,⟨Z2145,(R (R Z5364 u86 86) u102 102),Z2145,Z2145⟩,⟨Z2992,Z6747,Z2992,Z2992⟩⟩,⟨⟨Z585,Z3886,(R Z7391 u108 108),Z585⟩,⟨Z1398,(R Z4939 u86 86),Z1398,Z1398⟩,⟨Z2365,(R Z5601 u106 106),Z2365,Z2365⟩,⟨Z3177,(R Z6874 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z731 15),(R Z4234 u84 84),Z7649,(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5080 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),Z5963,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3317,Z6993,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3397,(R Z7022 u108 108),(R u65 Z19 65)⟩,⟨(R u15 Z761 15),(R Z4302 u86 86),Z7686,(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5139 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2678,Z6067,Z2678,Z2678⟩⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),Z3595,Z7137,(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z1049,Z4630,(R Z7843 u108 108),Z1049⟩,⟨Z1943,(R (R Z5277 u84 84) u102 102),Z1943,Z1943⟩,⟨Z2886,(R Z6611 u108 108),Z2886,Z2886⟩⟩,⟨⟨Z459,Z3747,Z7256,Z459⟩,⟨Z1308,(R Z4827 u72 72),Z1308,Z1308⟩,⟨Z2230,(R Z5416 u86 86),Z2230,Z2230⟩,⟨(R u127 Z3057 127),Z6776,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z618,(R Z4038 u72 72),(R Z7480 u108 108),Z618⟩,⟨Z1423,Z4978,Z1423,Z1423⟩,⟨(R u49 Z2511 49),(R Z5724 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u94 Z3221 94),Z6897,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3456,Z7040,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4350,Z7755,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1771 36),(R Z5177 u106 106),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2733 113),(R Z6151 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z247,Z3647,(R Z7165 u108 108),Z247⟩,⟨(R Z1150 u24 24),Z4700,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2029 u111 111),(R Z5304 u84 84),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u49 Z2920 49),Z6711,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z499,Z3828,Z7287,Z499⟩,⟨(R u94 Z1331 94),(R (R Z4883 u72 72) u106 106),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2258,(R Z5514 u106 106),Z2258,Z2258⟩,⟨Z3097,Z6820,Z3097,Z3097⟩⟩,⟨⟨Z689,(R Z4126 u86 86),Z7593,Z689⟩,⟨(R Z1469 u30 30),(R Z5027 u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2536 113),(R (R Z5796 u102 102) u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3248 127),Z6920,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3508,Z7067,(R u65 Z68 65)⟩,⟨(R Z915 u86 86),(R Z4444 u106 106),Z7774,(R Z915 u86 86)⟩,⟨(R u36 Z1828 36),(R (R Z5207 u84 84) u86 86),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2790,Z6255,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z305 15),Z3672,Z7186,(R u15 Z305 15)⟩,⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),(R Z4757 u72 72),(R u88 (R (R Z1232 u72 72) u86 86) 88),(R u88 (R (R Z1232 u72 72) u86 86) 88)⟩,⟨(R Z2131 u106 106),(R (R Z5333 u86 86) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2972,Z6732,Z2972,Z2972⟩⟩,⟨⟨(R u79 Z545 79),Z3866,Z7356,(R u79 Z545 79)⟩,⟨Z1381,(R (R Z4921 u84 84) u86 86),Z1381,Z1381⟩,⟨(R Z2342 u111 111),(R Z5558 u102 102),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3127 63),Z6853,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u94 Z711 94),Z4188,(R Z7624 u108 108),(R u94 Z711 94)⟩,⟨(R u94 Z1532 94),(R (R Z5066 u84 84) u106 106),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2569 113),(R Z5818 u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3271 63),(R Z6966 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3543,Z7109,(R u65 Z127 65)⟩,⟨Z978,Z4532,(R Z7808 u108 108),Z978⟩,⟨Z1911,(R Z5234 u84 84),Z1911,Z1911⟩,⟨(R u127 Z2841 127),Z6535,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3710,Z7224,(R (R Z379 u24 24) u40 40)⟩,⟨Z1274,(R (R Z4787 u72 72) u86 86),Z1274,Z1274⟩,⟨Z2149,(R (R Z5382 u86 86) u102 102),Z2149,Z2149⟩,⟨Z3006,Z6752,Z3006,Z3006⟩⟩,⟨⟨Z589,(R Z3980 u72 72),Z7397,Z589⟩,⟨Z1402,(R (R Z4945 u86 86) u106 106),Z1402,Z1402⟩,⟨(R Z2369 u48 48),(R (R Z5618 u102 102) u106 106),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R Z3199 u30 30),Z6878,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4258 u86 86),Z7657,(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5085 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2622 113),Z5983,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3321,Z6998,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,Z7026,(R u65 Z23 65)⟩,⟨(R u79 Z785 79),(R Z4312 u86 86),(R Z7736 u108 108),(R u79 Z785 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5146,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6087,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z206 1),Z3616,Z7146,(R u1 Z206 1)⟩,⟨(R Z1071 u86 86),Z4646,(R Z7847 u108 108),(R Z1071 u86 86)⟩,⟨(R Z1948 u40 40),(R (R Z5282 u84 84) u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u88 Z2892 88),Z6623,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z476,Z3765,Z7263,Z476⟩,⟨Z1317,(R (R Z4842 u72 72) u106 106),Z1317,Z1317⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z5436 u106 106),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3068,(R Z6788 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z645 79),(R Z4058 u86 86),Z7487,(R u79 Z645 79)⟩,⟨Z1430,Z4988,Z1430,Z1430⟩,⟨(R u49 Z2524 49),(R Z5736 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3232 63),Z6901,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,Z7045,(R u1 Z40 1)⟩,⟨Z875,Z4370,(R Z7759 u108 108),Z875⟩,⟨Z1809,(R (R Z5193 u84 84) u86 86),Z1809,Z1809⟩,⟨(R u113 Z2744 113),Z6166,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z263,Z3653,Z7171,Z263⟩,⟨(R u88 Z1158 88),(R Z4733 u72 72),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2084,(R Z5311 u84 84),Z2084,Z2084⟩,⟨(R u49 Z2932 49),Z6716,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z508 u106 106),Z3832,Z7295,(R Z508 u106 106)⟩,⟨Z1338,(R Z4901 u72 72),Z1338,Z1338⟩,⟨Z2300,Z5530,Z2300,Z2300⟩,⟨Z3108,Z6828,Z3108,Z3108⟩⟩,⟨⟨(R Z695 u30 30),Z4136,Z7597,(R Z695 u30 30)⟩,⟨(R u94 Z1479 94),(R Z5037 u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2541,(R (R Z5801 u102 102) u106 106),Z2541,Z2541⟩,⟨(R u127 Z3253 127),Z6931,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z87,Z3517,Z7080,Z87⟩,⟨Z926,Z4472,(R Z7788 u108 108),Z926⟩,⟨(R u36 Z1838 36),(R Z5219 u84 84),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6291,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3680,Z7192,(R u15 Z320 15)⟩,⟨Z1236,(R (R (R Z4768 u72 72) u84 84) u86 86),Z1236,Z1236⟩,⟨Z2137,(R Z5339 u86 86),Z2137,Z2137⟩,⟨Z2982,Z6738,Z2982,Z2982⟩⟩,⟨⟨(R u79 Z556 79),Z3875,(R Z7365 u108 108),(R u79 Z556 79)⟩,⟨Z1389,(R Z4926 u84 84),Z1389,Z1389⟩,⟨(R Z2347 u111 111),(R Z5571 u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3152 127),(R Z6858 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z715,(R Z4198 u84 84),Z7629,Z715⟩,⟨(R u94 Z1539 94),(R Z5071 u84 84),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 Z2573 113),(R Z5841 u106 106),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z6973,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3566,Z7114,Z141⟩,⟨Z985,(R Z4590 u102 102),Z7812,Z985⟩,⟨(R Z1919 u102 102),(R Z5244 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2850 127),Z6555,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3719,Z7229,(R u1 Z415 1)⟩,⟨Z1286,(R (R Z4793 u72 72) u86 86),Z1286,Z1286⟩,⟨Z2153,(R (R Z5389 u86 86) u102 102),Z2153,Z2153⟩,⟨(R Z3015 u106 106),Z6758,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z594,(R Z3990 u72 72),(R Z7429 u108 108),Z594⟩,⟨Z1406,(R Z4950 u86 86),Z1406,Z1406⟩,⟨(R u112 Z2378 112),Z5650,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3203 u30 30),Z6882,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4270 u86 86),Z7665,(R u79 Z742 79)⟩,⟨Z1606,(R Z5093 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2633 113),Z6007,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3325,Z7003,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,(R Z7030 u108 108),(R u65 Z27 65)⟩,⟨(R u112 (R u79 Z791 79) 112),Z4322,Z7740,(R u112 (R u79 Z791 79) 112)⟩,⟨Z1737,(R Z5160 u102 102),Z1737,Z1737⟩,⟨Z2700,Z6099,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z226 65),Z3620,Z7151,(R u65 Z226 65)⟩,⟨Z1082,(R Z4664 u106 106),Z1082,Z1082⟩,⟨(R Z2001 u40 40),(R Z5289 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 Z2899 104),(R Z6675 u108 108),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z483,Z3794,Z7270,Z483⟩,⟨(R u94 Z1321 94),(R (R Z4868 u72 72) u102 102),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u36 Z2244 36),(R (R Z5474 u102 102) u106 106),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3086,Z6809,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z657 79),Z4080,(R Z7573 u108 108),(R u79 Z657 79)⟩,⟨Z1439,(R Z5003 u102 102),Z1439,Z1439⟩,⟨(R u113 Z2528 113),Z5742,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3237 63),Z6907,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,Z7051,(R u1 Z44 1)⟩,⟨Z886,(R Z4393 u106 106),Z7763,Z886⟩,⟨(R Z1814 u100 100),(R (R Z5197 u84 84) u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2762,Z6203,Z2762,Z2762⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3660,Z7176,(R (R Z294 u72 72) u86 86)⟩,⟨Z1167,(R Z4738 u72 72),Z1167,Z1167⟩,⟨Z2107,(R Z5319 u86 86),Z2107,Z2107⟩,⟨(R u113 Z2947 113),Z6723,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z512,Z3849,Z7322,Z512⟩,⟨Z1356,Z4906,Z1356,Z1356⟩,⟨Z2326,Z5536,Z2326,Z2326⟩,⟨(R Z3118 u108 108),(R Z6843 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u94 Z703 94),Z4148,Z7606,(R u94 Z703 94)⟩,⟨(R u94 Z1483 94),Z5042,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2545 49),(R Z5806 u102 102),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3259 127),Z6938,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3527,Z7098,(R u1 Z100 1)⟩,⟨(R Z964 u84 84),Z4502,Z7792,(R Z964 u84 84)⟩,⟨Z1871,(R Z5224 u84 84),Z1871,Z1871⟩,⟨(R u63 Z2808 63),(R Z6431 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3688,Z7199,(R u79 Z344 79)⟩,⟨Z1242,(R (R (R Z4775 u72 72) u84 84) u102 102),Z1242,Z1242⟩,⟨Z2141,(R Z5349 u86 86),Z2141,Z2141⟩,⟨Z2988,(R Z6743 u108 108),Z2988,Z2988⟩⟩,⟨⟨Z567,Z3879,Z7376,Z567⟩,⟨Z1394,(R Z4935 u84 84),Z1394,Z1394⟩,⟨Z2355,Z5584,Z2355,Z2355⟩,⟨(R u127 Z3164 127),(R Z6869 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4218 u84 84) u102 102),Z7644,(R u15 Z726 15)⟩,⟨(R u94 Z1549 94),(R Z5075 u86 86),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2577 113),(R Z5851 u106 106),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3297 127),Z6979,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3577,Z7128,(R u36 Z159 36)⟩,⟨(R Z996 u24 24),(R Z4600 u102 102),Z7817,(R Z996 u24 24)⟩,⟨Z1929,(R (R Z5251 u84 84) u106 106),Z1929,Z1929⟩,⟨Z2860,Z6571,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z440 65),Z3733,Z7236,(R u65 Z440 65)⟩,⟨Z1291,(R (R Z4804 u72 72) u102 102),Z1291,Z1291⟩,⟨Z2157,(R (R Z5400 u86 86) u106 106),Z2157,Z2157⟩,⟨(R u63 Z3024 63),Z6762,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z605,(R Z4008 u72 72),Z7447,Z605⟩,⟨Z1410,(R Z4959 u106 106),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5678 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3211,Z6886,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z747 79),(R Z4282 u86 86),Z7677,(R u79 Z747 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5108 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2647,Z6023,Z2647,Z2647⟩,⟨Z3372,Z7007,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3393,Z7013,(R u1 Z12 1)⟩,⟨(R (R u79 Z757 79) u111 111),(R Z4292 u86 86),Z7683,(R (R u79 Z757 79) u111 111)⟩,⟨(R u88 Z1650 88),(R Z5118 u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u36 Z2666 36),Z6055,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3591,Z7134,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1037,(R Z4620 u102 102),Z7839,Z1037⟩,⟨Z1934,(R Z5262 u84 84),Z1934,Z1934⟩,⟨(R (R Z2883 u24 24) u40 40),Z6595,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z450 65),Z3742,(R Z7252 u108 108),(R u65 Z450 65)⟩,⟨Z1302,(R Z4823 u72 72),Z1302,Z1302⟩,⟨Z2212,(R Z5407 u86 86),Z2212,Z2212⟩,⟨(R u127 Z3050 127),Z6773,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4024 u72 72) u106 106),Z7459,(R Z615 u108 108)⟩,⟨Z1418,Z4974,Z1418,Z1418⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z5720 u102 102),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨Z3217,Z6893,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3452,Z7036,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4343 u106 106),Z7746,(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5167,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2727 113),Z6135,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3641,Z7162,(R u65 Z238 65)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4688,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u104 Z2009 104),(R (R Z5296 u84 84) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6695,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z491,Z3823,(R Z7284 u108 108),Z491⟩,⟨(R u94 Z1327 94),(R (R Z4874 u72 72) u102 102),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2252,(R Z5492 u106 106),Z2252,Z2252⟩,⟨Z3094,Z6816,Z3094,Z3094⟩⟩,⟨⟨Z671,Z4116,Z7589,Z671⟩,⟨(R Z1445 u84 84),(R (R Z5022 u102 102) u106 106),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2533 113),(R Z5791 u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3244 63),Z6915,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,Z7062,(R u65 Z65 65)⟩,⟨(R (R Z912 u84 84) u86 86),Z4420,Z7768,(R (R Z912 u84 84) u86 86)⟩,⟨(R u36 Z1822 36),(R (R Z5203 u84 84) u86 86),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2776,Z6225,Z2776,Z2776⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3668,(R Z7183 u108 108),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88),(R (R Z4751 u72 72) u84 84),(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88)⟩,⟨Z2125,(R Z5329 u86 86),Z2125,Z2125⟩,⟨(R u113 Z2958 113),Z6729,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3862,Z7341,(R u79 Z539 79)⟩,⟨Z1371,(R Z4914 u106 106),Z1371,Z1371⟩,⟨Z2331,(R (R Z5552 u102 102) u106 106),Z2331,Z2331⟩,⟨(R Z3123 u108 108),Z6848,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z708,Z4168,Z7620,Z708⟩,⟨(R u94 Z1527 94),(R Z5060 u84 84),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u49 Z2550 49),(R Z5815 u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3266 63),Z6959,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3538,Z7105,(R u65 Z117 65)⟩,⟨Z972,Z4522,Z7804,Z972⟩,⟨Z1894,(R Z5230 u84 84),Z1894,Z1894⟩,⟨(R u127 Z2834 127),Z6463,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3704,Z7219,(R (R Z376 u24 24) u40 40)⟩,⟨Z1262,(R (R Z4783 u72 72) u84 84),Z1262,Z1262⟩,⟨Z2146,(R (R Z5366 u86 86) u106 106),Z2146,Z2146⟩,⟨Z2995,Z6748,Z2995,Z2995⟩⟩,⟨⟨Z586,Z3915,Z7392,Z586⟩,⟨Z1399,(R Z4941 u86 86),Z1399,Z1399⟩,⟨Z2366,Z5602,Z2366,Z2366⟩,⟨Z3182,(R Z6875 u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z732 15),(R Z4250 u84 84),Z7650,(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5081 u86 86) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),Z5967,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3318,Z6995,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,Z7023,(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R Z4304 u86 86),Z7687,(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5141 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2684,Z6071,Z2684,Z2684⟩⟩,⟨⟨Z194,Z3613,(R Z7140 u108 108),Z194⟩,⟨Z1063,Z4638,(R Z7844 u108 108),Z1063⟩,⟨Z1944,(R (R (R Z5278 u84 84) u102 102) u106 106),Z1944,Z1944⟩,⟨(R u104 Z2888 104),Z6615,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z471,Z3749,Z7257,Z471⟩,⟨(R Z1311 u30 30),(R (R Z4829 u72 72) u102 102),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2231,(R Z5417 u86 86),Z2231,Z2231⟩,⟨(R u127 Z3061 127),Z6777,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4040 u72 72),(R Z7481 u108 108),(R u15 Z621 15)⟩,⟨Z1424,Z4980,Z1424,Z1424⟩,⟨(R u49 Z2514 49),(R Z5732 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u94 Z3222 94),Z6898,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3458,Z7041,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4358,Z7756,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1774 36),Z5178,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2738 113),Z6155,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z256,Z3649,(R Z7166 u108 108),Z256⟩,⟨(R Z1153 u24 24),Z4726,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z5305 u84 84),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u49 Z2921 49),Z6713,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z502,Z3829,Z7290,Z502⟩,⟨(R u94 Z1332 94),(R (R Z4886 u72 72) u106 106),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R u36 Z2262 36),Z5519,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3099,(R Z6824 u108 108),Z3099,Z3099⟩⟩,⟨⟨(R Z692 u30 30),(R Z4128 u86 86),Z7594,(R Z692 u30 30)⟩,⟨(R Z1470 u30 30),(R Z5028 u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2537 113),(R (R Z5797 u102 102) u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3249 127),(R Z6927 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3510,Z7069,(R u65 Z69 65)⟩,⟨Z917,Z4450,(R Z7782 u108 108),Z917⟩,⟨(R u36 Z1832 36),(R Z5208 u84 84),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2800 u102 102),(R Z6275 u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3675,Z7187,(R u15 Z308 15)⟩,⟨(R u88 (R (R Z1233 u72 72) u84 84) 88),(R (R Z4759 u72 72) u102 102),(R u88 (R (R Z1233 u72 72) u84 84) 88),(R u88 (R (R Z1233 u72 72) u84 84) 88)⟩,⟨(R Z2133 u106 106),(R Z5335 u86 86),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2977,Z6733,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z550 79),Z3868,(R Z7357 u108 108),(R u79 Z550 79)⟩,⟨Z1382,(R Z4923 u84 84),Z1382,Z1382⟩,⟨(R Z2343 u111 111),Z5564,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3128 63),Z6854,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z712,(R (R Z4190 u84 84) u86 86),(R Z7625 u108 108),Z712⟩,⟨(R u94 Z1533 94),(R Z5067 u84 84),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2570 113),(R Z5822 u106 106),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3273 63),Z6968,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3553,Z7110,(R u65 Z128 65)⟩,⟨Z979,Z4536,(R Z7809 u108 108),Z979⟩,⟨Z1912,(R Z5236 u84 84),Z1912,Z1912⟩,⟨(R u127 Z2846 127),Z6539,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z406,Z3713,Z7225,Z406⟩,⟨Z1282,(R (R (R Z4790 u72 72) u86 86) u102 102),Z1282,Z1282⟩,⟨Z2150,(R (R (R Z5383 u86 86) u102 102) u106 106),Z2150,Z2150⟩,⟨(R Z3012 u106 106),Z6754,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z590,(R (R Z3982 u72 72) u84 84),Z7413,Z590⟩,⟨Z1403,(R Z4946 u86 86),Z1403,Z1403⟩,⟨(R Z2370 u48 48),(R Z5623 u102 102),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R Z3200 u30 30),Z6879,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4260 u86 86),Z7659,(R u15 Z738 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5086 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2623 113),Z5991,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3322,Z6999,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,(R Z7027 u108 108),(R u65 Z24 65)⟩,⟨(R u79 Z787 79),Z4314,Z7737,(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5157 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6090,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3617,(R Z7147 u108 108),(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),Z4648,(R Z7848 u108 108),(R Z1072 u86 86)⟩,⟨(R Z1950 u40 40),(R (R Z5283 u84 84) u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6627,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z478,Z3771,Z7264,Z478⟩,⟨Z1318,(R (R Z4850 u72 72) u102 102),Z1318,Z1318⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z5447 u106 106),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3071,Z6791,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z646 79),Z4062,Z7488,(R u79 Z646 79)⟩,⟨Z1432,Z4989,Z1432,Z1432⟩,⟨(R u113 Z2525 113),(R Z5737 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3233 63),Z6902,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,Z7047,(R u1 Z41 1)⟩,⟨Z876,Z4374,(R Z7760 u108 108),Z876⟩,⟨Z1811,(R (R Z5194 u84 84) u86 86),Z1811,Z1811⟩,⟨(R u113 Z2745 113),Z6175,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z267,Z3654,Z7172,Z267⟩,⟨(R u88 Z1159 88),(R (R Z4734 u72 72) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2102,(R Z5312 u84 84),Z2102,Z2102⟩,⟨(R u113 Z2940 113),Z6719,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z509 u106 106),Z3842,Z7304,(R Z509 u106 106)⟩,⟨Z1341,(R Z4903 u72 72),Z1341,Z1341⟩,⟨Z2316,(R Z5533 u102 102),Z2316,Z2316⟩,⟨Z3110,Z6839,Z3110,Z3110⟩⟩,⟨⟨(R Z696 u30 30),Z4138,Z7599,(R Z696 u30 30)⟩,⟨(R u94 Z1480 94),(R Z5039 u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2542 49),(R Z5802 u102 102),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3254 127),Z6934,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z88,Z3519,Z7081,Z88⟩,⟨Z940,Z4482,(R Z7789 u108 108),Z940⟩,⟨(R (R u36 Z1840 36) u40 40),(R Z5220 u84 84),(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6311,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3682,Z7193,(R u79 Z340 79)⟩,⟨Z1238,(R (R Z4770 u72 72) u84 84),Z1238,Z1238⟩,⟨Z2138,(R Z5341 u86 86),Z2138,Z2138⟩,⟨Z2984,Z6739,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z557 79),Z3876,Z7367,(R u79 Z557 79)⟩,⟨Z1390,(R (R Z4928 u84 84) u102 102),Z1390,Z1390⟩,⟨Z2348,Z5575,Z2348,Z2348⟩,⟨(R u127 Z3153 127),Z6860,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4206 u84 84),Z7631,(R u94 Z716 94)⟩,⟨(R u94 Z1542 94),(R Z5072 u84 84),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2574 113),(R Z5844 u106 106),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3294 127),Z6974,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3572,Z7115,(R u36 Z148 36)⟩,⟨Z986,(R Z4592 u102 102),Z7813,Z986⟩,⟨(R Z1920 u102 102),(R Z5245 u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2852 127),Z6559,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3722,Z7230,(R u1 Z426 1)⟩,⟨Z1287,(R (R Z4796 u72 72) u86 86),Z1287,Z1287⟩,⟨Z2154,(R (R Z5390 u86 86) u106 106),Z2154,Z2154⟩,⟨(R Z3016 u106 106),(R Z6759 u108 108),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z599,(R Z3994 u72 72),Z7431,Z599⟩,⟨Z1407,(R Z4951 u86 86),Z1407,Z1407⟩,⟨(R u112 Z2390 112),(R Z5654 u102 102),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3208,Z6883,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z743 79),(R Z4272 u86 86),Z7666,(R u79 Z743 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5095 u106 106),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2634 113),(R Z6011 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3326,(R Z7004 u108 108),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3436,Z7031,(R u65 Z28 65)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4328,Z7742,(R u112 (R u79 Z794 79) 112)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5162 u102 102),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u49 Z2701 49),Z6103,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3632,(R Z7158 u108 108),(R u65 Z227 65)⟩,⟨Z1083,(R Z4668 u106 106),Z1083,Z1083⟩,⟨(R Z2002 u40 40),(R Z5290 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u88 Z2900 88),(R Z6679 u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z484,Z3810,Z7271,Z484⟩,⟨Z1322,(R (R (R Z4869 u72 72) u102 102) u106 106),Z1322,Z1322⟩,⟨Z2245,(R Z5481 u106 106),Z2245,Z2245⟩,⟨Z3087,Z6810,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z658 79),(R Z4095 u106 106),Z7575,(R u79 Z658 79)⟩,⟨(R Z1441 u84 84),(R Z5005 u106 106),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u113 Z2529 113),Z5750,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3238 63),Z6908,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3493,Z7052,(R u1 Z45 1)⟩,⟨Z887,(R Z4396 u106 106),Z7764,Z887⟩,⟨(R Z1815 u100 100),(R (R (R Z5199 u84 84) u86 86) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2767,Z6211,Z2767,Z2767⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3661,Z7178,(R (R Z295 u72 72) u102 102)⟩,⟨Z1171,(R Z4740 u72 72),Z1171,Z1171⟩,⟨Z2108,(R (R Z5320 u86 86) u106 106),Z2108,Z2108⟩,⟨(R u113 Z2952 113),Z6725,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3854,Z7331,(R u15 Z518 15)⟩,⟨Z1364,Z4907,Z1364,Z1364⟩,⟨Z2327,Z5537,Z2327,Z2327⟩,⟨Z3119,Z6844,Z3119,Z3119⟩⟩,⟨⟨Z704,(R Z4154 u102 102),(R Z7607 u108 108),Z704⟩,⟨Z1490,Z5045,Z1490,Z1490⟩,⟨(R u49 Z2546 49),(R Z5808 u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3261 127),(R Z6941 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3528,Z7099,(R u1 Z102 1)⟩,⟨(R Z965 u84 84),Z4504,Z7794,(R Z965 u84 84)⟩,⟨Z1873,(R (R Z5226 u84 84) u102 102),Z1873,Z1873⟩,⟨(R u63 Z2811 63),Z6435,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3697,Z7201,(R u79 Z346 79)⟩,⟨Z1247,(R (R (R Z4777 u72 72) u84 84) u106 106),Z1247,Z1247⟩,⟨Z2142,(R Z5350 u86 86),Z2142,Z2142⟩,⟨Z2989,Z6744,Z2989,Z2989⟩⟩,⟨⟨Z579,Z3880,Z7385,Z579⟩,⟨Z1395,(R Z4936 u84 84),Z1395,Z1395⟩,⟨Z2356,Z5585,Z2356,Z2356⟩,⟨(R u127 Z3165 127),Z6871,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4220 u84 84) u102 102),Z7646,(R u15 Z727 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5076 u86 86),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2593,Z5872,Z2593,Z2593⟩,⟨(R u127 (R u112 Z3298 112) 127),Z6980,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3578,Z7129,(R u36 Z160 36)⟩,⟨Z1023,(R Z4604 u102 102),(R Z7834 u108 108),Z1023⟩,⟨Z1930,(R Z5255 u84 84),Z1930,Z1930⟩,⟨Z2870,Z6579,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z441 65),Z3735,Z7237,(R u65 Z441 65)⟩,⟨Z1292,(R (R Z4806 u72 72) u106 106),Z1292,Z1292⟩,⟨Z2162,(R (R Z5401 u86 86) u106 106),Z2162,Z2162⟩,⟨(R u63 Z3025 63),Z6763,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z608,(R (R Z4014 u72 72) u102 102),(R Z7448 u108 108),Z608⟩,⟨Z1411,Z4966,Z1411,Z1411⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5690 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3213 94),Z6888,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4284 u86 86),(R Z7678 u108 108),(R u79 Z748 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5112,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u36 Z2653 36),Z6027,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3375,Z7008,Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35015 ok35015)
