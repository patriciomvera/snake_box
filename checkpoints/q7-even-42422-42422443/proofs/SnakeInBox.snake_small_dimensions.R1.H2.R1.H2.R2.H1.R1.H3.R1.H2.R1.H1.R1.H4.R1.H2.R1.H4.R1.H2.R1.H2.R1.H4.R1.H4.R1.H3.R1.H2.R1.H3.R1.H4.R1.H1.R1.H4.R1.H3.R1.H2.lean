import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s21357 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102260219002896) (lf 90117) (lf 90117)) (node (lf 12550856883) (lf 105560633049152) (lf 12550856883) (lf 12550856883)) (node (lf 16577781959) (lf 7231889370199221420052) (lf 16577781959) (lf 16577781959)) (lf 3391803)) (node (node (lf 1140973575) (lf 864774696573861912) (lf 1140973575) (lf 1140973575)) (node (lf 139101174472891) (lf 909804096918732812) (lf 139101174472891) (lf 139101174472891)) (node (lf 2007157) (lf 882798990016839722) (lf 2007157) (lf 2007157)) (lf 3309933)) (node (node (lf 31337759301641) (lf 85769423798300) (lf 31337759301641) (lf 31337759301641)) (node (lf 15772377291) (lf 134148204068959) (lf 15772377291) (lf 15772377291)) (node (lf 2072701) (lf 14496366648) (lf 2072701) (lf 2072701)) (lf 1116999920173121560)) (node (node (lf 778267) (lf 837765193034842158) (lf 778267) (lf 778267)) (node (lf 51133398212635) (lf 118760409694216) (lf 51133398212635) (lf 51133398212635)) (node (lf 3318163) (lf 1098989367538286666) (lf 3318163) (lf 3318163)) (lf 138551552344136))) (node (node (node (lf 1409392645) (lf 138546787237904) (lf 1409392645) (lf 1409392645)) (node (lf 2007189) (lf 136347495546952) (lf 2007189) (lf 2007189)) (node (lf 15906726059) (lf 972885281584218132) (lf 15906726059) (lf 15906726059)) (lf 3260741)) (node (node (lf 1204243) (lf 1116976278525345816) (lf 1204243) (lf 1204243)) (node (lf 1564847) (lf 1062930883168428052) (lf 1564847) (lf 1564847)) (node (lf 8121147479) (lf 846774590507515954) (lf 8121147479) (lf 8121147479)) (lf 3424633)) (node (node (lf 3959644179) (lf 1135002771930857516) (lf 3959644179) (lf 3959644179)) (node (lf 43435743043599) (lf 891794094777597960) (lf 43435743043599) (lf 43435743043599)) (node (lf 139105067180221) (lf 972886383780216892) (lf 139105067180221) (lf 139105067180221)) (lf 95662008287276)) (node (node (lf 4362346513) (lf 1116988373153251374) (lf 4362346513) (lf 4362346513)) (node (lf 1567320846287716436) (lf 1098993765584617480) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3490065) (lf 1099008059235991656) (lf 3490065) (lf 3490065)) (lf 119859854573658))) (node (node (node (lf 9740205138888510980100) (lf 702645110390882328) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 66524816023607) (lf 138546787287118) (lf 66524816023607) (lf 66524816023607)) (node (lf 7449960527) (lf 9003001981259928535060) (lf 7449960527) (lf 7449960527)) (lf 3457359)) (node (node (lf 46731190509587) (lf 6862972507520915324956) (lf 46731190509587) (lf 46731190509587)) (node (lf 1728707) (lf 909830485197799484) (lf 1728707) (lf 1728707)) (node (lf 66528440393785) (lf 891810589734125618) (lf 66528440393785) (lf 66528440393785)) (lf 3441023)) (node (node (lf 33537050976269) (lf 105557948629036) (lf 33537050976269) (lf 33537050976269)) (node (lf 64327672045651) (lf 891806189405683720) (lf 64327672045651) (lf 64327672045651)) (node (lf 974959) (lf 891820485338775620) (lf 974959) (lf 974959)) (lf 878304194132918326)) (node (node (lf 58827026571307) (lf 100061195862070) (lf 58827026571307) (lf 58827026571307)) (node (lf 778319) (lf 6567806579146423091212) (lf 778319) (lf 778319)) (lf 3490077) (lf 1134990677302771728))) (node (node (node (lf 13624369291) (lf 783709903683698712) (lf 13624369291) (lf 13624369291)) (node (lf 9224227824150620029082) (lf 97862910623752) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7986913395) (lf 990895278289027110) (lf 7986913395) (lf 7986913395)) (lf 3244381)) (node (node (lf 5838675991) (lf 7896044218846057807900) (lf 5838675991) (lf 5838675991)) (node (lf 126458200121538) (lf 945866978798223434) (lf 126458200121538) (lf 126458200121538)) (node (lf 2056315) (lf 945863679390810168) (lf 2056315) (lf 2056315)) (lf 13087146000)) (node (node (lf 103914654638221) (lf 138546787237932) (lf 103914654638221) (lf 103914654638221)) (node (lf 135804250415303) (lf 115454224302088) (lf 135804250415303) (lf 135804250415303)) (node (lf 8658034753) (lf 972888583474593862) (lf 8658034753) (lf 8658034753)) (lf 1135014320964337722)) (node (node (lf 1351139265865949226) (lf 9298023806540972556346) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1925315) (lf 846753702739410956) (lf 1925315) (lf 1925315)) (lf 3375405) (lf 138546786959376)))) (node (node (node (node (lf 155659) (lf 105557948629008) (lf 155659) (lf 155659)) (node (lf 16308986035) (lf 1116998268757852224) (lf 16308986035) (lf 16308986035)) (node (lf 66528037642313) (lf 909808493555810324) (lf 66528037642313) (lf 66528037642313)) (lf 3522875)) (node (node (lf 5301723143) (lf 9298023787849274884120) (lf 5301723143) (lf 5301723143)) (node (lf 12953559197) (lf 76972794044428) (lf 12953559197) (lf 12953559197)) (node (lf 68727597867093) (lf 93465468141610) (lf 68727597867093) (lf 68727597867093)) (lf 3408241)) (node (node (lf 10330428900450345598984) (lf 1134992876326518812) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1810635) (lf 765688905285599240) (lf 1810635) (lf 1810635)) (node (lf 68727329366109) (lf 1062970465587003448) (lf 68727329366109) (lf 68727329366109)) (lf 878301993364799516)) (node (node (lf 1319063) (lf 9150422825756193669166) (lf 1319063) (lf 1319063)) (node (lf 138003407855771) (lf 1098986069003108360) (lf 138003407855771) (lf 138003407855771)) (node (lf 3211529) (lf 990907373722501202) (lf 3211529) (lf 3211529)) (lf 13087146062))) (node (node (node (lf 2617319431) (lf 1117010363385823248) (lf 2617319431) (lf 2617319431)) (node (lf 31339772796951) (lf 138546787287112) (lf 31339772796951) (lf 31339772796951)) (node (lf 15772246187) (lf 7748524305053594992660) (lf 15772246187) (lf 15772246187)) (lf 3211591)) (node (node (lf 5570207763) (lf 1116976278525575192) (lf 5570207763) (lf 5570207763)) (node (lf 96718788228421268288241696) (lf 93462716678186) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986667575) (lf 990889780730855474) (lf 7986667575) (lf 7986667575)) (lf 3187075)) (node (node (lf 12550643867) (lf 100061195714604) (lf 12550643867) (lf 12550643867)) (node (lf 1728595) (lf 81370839941128) (lf 1728595) (lf 1728595)) (node (lf 9445872513900345131228) (lf 909830485801779260) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 107215269134380)) (node (node (lf 12953329817) (lf 9298276001523035996206) (lf 12953329817) (lf 12953329817)) (node (lf 1567320846287667228) (lf 134154915053576) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 3293461) (lf 138551552344176))) (node (node (node (lf 5033271307) (lf 783709901133545496) (lf 5033271307) (lf 5033271307)) (node (lf 33539064487979) (lf 1135043453861691470) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040943791) (lf 882798990016725030) (lf 16040943791) (lf 16040943791)) (lf 3227987)) (node (node (lf 10182981046451145187346) (lf 783712104586002460) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11953940559313576148996) (lf 1062952873400983612) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13872528070710259515448) (lf 1062947375842918450) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 107212584452112)) (node (node (lf 85835946946058649289785356) (lf 105560632983596) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 64327135158293) (lf 97860293378056) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105583) (lf 8117513256112264724548) (lf 2105583) (lf 2105583)) (lf 107214598209590)) (node (node (lf 102816082649227) (lf 1135007169977581622) (lf 102816082649227) (lf 102816082649227)) (node (lf 140752254075040) (lf 846753699786588172) (lf 140752254075040) (lf 140752254075040)) (lf 3440927) (lf 85767544340496))) (node (node (node (lf 15944059559947) (lf 819738699897421848) (lf 15944059559947) (lf 15944059559947)) (node (lf 35738222026797) (lf 111057050353672) (lf 35738222026797) (lf 35738222026797)) (node (lf 8255332403) (lf 107759119400998) (lf 8255332403) (lf 8255332403)) (lf 3514795)) (node (node (lf 10268893331) (lf 864776895194464284) (lf 10268893331) (lf 10268893331)) (node (lf 57729259987013) (lf 1062960569982378058) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255332443) (lf 1062957271447273528) (lf 8255332443) (lf 8255332443)) (lf 83567380365336)) (node (node (lf 6936696433977169445004) (lf 136347495596076) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 972895731106496662) (lf 129749620293640) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17249050817) (lf 945864780378947654) (lf 17249050817) (lf 17249050817)) (lf 963877535526600768)) (node (node (lf 61026049777679) (lf 1135009369000837178) (lf 61026049777679) (lf 61026049777679)) (node (lf 7852597349) (lf 882782499758440460) (lf 7852597349) (lf 7852597349)) (lf 3440943) (lf 95662746484752)))) (node (node (node (node (lf 1597575) (lf 1135012667535654928) (lf 1597575) (lf 1597575)) (node (lf 12685041813) (lf 1135012667535818816) (lf 12685041813) (lf 12685041813)) (node (lf 1925227) (lf 1098959680723943444) (lf 1925227) (lf 1925227)) (lf 3440961)) (node (node (lf 95667109314694) (lf 83570400493592) (lf 95667109314694) (lf 95667109314694)) (node (lf 1135012671898730652) (lf 81368088772628) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13724936103172250566740) (lf 846770195413827626) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3506545)) (node (node (lf 972865490711134356) (lf 819750793317302316) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1810629) (lf 882782497342062600) (lf 1810629) (lf 1810629)) (node (lf 114852675792889672658419804) (lf 1099008059235991608) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 107212853329948)) (node (node (lf 1564827) (lf 95663149350958) (lf 1564827) (lf 1564827)) (node (lf 1126020867820241050) (lf 990900775847247880) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3244301) (lf 120960775422044) (lf 3244301) (lf 3244301)) (lf 119859854393428))) (node (node (node (lf 13355835527) (lf 138546787516432) (lf 13355835527) (lf 13355835527)) (node (lf 65424633258023) (lf 119854284357704) (lf 65424633258023) (lf 65424633258023)) (node (lf 68727060930605) (lf 8117513229723985657876) (lf 68727060930605) (lf 68727060930605)) (lf 3162443)) (node (node (lf 10403094675) (lf 819740897712635932) (lf 10403094675) (lf 10403094675)) (node (lf 1153027620231151776) (lf 97860763189298) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16712130743) (lf 7231970451485188653106) (lf 16712130743) (lf 16712130743)) (lf 3416479)) (node (node (lf 12550627467) (lf 1135007169977434156) (lf 12550627467) (lf 12550627467)) (node (lf 102157552558725185994768402) (lf 3758407688) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9335178535360133824700) (lf 990895279094595644) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 119859854393388)) (node (node (lf 352291) (lf 9150422830154240180278) (lf 352291) (lf 352291)) (node (lf 16980353243) (lf 134148204068872) (lf 16980353243) (lf 16980353243)) (lf 3424537) (lf 819738698689216528))) (node (node (node (lf 5033517067) (lf 83567715909656) (lf 5033517067) (lf 5033517067)) (node (lf 94905178124558541550665754) (lf 136347495825492) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70926084186217) (lf 103358120001574) (lf 70926084186217) (lf 70926084186217)) (lf 3424599)) (node (node (lf 86321931657363) (lf 819740898920677404) (lf 86321931657363) (lf 86321931657363)) (node (lf 1630279) (lf 118760409915460) (lf 1630279) (lf 1630279)) (node (lf 136905775554777) (lf 945859281344233528) (lf 136905775554777) (lf 136905775554777)) (lf 107214597963792)) (node (node (lf 85837127663781805736230924) (lf 5637734444) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 64327135043605) (lf 118759201587208) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056383) (lf 118760409989188) (lf 2056383) (lf 2056383)) (lf 1116999922186387510)) (node (node (lf 128655344124075) (lf 1116992771199762486) (lf 128655344124075) (lf 128655344124075)) (node (lf 942183) (lf 945832893065134092) (lf 942183) (lf 942183)) (lf 3162407) (lf 100059182366736))) (node (node (node (lf 24740957921293) (lf 9297978751853001097240) (lf 24740957921293) (lf 24740957921293)) (node (lf 68723570860077) (lf 134148203995144) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443662547) (lf 1062970465587003430) (lf 16443662547) (lf 16443662547)) (lf 3309923)) (node (node (lf 12282159251) (lf 9150449837458353291292) (lf 12282159251) (lf 12282159251)) (node (lf 1477220814650114056) (lf 120960775348316) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16980599003) (lf 118760812396600) (lf 16980599003) (lf 16980599003)) (lf 878304192119652376)) (node (node (lf 8117414155484147122316) (lf 1135024762163740716) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16711885015) (lf 909830483788398600) (lf 16711885015) (lf 16711885015)) (node (lf 3162371) (lf 1098997069622706246) (lf 3162371) (lf 3162371)) (lf 13086867528)) (node (node (lf 11745452175) (lf 1135009369000935482) (lf 11745452175) (lf 11745452175)) (node (lf 7852564549) (lf 1098997065730392076) (lf 7852564549) (lf 7852564549)) (lf 3162419) (lf 1116988373152940048)))) (node (node (node (node (lf 106662426919046) (lf 136347495497744) (lf 106662426919046) (lf 106662426919046)) (node (lf 16443138197) (lf 9298276011418640646208) (lf 16443138197) (lf 16443138197)) (node (lf 8255266891) (lf 846758100785922068) (lf 8255266891) (lf 8255266891)) (lf 3547567)) (node (node (lf 1224988445433233416) (lf 981868287690915864) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 516143) (lf 945837291984273428) (lf 516143) (lf 516143)) (node (lf 16980582645) (lf 891806191687614506) (lf 16980582645) (lf 16980582645)) (lf 3309941)) (node (node (lf 1269787) (lf 963865983540641836) (lf 1269787) (lf 1269787)) (node (lf 1810573) (lf 76972793364488) (lf 1810573) (lf 1810573)) (node (lf 114852565098911132447113276) (lf 8117450201319434911804) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 107212853608476)) (node (node (lf 2214830097) (lf 95665028448302) (lf 2214830097) (lf 2214830097)) (node (lf 68725718605909) (lf 118761349333000) (lf 68725718605909) (lf 68725718605909)) (node (lf 3375377) (lf 1099008065946943596) (lf 3375377) (lf 3375377)) (lf 981902379597906006))) (node (node (node (lf 40133315338247) (lf 6715317487938654404632) (lf 40133315338247) (lf 40133315338247)) (node (lf 135252682399922) (lf 1135043453861691464) (lf 135252682399922) (lf 135252682399922)) (node (lf 16980484331) (lf 118757188763668) (lf 16980484331) (lf 16980484331)) (lf 3293515)) (node (node (lf 14161436819) (lf 85767544471580) (lf 14161436819) (lf 14161436819)) (node (lf 680003) (lf 14496030776) (lf 680003) (lf 680003)) (node (lf 16577781943) (lf 7305793456577180106802) (lf 16577781943) (lf 16577781943)) (lf 3539325)) (node (node (lf 1286173) (lf 102260219002924) (lf 1286173) (lf 1286173)) (node (lf 1089988771729391762) (lf 801734195516096520) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1056879) (lf 7453376426261984362564) (lf 1056879) (lf 1056879)) (lf 878301994572759086)) (node (node (lf 10847144912192639614982) (lf 864791191529979958) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16980353181) (lf 972858892767887372) (lf 16980353181) (lf 16980353181)) (lf 3375389) (lf 83568521052176))) (node (node (node (lf 13624254603) (lf 1134990677302935576) (lf 13624254603) (lf 13624254603)) (node (lf 138001394393259) (lf 1135043453861691504) (lf 138001394393259) (lf 138001394393259)) (node (lf 1657395039200723052) (lf 120952453529638) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3440987)) (node (node (lf 85772108734610) (lf 7084387479601361141788) (lf 85772108734610) (lf 85772108734610)) (node (lf 98531217785703672605851654) (lf 1098986069003329604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1153058410315284696) (lf 1062952873400696888) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 13086867472)) (node (node (lf 103914386186381) (lf 138546787188780) (lf 103914386186381) (lf 103914386186381)) (node (lf 12618104422856248573974) (lf 103358120001544) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8658067577) (lf 9003002007648207601732) (lf 8658067577) (lf 8658067577)) (lf 107214866645050)) (node (node (lf 33538124898317) (lf 864793387868880954) (lf 33538124898317) (lf 33538124898317)) (node (lf 1925351) (lf 1062926485121597452) (lf 1925351) (lf 1925351)) (lf 3309863) (lf 5637505040))) (node (node (node (lf 10537246859) (lf 837753101091291160) (lf 10537246859) (lf 10537246859)) (node (lf 68723839311901) (lf 76970042261516) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846315731) (lf 801734195918815274) (lf 16846315731) (lf 16846315731)) (lf 3309929)) (node (node (lf 14429905047) (lf 1116978477548503068) (lf 14429905047) (lf 14429905047)) (node (lf 12175256455500754599946) (lf 1062970465587028060) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250203) (lf 990907372917112888) (lf 16846250203) (lf 16846250203)) (lf 107212584943640)) (node (node (lf 270351) (lf 1135043453861691436) (lf 270351) (lf 270351)) (node (lf 136354006220952) (lf 103361072824328) (lf 136354006220952) (lf 136354006220952)) (node (lf 3227907) (lf 1098987168515031110) (lf 3227907) (lf 3227907)) (lf 13087146056)) (node (node (lf 1573038) (lf 105558351347776) (lf 1573038) (lf 1573038)) (node (lf 7047274535) (lf 846758097832951828) (lf 7047274535) (lf 7047274535)) (lf 3326259) (lf 100061195714576))))) (node (node (node (node (node (lf 155653) (lf 102262098051088) (lf 155653) (lf 155653)) (node (lf 12282388627) (lf 1116998268757803072) (lf 12282388627) (lf 12282388627)) (node (lf 135255904018630) (lf 972870987932844052) (lf 135255904018630) (lf 135255904018630)) (lf 3440955)) (node (node (lf 3154255887) (lf 864774696976515096) (lf 3154255887) (lf 3154255887)) (node (lf 12685107357) (lf 945832893937762316) (lf 12685107357) (lf 12685107357)) (node (lf 68727597867123) (lf 909820588183715882) (lf 68727597867123) (lf 68727597867123)) (lf 3211631)) (node (node (lf 31337759285257) (lf 1116978477548552220) (lf 31337759285257) (lf 31337759285257)) (node (lf 14698504331) (lf 1099008059235991647) (lf 14698504331) (lf 14698504331)) (node (lf 68727732084845) (lf 129756868476984) (lf 68727732084845) (lf 68727732084845)) (lf 1135014318682636312)) (node (node (lf 188431) (lf 837765193437495342) (lf 188431) (lf 188431)) (node (lf 104576584825608357357961242) (lf 990899676335603720) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326211) (lf 990910679370924114) (lf 3326211) (lf 3326211)) (lf 13086916686))) (node (node (node (lf 4630618117) (lf 7516880912) (lf 4630618117) (lf 4630618117)) (node (lf 134153036513428) (lf 138546787237960) (lf 134153036513428) (lf 134153036513428)) (node (lf 16040943787) (lf 8117450179329202356244) (lf 16040943787) (lf 16040943787)) (lf 3293509)) (node (node (lf 1543675923) (lf 1134990677303263256) (lf 1543675923) (lf 1543675923)) (node (lf 1581121) (lf 107758515421222) (lf 1581121) (lf 1581121)) (node (lf 8121147447) (lf 882803388063350834) (lf 8121147447) (lf 8121147447)) (lf 3449251)) (node (node (lf 6107389979) (lf 864791188308672556) (lf 6107389979) (lf 6107389979)) (node (lf 12322848423038629232654) (lf 945837291111350280) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 141304224719085) (lf 8117459208518689669180) (lf 141304224719085) (lf 141304224719085)) (lf 107214061027372)) (node (node (lf 10805813401) (lf 1135002771931168814) (lf 10805813401) (lf 10805813401)) (node (lf 1567303803656110108) (lf 120960775323656) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3522833) (lf 1117012567442522202))) (node (node (node (lf 9740205143286557491204) (lf 702645112269930520) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 66524279136281) (lf 981902372551442510) (lf 66524279136281) (lf 66524279136281)) (node (lf 7449927759) (lf 1062930883168501780) (lf 7449927759) (lf 7449927759)) (lf 3490127)) (node (node (lf 46731190542357) (lf 783712101901647900) (lf 46731190542357) (lf 46731190542357)) (node (lf 1613893) (lf 118759873044540) (lf 1613893) (lf 1613893)) (node (lf 70926621122617) (lf 945853785262669874) (lf 70926621122617) (lf 70926621122617)) (lf 3473791)) (node (node (lf 51129237020685) (lf 105558351282220) (lf 51129237020685) (lf 51129237020685)) (node (lf 51132995624981) (lf 118758664650760) (lf 51132995624981) (lf 51132995624981)) (node (lf 115457138689183988937637950) (lf 8707755023276515573828) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 878307492667850806)) (node (node (lf 58827831894059) (lf 963870381587365942) (lf 58827831894059) (lf 58827831894059)) (node (lf 1810649) (lf 765688906225369100) (lf 1810649) (lf 1810649)) (lf 3522845) (lf 85764859985936))) (node (node (node (lf 13624500363) (lf 783709905562746904) (lf 13624500363) (lf 13624500363)) (node (lf 9224227824150619963546) (lf 4228317192) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852679251) (lf 103361072824358) (lf 7852679251) (lf 7852679251)) (lf 3277149)) (node (node (lf 3691175955) (lf 837755300114546716) (lf 3691175955) (lf 3691175955)) (node (lf 117661100425350) (lf 118760812568650) (lf 117661100425350) (lf 117661100425350)) (node (lf 8389615731) (lf 118760409694264) (lf 8389615731) (lf 8389615731)) (lf 136352529055760)) (node (node (lf 103914386137229) (lf 117653516222508) (lf 103914386137229) (lf 103914386137229)) (node (lf 119311441649815) (lf 14495973384) (lf 119311441649815) (lf 119311441649815)) (node (lf 8657969217) (lf 909835983359918150) (lf 8657969217) (lf 8657969217)) (lf 105557948629027)) (node (node (lf 11068532865973856059404) (lf 102260219117626) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1990851) (lf 7305793435686459179020) (lf 1990851) (lf 1990851)) (lf 3391789) (lf 819750793317302288)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105558753935376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 133603213598867) (lf 963875879145603136) (lf 133603213598867) (lf 133603213598867)) (node (lf 13282196226605860044900) (lf 990873288056438804) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3350935)) (node (node (lf 5301985295) (lf 83568118792216) (lf 5301985295) (lf 5301985295)) (node (lf 16980123837) (lf 1062926485121916940) (lf 16980123837) (lf 16980123837)) (node (lf 13724936103172250681428) (lf 1062942977796014122) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3441009)) (node (node (lf 119307280507029) (lf 1116978477548830748) (lf 119307280507029) (lf 119307280507029)) (node (lf 1941707) (lf 801717702841434120) (lf 1941707) (lf 1941707)) (node (lf 68727329366077) (lf 1098999263142838328) (lf 68727329366077) (lf 68727329366077)) (lf 878304192388087836)) (node (node (lf 1319055) (lf 9297996778346138517550) (lf 1319055) (lf 1319055)) (node (lf 138003407790235) (lf 909835981346619400) (lf 138003407790235) (lf 138003407790235)) (node (lf 3293449) (lf 9003002015344788996178) (lf 3293449) (lf 3293449)) (lf 136352529055822))) (node (node (node (lf 4764803079) (lf 1135024762163740688) (lf 4764803079) (lf 4764803079)) (node (lf 65424767508531) (lf 117655261069384) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224444023324234301610) (lf 8117459186528457113620) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293511)) (node (node (lf 3422773267) (lf 1134990677303492632) (lf 3422773267) (lf 3422773267)) (node (lf 11806492703664705601568) (lf 882798991828877354) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16712130803) (lf 97863514652722) (lf 16712130803) (lf 16712130803)) (lf 3219847)) (node (node (lf 14698127515) (lf 963870381587218476) (lf 14698127515) (lf 14698127515)) (node (lf 50033618231379) (lf 1062930883167813640) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445872513900345131196) (lf 945859282820808764) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 13086818348)) (node (node (lf 1319065) (lf 7084387493895012302902) (lf 1319065) (lf 1319065)) (node (lf 1810651) (lf 120953259130888) (lf 1810651) (lf 1810651)) (lf 3326229) (lf 1135043458626453624))) (node (node (node (lf 2885804043) (lf 819738698689380376) (lf 2885804043) (lf 2885804043)) (node (lf 33539064487963) (lf 117655261069396) (lf 33539064487963) (lf 33539064487963)) (node (lf 16040911023) (lf 891806189405683750) (lf 16040911023) (lf 16040911023)) (lf 3277139)) (node (node (lf 10182981044251920580612) (lf 9150368772665060474908) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 97926681115941660810297348) (lf 891820484734795844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13872496543863466164280) (lf 1098976173398753330) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 107212852920336)) (node (node (lf 85837127663781805736280084) (lf 1116998268757737516) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 64327672045637) (lf 846774590507466760) (lf 64327672045637) (lf 64327672045637)) (node (lf 2105535) (lf 945863680867319876) (lf 2105535) (lf 2105535)) (lf 963877534855512118)) (node (node (lf 129205167055019) (lf 100061195911222) (lf 129205167055019) (lf 129205167055019)) (node (lf 843877) (lf 882782497342423052) (lf 843877) (lf 843877)) (lf 3473695) (lf 85769423388688))) (node (node (node (lf 24740152582155) (lf 819738700300075032) (lf 24740152582155) (lf 24740152582155)) (node (lf 35738222026781) (lf 120952655151112) (lf 35738222026781) (lf 35738222026781)) (node (lf 7718199347) (lf 1062957271447273510) (lf 7718199347) (lf 7718199347)) (lf 3162467)) (node (node (lf 10268893319) (lf 864776895597117468) (lf 10268893319) (lf 10268893319)) (node (lf 40136939708425) (lf 1098989367538212938) (lf 40136939708425) (lf 40136939708425)) (node (lf 8255135803) (lf 1098986069003108408) (lf 8255135803) (lf 8255135803)) (lf 107212584615960)) (node (node (lf 8117288054694580748428) (lf 138546787287084) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1108004270019068054) (lf 134148203675656) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2105593) (lf 990910678565617734) (lf 2105593) (lf 2105593)) (lf 107215269527616)) (node (node (lf 11142328850567594852390) (lf 102260219166778) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7047258181) (lf 891789699013197836) (lf 7047258181) (lf 7047258181)) (lf 3457327) (lf 95663149137936)))) (node (node (node (node (lf 1204363) (lf 5235081232) (lf 1204363) (lf 1204363)) (node (lf 16443220147) (lf 9150548936441364922432) (lf 16443220147) (lf 16443220147)) (node (lf 7449976939) (lf 7231970434992514236436) (lf 7449976939) (lf 7449976939)) (lf 3473729)) (node (node (lf 9346855575561) (lf 1116976278525247512) (lf 9346855575561) (lf 9346855575561)) (node (lf 532543) (lf 882786897200971796) (lf 532543) (lf 532543)) (node (lf 139104933028083) (lf 7305793452179133595690) (lf 139104933028083) (lf 139104933028083)) (lf 3539313)) (node (node (lf 118757524684948) (lf 837765192095219756) (lf 118757524684948) (lf 118757524684948)) (node (lf 1941701) (lf 891789696731021320) (lf 1941701) (lf 1941701)) (node (lf 114852675792889672658419772) (lf 7305793462074738245692) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 107212853379100)) (node (node (lf 1237135) (lf 1116988373153153070) (lf 1237135) (lf 1237135)) (node (lf 1126020867820175514) (lf 1062958370958917640) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3260685) (lf 1098999269853921372) (lf 3260685) (lf 3260685)) (lf 13087146068))) (node (node (node (lf 13355901063) (lf 1135043453861691408) (lf 13355901063) (lf 13355901063)) (node (lf 93696104730989123407855638) (lf 1117012562409111624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 13429788193594314408036) (lf 945837292588253204) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195211)) (node (node (lf 14161191059) (lf 864776894657429532) (lf 14161191059) (lf 14161191059)) (node (lf 565315) (lf 882803389875388466) (lf 565315) (lf 565315)) (node (lf 16577880279) (lf 972880885550907442) (lf 16577880279) (lf 16577880279)) (lf 3441021)) (node (node (lf 14698111115) (lf 864793387331960876) (lf 14698111115) (lf 14698111115)) (node (lf 102158438020455122562727954) (lf 103358119854088) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9445872510601273245884) (lf 9003002003250161090620) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 7516741676)) (node (node (lf 417827) (lf 864791188845625398) (lf 417827) (lf 417827)) (node (lf 139103053766813) (lf 1099008059235991560) (lf 139103053766813) (lf 139103053766813)) (lf 3473689) (lf 864774695634010128))) (node (node (node (lf 9597722763) (lf 83568521216024) (lf 9597722763) (lf 9597722763)) (node (lf 94905178124558541550600218) (lf 138546787516500) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13577380161132323242088) (lf 107756703383590) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3473751)) (node (node (lf 10268876947) (lf 819740899725983772) (lf 10268876947) (lf 10268876947)) (node (lf 47834058006599) (lf 990899676537126980) (lf 47834058006599) (lf 47834058006599)) (node (lf 141303956283609) (lf 118759872757816) (lf 141303956283609) (lf 141303956283609)) (lf 107214866432016)) (node (node (lf 86322065875085) (lf 117653516124204) (lf 86322065875085) (lf 86322065875085)) (node (lf 1761367) (lf 97863514603528) (lf 1761367) (lf 1761367)) (node (lf 2023663) (lf 1062968272469459012) (lf 2023663) (lf 2023663)) (lf 1135014320695902262)) (node (node (lf 128654538793098) (lf 1135007169977679926) (lf 128654538793098) (lf 128654538793098)) (node (lf 942187) (lf 118756651499532) (lf 942187) (lf 942187)) (lf 3211559) (lf 105557411594256))) (node (node (node (lf 9887580933094851559428) (lf 7084387477402337886232) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 68723570860061) (lf 666609717040283660) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443662515) (lf 1098999263142838310) (lf 16443662515) (lf 16443662515)) (lf 3342691)) (node (node (lf 14429642899) (lf 9298023790048298139676) (lf 14429642899) (lf 14429642899)) (node (lf 1477237857281687560) (lf 129756868477023) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16980598971) (lf 990902974870536248) (lf 16980598971) (lf 16980598971)) (lf 878307490654584856)) (node (node (lf 8117414157133615890572) (lf 119854284357676) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14564384921) (lf 945859281344233480) (lf 14564384921) (lf 14564384921)) (node (lf 3187075) (lf 990900776652734534) (lf 3187075) (lf 3187075)) (lf 13086916680)) (node (node (lf 16040452267) (lf 1116994970223247418) (lf 16040452267) (lf 16040452267)) (node (lf 7449944167) (lf 990868890815528972) (lf 7449944167) (lf 7449944167)) (lf 3195187) (lf 1135002771930857488)))) (node (node (node (node (lf 872488965) (lf 138546787188752) (lf 872488965) (lf 872488965)) (node (lf 1548437) (lf 5637783624) (lf 1548437) (lf 1548437)) (node (lf 7181262891) (lf 9002857866071852417044) (lf 7181262891) (lf 7181262891)) (lf 3178821)) (node (node (lf 1224996691971784716) (lf 83570400542744) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1581247) (lf 118757188689940) (lf 1581247) (lf 1581247)) (node (lf 138555110105330) (lf 118758665158698) (lf 138555110105330) (lf 138555110105330)) (lf 3342709)) (node (node (lf 1946378259) (lf 981880382318559276) (lf 1946378259) (lf 1946378259)) (node (lf 1941645) (lf 81367618715656) (lf 1941645) (lf 1941645)) (node (lf 114852675792886373586534460) (lf 882808888037507132) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 1116999920441557020)) (node (node (lf 4362346525) (lf 1116988373153202222) (lf 4362346525) (lf 4362346525)) (node (lf 51133398294557) (lf 990907372917112840) (lf 51133398294557) (lf 51133398294557)) (node (lf 3408145) (lf 1062970465587101788) (lf 3408145) (lf 3408145)) (lf 117660831318102))) (node (node (node (lf 13745036271621) (lf 6862891440528599253016) (lf 13745036271621) (lf 13745036271621)) (node (lf 1107989974220161174) (lf 119852807913550) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16913375466) (lf 1062968269248233492) (lf 16913375466) (lf 16913375466)) (lf 3342667)) (node (node (lf 7748434236364146507923) (lf 963856087935975452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1614019) (lf 120952655151160) (lf 1614019) (lf 1614019)) (node (lf 16577650871) (lf 882803390479368242) (lf 16577650871) (lf 16577650871)) (lf 3359103)) (node (node (lf 15944730714125) (lf 102262098051116) (lf 15944730714125) (lf 15944730714125)) (node (lf 1089990970752647314) (lf 93462246801416) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1056863) (lf 7748524331441874059332) (lf 1056863) (lf 1056863)) (lf 878304193596047406)) (node (node (lf 1400875) (lf 9150449851752004452406) (lf 1400875) (lf 1400875)) (node (lf 16980353181) (lf 765688905285812236) (lf 16980353181) (lf 16980353181)) (lf 3391773) (lf 963853888912556048))) (node (node (node (lf 11476787339) (lf 6862972505321892069400) (lf 11476787339) (lf 11476787339)) (node (lf 138001260044443) (lf 76972189384712) (lf 138001260044443) (lf 138001260044443)) (node (lf 1657395039200723048) (lf 129749620293670) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3490139)) (node (node (lf 1237015) (lf 837755297430192156) (lf 1237015) (lf 1237015)) (node (lf 98531217821732469624815622) (lf 909835982755938374) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905708437720) (lf 1098981670956531768) (lf 136905708437720) (lf 136905708437720)) (lf 13086916624)) (node (node (lf 88521223348365) (lf 5637783596) (lf 88521223348365) (lf 88521223348365)) (node (lf 119311441748167) (lf 107756703383560) (lf 119311441748167) (lf 119311441748167)) (node (lf 8658067569) (lf 1062957271447568452) (lf 8658067569) (lf 8658067569)) (lf 963877535123947578)) (node (node (lf 59927477723179) (lf 864793388271534138) (lf 59927477723179) (lf 59927477723179)) (node (lf 1990887) (lf 1098955282677432332) (lf 1990887) (lf 1990887)) (lf 3326247) (lf 117653515894800))) (node (node (node (lf 10470137994) (lf 9150422813661565763608) (lf 10470137994) (lf 10470137994)) (node (lf 68723570745373) (lf 846753702135431180) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846315699) (lf 7231925411090868355114) (lf 16846315699) (lf 16846315699)) (lf 3178861)) (node (node (lf 7896026202252887867526) (lf 1134992876326420508) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12175328513094792527882) (lf 1098999263142838335) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250171) (lf 115455700910136) (lf 16846250171) (lf 16846250171)) (lf 963877532842246168)) (node (node (lf 221207) (lf 819750795330633774) (lf 221207) (lf 221207)) (node (lf 1794139) (lf 1062952873400696840) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 118760812642378) (lf 3260675) (lf 3260675)) (lf 136352529055816)) (node (node (lf 1466419) (lf 105558754000960) (lf 1466419) (lf 1466419)) (node (lf 7986798631) (lf 1062930883167961108) (lf 7986798631) (lf 7986798631)) (lf 3424567) (lf 1116992771199516688))))) (node (node (node (node (node (lf 90119) (lf 1116994970222805008) (lf 90119) (lf 90119)) (node (lf 16308953267) (lf 1135012667535720512) (lf 16308953267) (lf 16308953267)) (node (lf 66528037642343) (lf 846758097833099284) (lf 66528037642343) (lf 66528037642343)) (lf 3473723)) (node (node (lf 5301739535) (lf 864774698855563288) (lf 5301739535) (lf 5301739535)) (node (lf 16980091067) (lf 118756651819020) (lf 16980091067) (lf 16980091067)) (node (lf 68727329415253) (lf 118758664765482) (lf 68727329415253) (lf 68727329415253)) (lf 3285391)) (node (node (lf 10330320810210796666888) (lf 85769423847452) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1053962173196812426) (lf 666609712007053320) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727732019293) (lf 134154915053624) (lf 68727732019293) (lf 68727732019293)) (lf 107212853051420)) (node (node (lf 86441664369572614215221262) (lf 7896044228741662457902) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 121510733439131) (lf 107759119400968) (lf 121510733439131) (lf 121510733439131)) (node (lf 3350935) (lf 118761349513298) (lf 3350935) (lf 3350935)) (lf 117660831105102))) (node (node (node (lf 4630683653) (lf 136347495596048) (lf 4630683653) (lf 4630683653)) (node (lf 1499191) (lf 7516880968) (lf 1499191) (lf 1499191)) (node (lf 16846250187) (lf 882786897804951572) (lf 16846250187) (lf 16846250187)) (lf 3342661)) (node (node (lf 1812111379) (lf 963853890657894424) (lf 1812111379) (lf 1812111379)) (node (lf 11806208975238779568160) (lf 120952655151142) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986896983) (lf 909824986230226994) (lf 7986896983) (lf 7986896983)) (lf 3506553)) (node (node (lf 10537361555) (lf 100060390408236) (lf 10537361555) (lf 10537361555)) (node (lf 12322920488879339945998) (lf 118757188075528) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104664527037) (lf 891816087292264508) (lf 139104664527037) (lf 139104664527037)) (lf 107214597963820)) (node (node (lf 12953329821) (lf 1116988373153480750) (lf 12953329821) (lf 12953329821)) (node (lf 1567320846287716380) (lf 14496366600) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3178773) (lf 1135026965952036954))) (node (node (node (lf 1138699) (lf 9150287705672744402968) (lf 1138699) (lf 1138699)) (node (lf 66524816023577) (lf 1135026961187029070) (lf 66524816023577) (lf 66524816023577)) (node (lf 7449731119) (lf 1098959680724336660) (lf 7449731119) (lf 7449731119)) (lf 3539279)) (node (node (lf 46731190509573) (lf 783712102304301084) (lf 46731190509573) (lf 46731190509573)) (node (lf 11953940565910847266882) (lf 103361072848956) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 66528306077753) (lf 990889781536456754) (lf 66528306077753) (lf 66528306077753)) (lf 3506559)) (node (node (lf 51131384569877) (lf 105558753935404) (lf 51131384569877) (lf 51131384569877)) (node (lf 64327135158341) (lf 93465468026888) (lf 64327135158341) (lf 64327135158341)) (node (lf 2105595) (lf 9002902928456405270596) (lf 2105595) (lf 2105595)) (lf 107214598111286)) (node (node (lf 90068884478223274941366282) (lf 100063074910262) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 2105561) (lf 765688909446594572) (lf 2105561) (lf 2105561)) (lf 3359007) (lf 837755296490422288))) (node (node (node (lf 7453250302387237781643) (lf 9297942723055982067736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9224227823600260169882) (lf 103360468844552) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852679219) (lf 1062952873400696870) (lf 7852679219) (lf 7852679219)) (lf 3342685)) (node (node (lf 5838659603) (lf 9150422815860589019164) (lf 5838659603) (lf 5838659603)) (node (lf 126457193447558) (lf 990902975072010314) (lf 126457193447558) (lf 126457193447558)) (node (lf 8389615707) (lf 990899676335603768) (lf 8389615707) (lf 8389615707)) (lf 138551552344080)) (node (node (lf 121506572181645) (lf 119852807913516) (lf 121506572181645) (lf 121506572181645)) (node (lf 135804116066455) (lf 120952453529608) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249050873) (lf 972892981521170502) (lf 17249050873) (lf 17249050873)) (lf 107215269199936)) (node (node (lf 1351139265865949196) (lf 102262098165818) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 133056612319426) (lf 972885281047347212) (lf 133056612319426) (lf 133056612319426)) (lf 3359023) (lf 837765192095219728)))) (node (node (node (node (lf 1138823) (lf 105560632983568) (lf 1138823) (lf 1138823)) (node (lf 1089973376620322962) (lf 105560633147456) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 13282160193960349040712) (lf 81370840236052) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375425)) (node (node (lf 11745222795) (lf 83568521445400) (lf 11745222795) (lf 11745222795)) (node (lf 139101174472861) (lf 1098955282677751820) (lf 139101174472861) (lf 139101174472861)) (node (lf 13724918087124272316500) (lf 1098971775351849002) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3457393)) (node (node (lf 119307817394325) (lf 1134992876326748188) (lf 119307817394325) (lf 119307817394325)) (node (lf 1663117) (lf 76969572139016) (lf 1663117) (lf 1663117)) (node (lf 68727329235005) (lf 129749620686904) (lf 68727329235005) (lf 68727329235005)) (lf 878307490923020316)) (node (node (lf 1269911) (lf 864786791604420654) (lf 1269911) (lf 1269911)) (node (lf 1126020867820241098) (lf 945864778902454280) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3326217) (lf 1098993765584797778) (lf 3326217) (lf 3326217)) (lf 138551552344142))) (node (node (node (lf 2617368583) (lf 1117012562409111568) (lf 2617368583) (lf 2617368583)) (node (lf 65424767508503) (lf 1117010363385823304) (lf 65424767508503) (lf 65424767508503)) (node (lf 1941613) (lf 891794097059708948) (lf 1941613) (lf 1941613)) (lf 3375433)) (node (node (lf 5570453523) (lf 9298275989428408090648) (lf 5570453523) (lf 5570453523)) (node (lf 11806492703664705568800) (lf 990885382885965866) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712130791) (lf 1062947375842525234) (lf 16712130791) (lf 16712130791)) (lf 3375485)) (node (node (lf 12550627475) (lf 100063074762796) (lf 12550627475) (lf 12550627475)) (node (lf 63227757748243) (lf 1098959680723648520) (lf 63227757748243) (lf 63227757748243)) (node (lf 9445872513900345000124) (lf 118759873118268) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 13086916652)) (node (node (lf 1581217) (lf 837769591081353270) (lf 1581217) (lf 1581217)) (node (lf 16980353243) (lf 1098999263142838280) (lf 16980353243) (lf 16980353243)) (lf 3375385) (lf 702645106632753168))) (node (node (node (lf 2885902347) (lf 837753097467297816) (lf 2885902347) (lf 2885902347)) (node (lf 94902964506261946789871642) (lf 1117010363385823316) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 131407344877742) (lf 97860293378086) (lf 131407344877742) (lf 131407344877742)) (lf 3359063)) (node (node (lf 10182981046450943836164) (lf 9297942725255005323292) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11953940565910645915652) (lf 909834883244310596) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13872528070710259417144) (lf 882808885621522488) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 13086588944)) (node (node (lf 85837127663781805736280076) (lf 1135012667535654956) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 51132995510293) (lf 882803388063301640) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056439) (lf 9002956971651933814852) (lf 2056439) (lf 2056439)) (lf 981891933365026870)) (node (node (lf 129204361715851) (lf 1116992771199713334) (lf 129204361715851) (lf 129204361715851)) (node (lf 942181) (lf 891789696731381772) (lf 942181) (lf 942181)) (lf 3490079) (lf 1134992876326060048))) (node (node (node (lf 24740957888523) (lf 819738700702728216) (lf 24740957888523) (lf 24740957888523)) (node (lf 68723839311931) (lf 6980100104) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577896691) (lf 118760543928358) (lf 16577896691) (lf 16577896691)) (lf 3195235)) (node (node (lf 12282175639) (lf 864776895999770652) (lf 12282175639) (lf 12282175639)) (node (lf 57729259986953) (lf 990907373118521426) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980599027) (lf 945864778902454328) (lf 16980599027) (lf 16980599027)) (lf 878297595049787416)) (node (node (lf 8117414157133615939732) (lf 117655261069356) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1108004270018969750) (lf 882808885621522440) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17249018049) (lf 118760544206918) (lf 17249018049) (lf 17249018049)) (lf 1116999922857476160)) (node (node (lf 11142328850567594852366) (lf 102262098264122) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852630117) (lf 8117513225325939146764) (lf 7852630117) (lf 7852630117)) (lf 3506479) (lf 963865983540641808)))) (node (node (node (node (lf 1597579) (lf 5637734416) (lf 1597579) (lf 1597579)) (node (lf 1466517) (lf 9150566950839874437184) (lf 1466517) (lf 1466517)) (node (lf 7315742795) (lf 7748479269057321205780) (lf 7315742795) (lf 7315742795)) (lf 3506497)) (node (node (lf 18143082815497) (lf 1134990677303164952) (lf 18143082815497) (lf 18143082815497)) (node (lf 516155) (lf 891794096455729172) (lf 516155) (lf 516155)) (node (lf 16712114419) (lf 972885283060613162) (lf 16712114419) (lf 16712114419)) (lf 3178869)) (node (node (lf 118757994471574) (lf 95662343831596) (lf 118757994471574) (lf 118757994471574)) (node (lf 1613965) (lf 118756651139080) (lf 1613965) (lf 1613965)) (node (lf 114852675792889672658288700) (lf 7748515319844572790844) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 963877533110681628)) (node (node (lf 855771900466610318) (lf 1135002771931070510) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1126020317460381850) (lf 1098987168514752520) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293453) (lf 129756868477032) (lf 3293453) (lf 3293453)) (lf 136352529055828))) (node (node (node (lf 108861718642823) (lf 702645107706527768) (lf 108861718642823) (lf 108861718642823)) (node (lf 93696104730989123407757334) (lf 136347495825480) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 13429734148749317144620) (lf 9002956945263654748180) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3244363)) (node (node (lf 14161207443) (lf 85766739165212) (lf 14161207443) (lf 14161207443)) (node (lf 581699) (lf 107758515421240) (lf 581699) (lf 581699)) (node (lf 16577880247) (lf 8117414167024857743410) (lf 16577880247) (lf 16577880247)) (lf 3473789)) (node (node (lf 14698373275) (lf 102259413696556) (lf 14698373275) (lf 14698373275)) (node (lf 1089990970954113218) (lf 14495825928) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1056891) (lf 1062952873401057340) (lf 1056891) (lf 1056891)) (lf 13087146028)) (node (node (lf 56628540137479) (lf 864791189248278582) (lf 56628540137479) (lf 56628540137479)) (node (lf 2072797) (lf 666609714423037964) (lf 2072797) (lf 2072797)) (lf 3490073) (lf 83567715745808))) (node (node (node (lf 10403029131) (lf 83570400264216) (lf 10403029131) (lf 10403029131)) (node (lf 103916399648939) (lf 1135043453861691476) (lf 103916399648939) (lf 103916399648939)) (node (lf 13577380161132323242088) (lf 115454224302118) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539287)) (node (node (lf 10537312403) (lf 819740901605031964) (lf 10537312403) (lf 10537312403)) (node (lf 98531217821735768226848834) (lf 107759119622212) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1153058410315284696) (lf 990895278289027128) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 107215269134352)) (node (node (lf 103914386186389) (lf 7516782636) (lf 103914386186389) (lf 103914386186389)) (node (lf 12617996332616565440534) (lf 1062947375842476040) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023615) (lf 1098997069488488516) (lf 2023615) (lf 2023615)) (lf 107214866546746)) (node (node (lf 128655344099466) (lf 1116992771199991862) (lf 128655344099466) (lf 128655344099466)) (node (lf 942115) (lf 990868890009927692) (lf 942115) (lf 942115)) (lf 3227943) (lf 4832198672))) (node (node (node (lf 9887652990688889487364) (lf 837753098406936600) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35738221912093) (lf 765688908842614796) (lf 35738221912093) (lf 35738221912093)) (node (lf 16577880275) (lf 129749620686886) (lf 16577880275) (lf 16577880275)) (lf 3178857)) (node (node (lf 12282159239) (lf 85767544700956) (lf 12282159239) (lf 12282159239)) (node (lf 1663051) (lf 134154915053631) (lf 1663051) (lf 1663051)) (node (lf 16846315739) (lf 1062960569982206008) (lf 16846315739) (lf 16846315739)) (lf 107212584845336)) (node (node (lf 270363) (lf 136347495825452) (lf 270363) (lf 270363)) (node (lf 136903762043033) (lf 118759872757768) (lf 136903762043033) (lf 136903762043033)) (node (lf 3195139) (lf 9003002008747719229510) (lf 3195139) (lf 3195139)) (lf 117660831105096)) (node (node (lf 1071961176664260750) (lf 1135009369001164858) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7986815079) (lf 1062926485121990668) (lf 7986815079) (lf 7986815079)) (lf 3277107) (lf 864791188308672528)))) (node (node (node (node (lf 1409359877) (lf 7516831760) (lf 1409359877) (lf 1409359877)) (node (lf 2007229) (lf 119852807864392) (lf 2007229) (lf 2007229)) (node (lf 16040960235) (lf 7305793440084505690132) (lf 16040960235) (lf 16040960235)) (lf 3195205)) (node (node (lf 1224996691971784712) (lf 1116976278525296664) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1564859) (lf 990873288258060308) (lf 1564859) (lf 1564859)) (node (lf 2023543) (lf 1098997067743658026) (lf 2023543) (lf 2023543)) (lf 3252619)) (node (node (lf 3959660571) (lf 95665028186156) (lf 3959660571) (lf 3959660571)) (node (lf 1062970471896088716) (lf 846758097832804360) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139105067245805) (lf 8707746011679214305340) (lf 139105067245805) (lf 139105067245805)) (lf 1135014318951071772)) (node (node (lf 2214797329) (lf 963865983540953134) (lf 2214797329) (lf 2214797329)) (node (lf 68725718605853) (lf 115455700910088) (lf 68725718605853) (lf 68725718605853)) (node (lf 3440913) (lf 1098999263142936668) (lf 3440913) (lf 3440913)) (lf 1117010368419266646))) (node (node (node (lf 40133852274697) (lf 7084252369413516525592) (lf 40133852274697) (lf 40133852274697)) (node (lf 135252682399894) (lf 7516880974) (lf 135252682399894) (lf 135252682399894)) (node (lf 7584211023) (lf 1098997066267262996) (lf 7584211023) (lf 7584211023)) (lf 3359055)) (node (node (lf 1220629) (lf 85769423519772) (lf 1220629) (lf 1220629)) (node (lf 1630403) (lf 129749620613176) (lf 1630403) (lf 1630403)) (node (lf 9150697582724241866934) (lf 8707746006181656166450) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3383707)) (node (node (lf 18143888187405) (lf 1116994970222805036) (lf 18143888187405) (lf 18143888187405)) (node (lf 8929206034056095482002) (lf 846770192460890120) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1007727) (lf 972886384317087812) (lf 1007727) (lf 1007727)) (lf 107214061240366)) (node (node (lf 32438747504683) (lf 9298023804341949300790) (lf 32438747504683) (lf 32438747504683)) (node (lf 778331) (lf 76969572352012) (lf 778331) (lf 778331)) (lf 3440925) (lf 83570400100368))) (node (node (node (lf 13624270987) (lf 783709902878392344) (lf 13624270987) (lf 13624270987)) (node (lf 7010609527555859234970) (lf 81370235961352) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1657395039200706664) (lf 882808885621522470) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3539291)) (node (node (lf 1677910035) (lf 837755297832845340) (lf 1677910035) (lf 1677910035)) (node (lf 98531217821735768159698950) (lf 990900776048754758) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140754200477912) (lf 891820483057057848) (lf 140754200477912) (lf 140754200477912)) (lf 117660831105040)) (node (node (lf 103914654638229) (lf 7516831788) (lf 103914654638229) (lf 103914654638229)) (node (lf 135804250415315) (lf 108856349229064) (lf 135804250415315) (lf 135804250415315)) (node (lf 8658067521) (lf 1098986069003403332) (lf 8658067521) (lf 8658067521)) (lf 107214866874426)) (node (node (lf 59926403964941) (lf 864793390553235514) (lf 59926403964941) (lf 59926403964941)) (node (lf 1892547) (lf 7231970430594467725324) (lf 1892547) (lf 1892547)) (lf 3162411) (lf 7516553232))) (node (node (node (lf 1171471) (lf 9297996766251510611992) (lf 1171471) (lf 1171471)) (node (lf 12953559227) (lf 882782499154460684) (lf 12953559227) (lf 12953559227)) (node (lf 16309182643) (lf 7305712387385840779306) (lf 16309182643) (lf 16309182643)) (lf 3244397)) (node (node (lf 1253401) (lf 85767544750108) (lf 1253401) (lf 1253401)) (node (lf 12175328519691862294538) (lf 129749620686943) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846119099) (lf 1098993765584617528) (lf 16846119099) (lf 16846119099)) (lf 981891931351760920)) (node (node (lf 221199) (lf 9297978763947629002798) (lf 221199) (lf 221199)) (node (lf 51133398278219) (lf 1098981670956531720) (lf 51133398278219) (lf 51133398278219)) (node (lf 3285391) (lf 1098997069891141706) (lf 3285391) (lf 3285391)) (lf 138546787188771)) (node (node (lf 11289920813158002606098) (lf 963875879145504832) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6912794663) (lf 1098959680723795988) (lf 6912794663) (lf 6912794663)) (lf 3522871) (lf 1135007169977434128))))) (node (node (node (node (node (lf 155655) (lf 1135009369000722448) (lf 155655) (lf 155655)) (node (lf 12550824083) (lf 105558754050112) (lf 12550824083) (lf 12550824083)) (node (lf 66527500738633) (lf 882786895388934164) (lf 66527500738633) (lf 66527500738633)) (lf 3506491)) (node (node (lf 5301723147) (lf 9150449835259330035736) (lf 5301723147) (lf 5301723147)) (node (lf 139100906021021) (lf 990868890211549196) (lf 139100906021021) (lf 139100906021021)) (node (lf 68727597867109) (lf 990885382684344362) (lf 68727597867109) (lf 68727597867109)) (lf 3375473)) (node (node (lf 10330428900450345598996) (lf 1116978477548601372) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1663173) (lf 76968364179464) (lf 1663173) (lf 1663173)) (node (lf 70926889558125) (lf 120953259130936) (lf 70926889558125) (lf 70926889558125)) (lf 878297595318222876)) (node (node (lf 1319067) (lf 837765195719196718) (lf 1319067) (lf 1319067)) (node (lf 120410684874907) (lf 1062957271447273480) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 1098997070428012626) (lf 3178761) (lf 3178761)) (lf 119859854393422))) (node (node (node (lf 1006706695) (lf 138546787287056) (lf 1006706695) (lf 1006706695)) (node (lf 31339772796967) (lf 136347495596104) (lf 31339772796967) (lf 31339772796967)) (node (lf 16846250155) (lf 9002893894868871446548) (lf 16846250155) (lf 16846250155)) (lf 3162439)) (node (node (lf 3422724115) (lf 981868289167409176) (lf 3422724115) (lf 3422724115)) (node (lf 11806492703664705601592) (lf 129749620351014) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986798679) (lf 118759201636402) (lf 7986798679) (lf 7986798679)) (lf 3539321)) (node (node (lf 10537361547) (lf 100060793061420) (lf 10537361547) (lf 10537361547)) (node (lf 12322920488879339913230) (lf 990873288056143880) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104664395965) (lf 9002902924058358759484) (lf 139104664395965) (lf 139104664395965)) (lf 107214866432044)) (node (node (lf 1319069) (lf 1135002771931398190) (lf 1319069) (lf 1319069)) (node (lf 12839492372788973043740) (lf 129756868476936) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3277077) (lf 136352529055856))) (node (node (node (lf 2885787659) (lf 9297861658262689251352) (lf 2885787659) (lf 2885787659)) (node (lf 1531963) (lf 136347495825486) (lf 1531963) (lf 1531963)) (node (lf 110620845065368920025317422) (lf 93462246801446) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3162451)) (node (node (lf 83418980732527781374738436) (lf 783712102706954268) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11953868501719538221060) (lf 103361073111100) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13872528070710259515496) (lf 8707854092572713254962) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 3539327)) (node (node (lf 51131384569869) (lf 963875879145439276) (lf 51131384569869) (lf 51131384569869)) (node (lf 46734814781461) (lf 1062942977795899400) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105591) (lf 972892981386952772) (lf 2105591) (lf 2105591)) (lf 107214598160438)) (node (node (lf 90068884532266470469812234) (lf 1116992771199664182) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1777825) (lf 801717703244398604) (lf 1777825) (lf 1777825)) (lf 3408159) (lf 864776894657298448))) (node (node (node (lf 1155085) (lf 6863008534118911098904) (lf 1155085) (lf 1155085)) (node (lf 1548349) (lf 107758515421192) (lf 1548349) (lf 1548349)) (node (lf 7986896947) (lf 1098981670956531750) (lf 7986896947) (lf 7986896947)) (lf 3318163)) (node (node (lf 5838921751) (lf 9297996768450533867548) (lf 5838921751) (lf 5838921751)) (node (lf 1035945575395639430) (lf 111057654505546) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389615675) (lf 107759119401016) (lf 8389615675) (lf 8389615675)) (lf 878287699444989976)) (node (node (lf 121508719730829) (lf 7516880940) (lf 121508719730829) (lf 121508719730829)) (node (lf 1108004270019068102) (lf 6979780616) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2105597) (lf 8117513257211776352326) (lf 2105597) (lf 2105597)) (lf 107215269249088)) (node (node (lf 1433647) (lf 1116994970222919738) (lf 1433647) (lf 1433647)) (node (lf 7315726437) (lf 8117450174931155845132) (lf 7315726437) (lf 7315726437)) (lf 3408175) (lf 95662343831568)))) (node (node (node (node (lf 1204359) (lf 1116998268757737488) (lf 1204359) (lf 1204359)) (node (lf 1548467) (lf 1116998268757901376) (lf 1548467) (lf 1548467)) (node (lf 13282196222757368004680) (lf 1062930883168108564) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3408193)) (node (node (lf 11745222791) (lf 963853888912949272) (lf 11745222791) (lf 11745222791)) (node (lf 16980091037) (lf 81370236108820) (lf 16980091037) (lf 16980091037)) (node (lf 13724936101522781798484) (lf 7231970447087142141994) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3482023)) (node (node (lf 87971199107220) (lf 9298275991627431346204) (lf 87971199107220) (lf 87971199107220)) (node (lf 15906463885) (lf 846753699786227720) (lf 15906463885) (lf 15906463885)) (node (lf 68726792364093) (lf 134148204068920) (lf 68726792364093) (lf 68726792364093)) (lf 107212853280796)) (node (node (lf 1269903) (lf 95662746697774) (lf 1269903) (lf 1269903)) (node (lf 990912328639266970) (lf 118760543928328) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178765) (lf 9003074072938827055186) (lf 3178765) (lf 3178765)) (lf 117660831105108))) (node (node (node (lf 4765048839) (lf 136347495825424) (lf 4765048839) (lf 4765048839)) (node (lf 30239992635415) (lf 1135024762163740744) (lf 30239992635415) (lf 30239992635415)) (node (lf 62129722712109) (lf 972892978165727252) (lf 62129722712109) (lf 62129722712109)) (lf 3424585)) (node (node (lf 10134659219) (lf 783712100156801052) (lf 10134659219) (lf 10134659219)) (node (lf 12953559201) (lf 1062942977796333610) (lf 12953559201) (lf 12953559201)) (node (lf 16712130775) (lf 1098976173398360114) (lf 16712130775) (lf 16712130775)) (lf 3391869)) (node (node (lf 14698111123) (lf 1116992771199516716) (lf 14698111123) (lf 14698111123)) (node (lf 102158438020456222141603906) (lf 93461307244552) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9445872513899808129212) (lf 1098997068951617596) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 117660831105068)) (node (node (lf 319523) (lf 837769593765707830) (lf 319523) (lf 319523)) (node (lf 14832853149) (lf 129749620686856) (lf 14832853149) (lf 14832853149)) (lf 3408153) (lf 83565836697616))) (node (node (node (lf 5033385995) (lf 864774695634173976) (lf 5033385995) (lf 5033385995)) (node (lf 94905178124558541550665770) (lf 119854284357716) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 62129856946281) (lf 1098976173398310950) (lf 62129856946281) (lf 62129856946281)) (lf 3408215)) (node (node (lf 10182981046451145187332) (lf 7084369465202851627036) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1614018) (lf 945863680263340100) (lf 1614018) (lf 1614018)) (node (lf 13872528070710125199416) (lf 909830483788398648) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 107214061027344)) (node (node (lf 85837127663780156267462668) (lf 5235081260) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 64327672045589) (lf 891810587452260360) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056431) (lf 990910678431400004) (lf 2056431) (lf 2056431)) (lf 107214598438966)) (node (node (lf 102266259726474) (lf 100063075008566) (lf 102266259726474) (lf 102266259726474)) (node (lf 876647) (lf 909804095509299212) (lf 876647) (lf 876647)) (lf 3522847) (lf 95660598984720))) (node (node (node (lf 24740152582149) (lf 819738702581776408) (lf 24740152582149) (lf 24740152582149)) (node (lf 33539064438813) (lf 129749620613128) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846332147) (lf 129756868476966) (lf 16846332147) (lf 16846332147)) (lf 3228003)) (node (node (lf 14429659287) (lf 864776897878818844) (lf 14429659287) (lf 14429659287)) (node (lf 57729259970569) (lf 1062964968028889170) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980599019) (lf 108858631045176) (lf 16980599019) (lf 16980599019)) (lf 878301993096364056)) (node (node (lf 8117414157133615939724) (lf 1117010363385823276) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1108003719927611542) (lf 891816085010481160) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105537) (lf 1062968272603676742) (lf 2105537) (lf 2105537)) (lf 1135014321366990912)) (node (node (lf 11142328850567594819598) (lf 1116994970223018042) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7315693637) (lf 118756651892748) (lf 7315693637) (lf 7315693637)) (lf 3522863) (lf 95665028186128)))) (node (node (node (node (lf 1597587) (lf 7516782608) (lf 1597587) (lf 1597587)) (node (lf 2007219) (lf 1116998268758130752) (lf 2007219) (lf 2007219)) (node (lf 7315742763) (lf 8117414150532183326740) (lf 7315742763) (lf 7315742763)) (lf 3522881)) (node (node (lf 10035172900632860393480) (lf 83568521494552) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 516151) (lf 909808494965243924) (lf 516151) (lf 516151)) (node (lf 16980549875) (lf 882798992432857130) (lf 16980549875) (lf 16980549875)) (lf 3277173)) (node (node (lf 118757994471572) (lf 95663149137964) (lf 118757994471572) (lf 118757994471572)) (node (lf 1941725) (lf 990868890009567240) (lf 1941725) (lf 1941725)) (node (lf 114852675792889672121417788) (lf 972885284268572732) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 981891931620196380)) (node (node (lf 2214830105) (lf 95663149400110) (lf 2214830105) (lf 2214830105)) (node (lf 1810525) (lf 111057654333448) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 134154915053672) (lf 3326221) (lf 3326221)) (lf 138551552344148))) (node (node (node (lf 13745036271623) (lf 6420169582758764707864) (lf 13745036271623) (lf 13745036271623)) (node (lf 104465887019158) (lf 138546787516488) (lf 104465887019158) (lf 104465887019158)) (node (lf 13429788191944845590572) (lf 990910675210174484) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260747)) (node (node (lf 14161240211) (lf 85767141818396) (lf 14161240211) (lf 14161240211)) (node (lf 614467) (lf 111057050353720) (lf 614467) (lf 614467)) (node (lf 16577781975) (lf 846774593460338738) (lf 16577781975) (lf 16577781975)) (lf 3506557)) (node (node (lf 8043618171440365453450) (lf 102259816349740) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 981902380672499858) (lf 129749620146184) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1056887) (lf 1098981670956892220) (lf 1056887) (lf 1056887)) (lf 136352529055788)) (node (node (lf 10847144907794593103878) (lf 864791189650931766) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1810589) (lf 7231790286609372577804) (lf 1810589) (lf 1810589)) (lf 3522841) (lf 83568118398992))) (node (node (node (lf 11476770955) (lf 1116976278525018136) (lf 11476770955) (lf 11476770955)) (node (lf 103916399583387) (lf 1117010363386036310) (lf 103916399583387) (lf 103916399583387)) (node (lf 1657386792662171752) (lf 14495973414) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3391835)) (node (node (lf 10537345173) (lf 9150404801462079504412) (lf 10537345173) (lf 10537345173)) (node (lf 98530627489893313900199942) (lf 1062957271447494724) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140754200477940) (lf 103361072824376) (lf 140754200477940) (lf 140754200477940)) (lf 13086818320)) (node (node (lf 121506572230805) (lf 136347495497772) (lf 121506572230805) (lf 121506572230805)) (node (lf 12618104422856248672278) (lf 1098976173398310920) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153058960071049406) (lf 990899677141106756) (lf 1153058960071049406) (lf 1153058960071049406)) (lf 107214866595898)) (node (node (lf 1053944579064422538) (lf 9298276005921082507318) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 106994141370981130044981282) (lf 76972793724940) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260711) (lf 5234851856))) (node (node (node (lf 9887652997285959254020) (lf 837753099212242968) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 68723839311917) (lf 801717705861644300) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577880243) (lf 1099008059235991590) (lf 16577880243) (lf 16577880243)) (lf 3211625)) (node (node (lf 14429642887) (lf 85769423749148) (lf 14429642887) (lf 14429642887)) (node (lf 12175328519692063694914) (lf 120953259155548) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846315707) (lf 118761349333048) (lf 16846315707) (lf 16846315707)) (lf 107212584894488)) (node (node (lf 270359) (lf 138546787516460) (lf 270359) (lf 270359)) (node (lf 16711884953) (lf 990895278289027080) (lf 16711884953) (lf 16711884953)) (node (lf 3219847) (lf 1062958370959196230) (lf 3219847) (lf 3219847)) (lf 119859854393416)) (node (node (lf 1581231) (lf 9298276008120105762874) (lf 1581231) (lf 1581231)) (node (lf 7047274567) (lf 81367618863124) (lf 7047274567) (lf 7047274567)) (lf 3309875) (lf 100060390408208)))) (node (node (node (node (lf 4630585349) (lf 136347495546896) (lf 4630585349) (lf 4630585349)) (node (lf 16443220117) (lf 7516831816) (lf 16443220117) (lf 16443220117)) (node (lf 16846266603) (lf 7748515297854340235284) (lf 16846266603) (lf 16846266603)) (lf 3227973)) (node (node (lf 1224996691971768328) (lf 83570400591896) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1564855) (lf 81370840555540) (lf 1564855) (lf 1564855)) (node (lf 8121147507) (lf 1062942977796407338) (lf 8121147507) (lf 8121147507)) (lf 3375481)) (node (node (lf 6107144219) (lf 1116988373152940076) (lf 6107144219) (lf 6107144219)) (node (lf 61028197556295) (lf 882786895388639240) (lf 61028197556295) (lf 61028197556295)) (node (lf 139105067245789) (lf 9002893916859104002108) (lf 139105067245789) (lf 139105067245789)) (lf 95660598984739)) (node (node (lf 4362346521) (lf 95665028497454) (lf 4362346521) (lf 4362346521)) (node (lf 68725718556701) (lf 1062964968028782600) (lf 68725718556701) (lf 68725718556701)) (node (lf 3457297) (lf 9003074078436385194076) (lf 3457297) (lf 3457297)) (lf 1135024766928781398))) (node (node (node (lf 9739988966106397196292) (lf 702645109585575960) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 35737953558553) (lf 136347495596110) (lf 35737953558553) (lf 35737953558553)) (node (lf 7584210991) (lf 990873288862040084) (lf 7584210991) (lf 7584210991)) (lf 3440975)) (node (node (lf 46730922074131) (lf 1116978477548273692) (lf 46730922074131) (lf 46730922074131)) (node (lf 1663171) (lf 882808887433527356) (lf 1663171) (lf 1663171)) (node (lf 2039929) (lf 9002893911361545863218) (lf 2039929) (lf 2039929)) (lf 3408255)) (node (node (lf 51129505521677) (lf 1135009369000722476) (lf 51129505521677) (lf 51129505521677)) (node (lf 51132995625029) (lf 882798990016725000) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007711) (lf 8117459212916736180292) (lf 1007711) (lf 1007711)) (lf 107214061338670)) (node (node (lf 25841543503883) (lf 100060793208886) (lf 25841543503883) (lf 25841543503883)) (node (lf 778327) (lf 118756651352076) (lf 778327) (lf 778327)) (lf 3473693) (lf 1116976278524854288))) (node (node (node (lf 11476885643) (lf 783709903281045528) (lf 11476885643) (lf 11476885643)) (node (lf 9224227824150620029098) (lf 6375653384) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990771) (lf 118759872757798) (lf 1990771) (lf 1990771)) (lf 3178845)) (node (node (lf 3691192343) (lf 837755298235498524) (lf 3691192343) (lf 3691192343)) (node (lf 127008023044231) (lf 1062958370959122502) (lf 127008023044231) (lf 127008023044231)) (node (lf 140754200461528) (lf 909834881834975288) (lf 140754200461528) (lf 140754200461528)) (lf 119859854393360)) (node (node (lf 121506840682645) (lf 136347495546924) (lf 121506840682645) (lf 121506840682645)) (node (lf 119311441748119) (lf 111055640920072) (lf 119311441748119) (lf 119311441748119)) (node (lf 8658034801) (lf 9003074065242245660740) (lf 8658034801) (lf 8658034801)) (lf 1116999922454822970)) (node (node (lf 59927477723149) (lf 9150449853951027707962) (lf 59927477723149) (lf 59927477723149)) (node (lf 1990891) (lf 8117414146134136815628) (lf 1990891) (lf 1990891)) (lf 3309867) (lf 136347495268368))) (node (node (node (lf 1140973579) (lf 864774696171208728) (lf 1140973579) (lf 1140973579)) (node (lf 106115557187741) (lf 891789698409218060) (lf 106115557187741) (lf 106115557187741)) (node (lf 9224480056519836713138) (lf 846770192461004842) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3260781)) (node (node (lf 13745439023113) (lf 981870486714171420) (lf 13745439023113) (lf 13745439023113)) (node (lf 99740291233317385788735498) (lf 134148204068927) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9298289549712696230074) (lf 120960775323704) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 107212585173016)) (node (node (lf 516123) (lf 7084387489496965791790) (lf 516123) (lf 516123)) (node (lf 67626206978123) (lf 945863679390810120) (lf 67626206978123) (lf 67626206978123)) (node (lf 3293443) (lf 9003002010946742485066) (lf 3293443) (lf 3293443)) (lf 138546787188803)) (node (node (lf 11289920815357025861650) (lf 981890277923422272) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16040911047) (lf 765693304271880212) (lf 16040911047) (lf 16040911047)) (lf 3359035) (lf 102259413696528))))))
set_option maxRecDepth 524288 in
private def p21357 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b0604d84590d7f168c34946bd87e238ea358c08501391abe1598dd0846306bc11846ab8ab637d2354c3ed1bb51a8e0cc8dac8d3b0ef4715468f803e38221fdc29907f517c614985f08cd30acc7014667856637ca32dc0251bc50ab614982ac83db0a640f641c78362071a0e2c1b103890bfe15b82fe8c3306846d842d5856a0b5216dc2b505b508d614b8234837306bc0dc41b7835e06da0f7c29903dd0bee15b82fa849f0a5412741eb853207aa0ffc1b303fd0aa614982a8854f0a4c15342a585260a92164c2b305910b1615982c4859b0acc16642d7856a0b5a16cc2b505b10b7615a82dc865f0ae4197433185720cc2192c3c10649172630c85c88c2f186430b46098c3218222fec6190bf917be30c85ee8b6f18642db45a38c32168a0c2c6690309170633485c08c8719a4321460b8cd2196a2d0c6690b4116d633485b48017182c00545978c16165a2c6c60b0b1917e630585f88aff199c2bf45958cce1652346c68f0d19190634786408bd71a3c2f546518d461942317c6a30c5d1a5e35886ae8caf1ac432b46018d6218022f1c6b10bc519be35e866e8b071af42c1464d8d7a193231ec6bd0c7917fe35e85fe8d0b1a1434b46638d0a198a330c69d0cc118d634e86348b231a742c844478d56111a335c6a90cd515c635485708c8f1aa432345438d86150a35dc6c70a851a0e35f85428ce71b142a146718d82150a337c6bb0a85111e341844687af19bc1eb466d8cda0f5a335c66b07ad173e33983d68b9b19c41eb41858b9a06122e5c5cb030917262e781848b8b17240c245838b8a0612005c583001515fe2bf800a8af715ec00545798af2002a2bac575001515c62b8800a849b0a541264251852a0942129c29504a50e0e1de838286af0efc1ab4355877e0d521acc3bf06b10c8e1e08322864f0f0419342f9856e0be217ec2b705f90bde15b82f686670ae4199425f853a097a70ac29b1c29385e14e8e169c3f0b0470f4dcb8566372a0b9c29502e5162615a858883eb0a840fa4305857e0c1211cc29f047108f614f823c866b0b0419a4265853a099212ec29d04b90cf6160833c866f0b0419b4237853e08da11dc29f04750b9e15e82e685cb0af417242e1857a0b82171c2bd05c50cee160833a85630a6c1584dcf853e373a2d8c6a30b6139065de8c5b03ba311a2e3c5c7030938fe01282ca9c7b380416545fb8d4617ea71dc48d05961a6631186989c73029c7124e3783e2016c0e94e358b521a62719c4f309da0832047c08f011a0062165c2b3059530be6178349068a3082617cc2f06a2351a19cc2c1067138c60cd826b1c5f04740a54e2d869235222e1c6190b8538ae09184eb06560e0a12fc4f304bd2c5e14f80ed046d1a8635186a0960b38ac58b8145028e2c1258bcb2702822c5a715cb1d161e050c5bb4e29988235641a38d8a9c4f151c2a685289c4b0acc01280cb1c020b2a19cc47d0671386e49e88f111ca09a445f433981720ce249ece1b129609ac49e4261853a0982711c187031a043a710ce1d034606340b64e1f81660cea0fec1b303f938760d1810e9c3709bc13a89de9c330b0405983389c2f13cc1304e158ad20ac26e1c2c10671162e333858a8bcb0a6c0d4828b0561119e6e185e487f7020c0f7423187f6119c11883d7037216143394263853a098a709c12902dd3846214806303a9383e1f5840e9c1b112c22483e4858f0acc1634e0b9c1635441768d3c8bbb07742ee4e0b85de0bac6b64bb997a6040c5dc4e0985de0fac1654e078a9a151426e4e058046380e1f782cc8bbb0fbc20b82b30362011c01181c70bba0b32311c6670c4516a633385a89c0318942d5c60b0b5537fe5cd8bad068a2e0a6fec3d907b613fa6fdc29b0ade06b41584df9877e18f432086bd0d1e1664329809b02ee0d626fbc43f0532020c0f64df5887e10c422c45f18aba0aa208bc6a90be1044e0898189022d08ce14b823289bf137c30e4df3803e0b226f8c0f3003204940ca4def8d7a17922ddc6b10b75045607781149bdb370c31e4deb89de13b41f24de982fa026a6f3c4f1076614ba6f2c0af003105ce275812304a105c60b8818702e5375e1eb8dd7086d378e1a880a7019916261fe802f05b5137e355858889b7137c2a384da9bc30c1c6714ddf861a2f4a6eec465194d376e28484369bb315cc30d4dd78cf61aa43354dd5827203326e9c07b02a6056c0ca4dd1859210dc6e6c61f0cfb1a7433e45dd9b9a17722bec57d0d2e123a6e7c4bb01f208ea318c6311b9b1aa430d4dcb87e200941a882cc9b9312ec07c836a9b8f145404e86af0d62166a2d3c6850b4d370626686a58b6a19a435245d180ae01ea058cc05043a3042057c0b1015e0652299cdc10ba114c629885450a65176e076810e8b0b16142ed462b8cce18aa6e2c54308b61aec6e1c6bd0d0d174e2e986ab0c65189e35486308ae715cc3134dc18d5219d26dfc6a90bb919de31486328c9715f432545778aee19da2fac57d0be918a62bb8628859f0aec1674dbd886e36ee31886a90cf518e635585d28b03160431c4db98d5217426dbc3f9081d167e347859e81e703cc07b80189b6b03d407880189b6703ac07480189b63020c04e4daf8bfe1af435642ab85260aaa6d6c071012d36ae671833f19ed36a60c4818d02dd369e0c5818f02dd36961a5833f19f9368e17482ef171d) (ReplayFast.packedGroup 6 0x186c08b80a703fa3c047124f898052103c29981b69f0f383c1624f3183620f9c7984ec183b2051c03b4e0f9d82383a7c2c2b306961aa46e68e049d8b0b3476280769f070bbc3334f3b85de3cea7c0c42103a9172e2e5809c9db33b64192413f804604fc04a807288d30adc74d80ad08d10e061c0837f0d853d66210843a9d370df47ac46599e523b14334448d898e1a8433842d9805e0ff416c44698c9615ea005c4650b560fc4159865b014e123c2468197023e11a40ff81fd073a0e0c13980df0cb219742fd86090b923c040058e9a9eff19442e24f7d8c6219a22bec57d0c411aa60ee86a89ef70f7c19e4f619ec218927bcc06308520c12044c00d00f5021e04380890ae13dde34b85129c6b38d42474ea781163a9a725c563087a06841568e4b0c253dd674a8514816702cc19b4f098ace0ee47844f4987de3d22234c46909ce07fa7b9c2851c2d3dc6760840c9edf00bc0db433387a60cca2fac4f10719175e2eb85f503fd01d602480749edb0fe401481b69ed301247b44f6b87ee0bb401582d89ed3105417d4f6787f23bba7b2c3f705da103a2bac6390ae93d8e1e18d9e9ec316ac0654eff89763bfa6dec049082a36f417d4ef3850e3bca7afc56105523d4c2644f5d9cb63d6e2c1860c9d73066c75c4f59815a11ac1994f57882e10da7aac00903fd3d4e30b86a68b9f07fc2fc85ce9ea3158426486a70c2e0ab27a6c561055924fe13c893e805b3d34066400b835e012c016800a9e9f0f7c24d4f4d8b4e188416645858b0a18921e8c3d103f93d2e2b885a49e930b346e68434936f090c12289b69e8f0d142464f45868e0b32354c4170d513d0e024837d05f93cce1768f329e830fdc20646778cee0bea79fc4711b853cf64d9824314053cee00f86250c3a16342bb80430486383a79cc243048a248a79bc5fb0b891a9635281069e6b1a142464e3986a238e2799c02b00853b26764840e9e63105c3354f2f8782022c0c24f2d8c5215d23d8c7b104821eca75bceb702950b561fb82d49e57014420d82fc9e4f012403b493384e624ca4dcca17048626e214ec29d05423c9a34ac94b047e24ba2fbc29d05423a5a2d4c465014e3cac0fe85f7022e16a434a80cb048a1232795c241047e032c71a848c9e53011c03b4f2780ae073a792c2ed07ee0b6e01582da9e470ba41fb8e0e9e430a8414d81f89e3f0d6c70c4f1d88e2387a78dc43f08b13c6614a84e70cdd39ae2b1847b834239aa23bc47b08ed3c5e27385169e2b06ac07783c90a8e0db2789c4a1098d3aa60458ea89e2300a400f804309be0b1a1c8c13509fa0e42787c56b1e113c3672782ac9e17047427382509e13069c1e442358952039c11a4f0784f606f474d4f0581c212841ab4e6784e6399a781c43d08b1379602b8de4935f26b420489ae9e03090c06f84a304693bfe07c836e9dfb128426440b5816e02d40ca4efb853a04a40ca4eb1807a3ac270ac1a51c290c0e07383029df30aac77bc6010c1d3b0e76182c89deb04a470b4ef38772069c7094eaf8cde3aba6f4c1990b4217046f44ef18b96026a777c02903713bb601e81089dd7109c0ea4ed39da6052a774c54d096a12ec70c83909dcf03e41b64ee5810a020c4cd4ee385820afc1c74ee1837a37da76fc12902d90c0e254823282670c0c09983928b5f16bc0a44edd8ab606642188edb80e21b02748ce910c7d3b662e486449daf039c25486c29beb37d404e4ed59cca0532769c5c10c0d3b4630085e69ccf04742738e6702993b3e2d885c48d8b00a41fc86c49d9b399428a4ecb852a17fc2c1825101b607ec11d4ec98aee19b2763c0751d8b165c31245df8afe177a761c40f1d8315dc30e45518aa214ba75fc5b10c220ab275ec40105cd3aee09583af02dd3ae6155814d1d6f170430a4eb5810a026a74cc11d1d313ace092812700313a661398e989d63037c08445cb8b3e172a757c68708b13a8e21f80830c8a18f42d185ef0d0e37dc751809a9d5b151c2a6852e9d57159c279852e896712cc2ab4ea9888a0c9223bc4770aad3a9e22281ec9d4b06947094ea383ba1162750c4f1075a14ba74fc083087e1b0272dc2791cb53a76041809a9d37047474cc4e704a53a5e21081d09d2b1a5c3074e93837a094a748c65106b13a3e1b981149d1b00f404e4e8b817a0412744c2f506493a160388e849d0f16c42ce4e85810606f404d8df71bde1662741c193021d3a060d583c89cff0aa42da81089cfb36d411e4e7b81160c9a73cc4310d8139de27e83949ceb030c0834e7385a639c625480e706b139be076823a9c9b10f47264e6d810a0c9c176845a9cd70aac727809a841713dc096820b04c939a672284589ccf145c732c5c30d71398e0a68de39bc6026a730c0ed047937a66f4814c9cbf393c1554e5d81c2042272dc55d0555396609583929caf10f41924e3b89ce1aac21f81bd0d0e37bc2ff8e3b03d9395609a84fd07251176061814a88af117429c84569ca7066c728c5630555393e2d086149c9b02141924e4b8d1a116a724c43d1c8f0b4c1934e458c2e1a4a2d7c5bb0b5d16d62da86149c870b4c22d8ded064d0bce16982f29c7705f41294e2b823e1394704c32b0705380e35f809c9beb18f42cc4df3829a027c6f1c59f0b7d376e32586209ba313941c14db1859236b631185cc8d8f038408346c58afe1732361c1850ce5)) (q (ReplayFast.packedGroup 6 0xe022e7c3c11db10e160d985ce826f0e1409b50618f361e841958792a0bf04242da82a4a0bb0b3482dc3a10cc3198430f49b1833626c481f5059882a105c641505793623942722cb0d05de2f2a58cc34b05992c4e58982e9163135e617782eb1af126c672289b0a0ab404c4a45053928a22e4135893897430d2c19f8ba099fb414c1a8834719f9414e675834919c140c68188b1f16460d145965031a0620d441a38ba0a0632e241a48b7e90d709044354d6f87ce0fbc6a846bd9aa635bc6ca9031174d11f601283510d7902e623e80b8a09f413c474894104de2762828c695109d413e827827504d624d2827c8b504d2236a4dac24313693f0634a8fc110ad211614282628d4b090c352483990722112302c6050bd63a9a809d013117a09a44714839848a20e2826c1bd1d4d412e204845a9f873f0c428504998620d146115031805640c281fc563055918be81f82450c5d411e0cf810483d706f40f54beb85d62faa126c2270499411624c84d6a02709d4135893a84bf097c8098e169363158c22c48d790a2030c4a8414b89ce04740a5451789ca047c1ce83828297052c28b484591ae08fc422487b90f608fc4d849d7915a08fc4eb5043805e06e222ec39f08b90bce01e8409094203841794f6383120f22088c373022136667b18d988f8f067c0cb87c6a0830c647c940b981720cea7a9c0d71c391fd625182411ea51ec682087b1048a090c3fa5041901e1efc11f87fa9e830ba47a04839907a090441c486790e60904433503f8c5e0904377503d8ac20aa281dc26d11b53d4e2b08f529adb0ff46b649d590de090444249b993aa26e2636c02b005231b281cca01146a091444850379a5a345c1778b74a06b0ffc1705033801a36d401a49c381c2037c4e1503187d63eda817c5610ac628d2816c3ef1f6d403e1ee900e9377280c5098a091cca26ea815cd591b3a0ba46ba502988122eac813cd7305d6355a812c05500a60652811c03105c9382e25082d31c160d62211c42303a5408602f8194a03f083c132501d81ae388280dc2ef1629406600980d89cf7090c73d5017801a0b927ecc11f0309132e7d684ca9f67108c0e84e7b8ab2065c06184890d4939d60cb8e748e870a0c1048fb28c5f1bcc121874285e3067401e82d301c239ec31f85b10c5e194408282f1068e0d52226c3db07be11322f8c0c3033e09e41cf85f10c2218542d885c11fb11a9606f84a30d49405616082bd1dfe1cba809c13103a53f5e7eb85c4a023181c1284c67873e319a807c3e10899403620e843a9fb33f64083500b9e32139c13986ad0a29402632b8682a00f0e7c769cee704e6047476950059a0a0f0c685500384120982800c8bd04f225da7ffc559091213227fec23f12613fee10282389ff315242a9849509ad3ce64a0823f12490d9e16082bd06cd1a5679c86949fef1bac1f24ff58c8639226b1c2051cdd133e0428e648997133c29b84ca9a732e2c6b182ef1a713fce13684e71d23122428a43b187620e4a732c0e71d21319e28a814b9cca052a299cd271a6e347c63381750a663c8a748c2d309523a420a7c0c3029d39661d98e588d4b1a942644ff18026003c0484fef8402373a7f6c0e706ad3ec62048fb08c5718ac0ba4e919d220c9a7f5c2751a2d3fa6195835693ab091411f89d49f5f157c7d74d7b81be35ea097c393071a04bc6e14fe785a612841ac4fe581be041a2d7c1970b5e041a705c183064d368e7058da2815f02bc07d4fe38946090c2664fe19d9e041a7efc50f0a16342a7eec5030cdd3f6e07c823c9edf0dc426e4d77975e356c1758d7682eb0ff47b74151833609e42f8414f829e05d40a84fd982f6052a7ebc5fb1af53f5650089c5047e22427e9ca51141a09044e74fd19a1a2da41778ce89f9f2294169889a9cff067c73f462d80aa18b27e6c3b10a5137062518dc11d613f2e0148fb6881b0fe47b6853308193d4e1548f530999368e5d28da317012e565ca8bb105d22e227e4c03d1bfd3f1e6128f9b18893f1625180df0d8518b60ac807a8c571764315858885e70b4c17983590c9a18b27e1c957048a25027e0c24110953ec62af8fb09f7f0b4c1ac4d4385da0bbc6a14fbd898a36627ddc01300f53ee625184cc9f6f007c0208fb589be199a7d9c12904c13ec62518faf88a613347d6c6a10d153eae3118d909e973d2c06641ff88ca029c0ff4f719ee20b227d4c58505913e9e0538f8c9f4b1a7c2644469836611a2357c3ef0d5d0e9e19f83a69d83011c7604f45804a3d12758c19d1d6138ee1388e3a9f07008c1664f2f85323cba715c39b1c5507160ee81c49e2b09d47294f0b86e63c52773c2731e1538561448e149cb7066c72d4ebb834e3aea747c1ab1d1d38161598e048d1f0acc34745e58ad217926c8c3eb1f05071602384170389361625d8ee69af7128c1194d6b9af636441be8d849ac335ac6b2837d1ac13e8e01982e29f4306340c4816a9f3f0ffc1724f9d806206527cdc34b06a230fa7ccc3f9036d3a6e0cf81068df71bec1f24649833606840cf87ac874f0df474d83a70cc21922736c43d010a185430985a10c861a34736809c9f2f10c42ad84589f2b021421e83269f2706b42b783c89f23015c0ea4f8f8a92153c29441a5834a0ac27c6c46503f93e2e13381689e8710847c5433386fa0ccc7a14f8b8a4a10ea712c0250596) (q (ReplayFast.packedGroup 6 0x1a3422d84cca1230a5c06f85c8a11f06341304ef38aba047c1ce8eb89beb13cc2b38ef3050e0c6c29748a3834202146fa8f9490ef178c2f34841913e214c0fb88610f72379c4208071033237ec7428e9d10ee168414086910d56228a83ec6bf0535400e27b90029bcf0a246fd43b383ba3232187c12b1cb20ecc6f3830f02dd408602d9020a0a3126426d4e8583323a1275fc19f1d7d3f5e0568fd6815f02bc0ca4fc19f8241426b8c3ef07d60fc46d04d3d9ae234f2101c203046d15d67598168836f15d40db40778042050403b4fc185463f02207c49920f907f61fc8227081e19d46dc81170372001c0fe508d8362011c2b84d719ae20d146b2508b8256069c1d7816ca113020c77850878cae193a842c2a10896155a35cc6b90a25420e10b82609dab3b5428a4e958a2a3a5481e50818d423ffa83fc1a905611ae635c861705553b361cf8ecd08b941f62b284d89b83090c6e0507b89e20e5273bc1351ced13e614582b089eb13d427c83e4a0f30d2c5785077828618dc83ac663074541ce011901d0c620b2217fc3c1077a014420d82fe8243412c0909062a0db12bc26a5065801e036280ec3c1077a4072831c3bd20c50cbe1de83bf08c60cba6edc3bd077e0d142318ddb0cd1418e28483a09bb7376c197504b87820ef420a82f685ab0f041df82d4a03b012417c500f82860e8a198c3bd077e02a419841218c4e197a026cdbf009a071c09085709faf11ac0fe4fad882a0bf2786c01b00813bae1fc80290c363cec6dc8eee8147029405180a71fad36be1478530992f12bc26b4c939926325c1768b3e84b30964775447588f211d42ab446f8ab2139c74c8daf0a2911b6237846d0aad3bde0cc827b00e20532288c4e507321442776c1a11db709dc1554eb583323b6a735c0d5011d093e77b824e9c87068413482aa9c43150426644ab895a12ac1f24e0b855a060c30885b1145937e60d0823f1d7e3ac26c6c56d1d5130560d08c149b033eb414d4c159e1a027252bc4b11cc128ce07084a10ac20ab430885b10ca21a8474d8f0506921322516c19d1dd916d62da903e88b7150422d436d895e0db24ddc3d907be0cec00782e4931f0b8481a87db8802155a39bc43d087e263a0acc56b06ee0f22068c33f0696363203ed07106e61cdc150807d076e069c4dd8159145a0344085808f032a049c3ed4a2d9f423d4a4ddc07d076e035c147817089971024265829a8e6f0edc39b896f9f2607e2497c03105c520b621f829a9053068415547378e6e07e23fdc1a10ac639b415541ef887e07bc233829a8faf36046ce837d1b191cde1e28ea88537157c825428d92ae25bc732892e82b30afc15d83e101d310ec18e407d876e069c03c907106ee0dcc03e829b0ade07dc158827f051a058c0ac80e907ba0f8400883e3201e3b8c27f80910aae065407684bc8c7f10f42af840908b61a2c348865120e90cde04281779e1a026a03ec1a700f2035c03e80e99b66043a03ec07d0e6e069c83880d701d20dcc03383b702ee0cdc36c87710342102431f87f50bb61d1a31fc26704d205b40948756866f0cdc36b808520da099c7104337887a157c204845b0d161a4432885a10c86382c36e81a11d6905de3b287690daa1d9c250907680fb1cdc0d3907106ee035c033807d0dc6043c1bb877b06e61e740768751095241dc3c5407d80f236cc0bb873720e20ddc0fc80d706e6019c1db8819140606848398e510c2a182c19b807d1cd50cde5168a270542069c0ca8efb02b204ac09289e714660cdc18a869d065634541a68c1482ef1cdc0d3907106ee07e4150837300ce0edc0bb880f0c7e06540ac901c8c7f284c03e8a09087a41dc4dd849d047905de39b81a720e20ddc0fc82a106e60edc2b1907314ae20a43eb8159032a01f440f843d05a63924732863f0c8a1fec3288617047a0aac24e817706b11f5e838837306ee20a441281a701ae0edc0b6812b024a20b419b87d694af0a8403c8067034e39ac03e8195024a1f6e00c906300691f5e1958d2b16e60bbc18a8d148e6f1f5c18a87368faf41c41b9837700ce0edc5128823141a41cc52b8a3c8e6f01e439b90651ea51cde06b8e2301ae0edc0d3816d0fae1f6c6fc83450e6d37e661883510e6d1f6e1a5834d067e087461a47d78fae1f6c60f834f043a35323edc3410686087461347d7984635241a48737843a38a2074c07920e20ddc0fc80d705420dcc03383b7034e1f5c074901c8e6b355c1a18d4a81d3099c0ac819501d203b407590690e6a36cc39486cd0e6e1c940d084090fe91cd639a8db28faf01f40c7816d04ce1f5c3ee894912ba295c4aa47d79bf21f4c3ea87df0fb61f5c2b18409087a390a6fcce6b1296251c4a08943094237e283bc0851bf141d63218e0a9c8f3d3c21d4a57810a068423d809b0a7215842cc8a570c7a391a839c267203937e61698df8a0e3035c0894df99bf23922837c43d20ad397e72f809ea0db1b5c3b28e6b0ef141ae0428e6aa0d31cac00c506787b210ea832c2c11b65133e21e84cea0c740d41708fa305c60f640188efb03aa07d27fdc41f08753aa614481a49cd30a2c6fd40cf9d4e3aa432185ec8193158c73482a68007033c00180c8908b13cc42247c7833a1f1a7edc4b51ff535ee1218d7a9ac712d46b1474389ee1d0a72cc4f11cb13bd625d8fda9db30a1c77a4381877a) (ReplayFast.packedGroup 6 0x1e2e19587848e370bcc15e82c10e351dee17987a10abe1e4415e82c1076a1b7c3bb878708121db416987991dfe0da43a68dc10df91d461958fec8e37128425190a48dc70af416084a1094631ba179c79507c61dec179849b0f561b8c3d186f30e360e7c1d5870185760b046ff90b305de0bac3b646e385e61eac1f1849b0ef61e5415d82c107321e2c3ce870106fa3f24371437d87860892179c77b216a1e8c3c5879d076a42d43bd87a7219a0af4160837d0ea23bfc179437d8e021dec15d82bd0dc600f41be875f97062e441748baa86fb1b8c0ce808501be0a5c85a87a3077a1e541cd871b1bea1d7c09185cf0b060df42d68e8b16451e763ca82bd05820da43ce82d3065635941e18d67073601f438d4f178e8a00f4368473b852a0a6439d4ef3810a1c4275cc755007a1b4a6b0c2bd058212846b046fb8e8a10243a746ef87c60f841ee82bd0582128425186fb1dfe1bba69cc4a30e952e5e37b80e10f090bce15d82bd05822e5c69c82d305e63adc779803d0dc23ae43714ef385760af416087010dfe3ae6204902906fa35a275bc2bd05822e441be8b8c85e71b7c3d086fd05e61e8a69cc3e307c20aec1ee82bd05821bec3ce86dd0f361e6401e8409217640a25cbc3e307c20f7415f8d3905a61bec3ce86dd0f3600f42048b969a730aec15e82bf1a7138be15f82c11e2d35ce1398e2e9adf0af416087471dfe1e126b6c2bd058235ca6b5c2bd0582038406f90c49ac3128c8624c6f8f323bfc3a64c6d8ad60f225dfc2791de52e8e75b882897331d6c73b8798971f020c76e476580e23ae234dc3f108ca3f5c2fc869b1e8d199e25882388b53089c2d48fd68be71d9c39f45a98be618e4821440f804216a219bc12904b9089615d82bd1b46103c19b82250eca199c59a8215042e434a59ac239046e151c7b146bd840208e411b854d211d199e00a8017002241a418b831905760af435e8c6f1ade199c30d8db9166a2efc0ef8c5e966b3d9c6b68eee8ecb0af41608b8f17322e9459a83eb07ee00bc0dc85d90c460b241628023067e2c5418c8ba2866f1d1419b8b6305760b0459a822716a2085410b90310ee50cde3a2840f07c20af415f82c118da0cdc18b843b0eca1ddc6b58d611b220fdc79d8cf719e20df467f46bd843a086c86943378ef20af46368015002e0044834840f05760afc35e8337063a31bc21883b50f0131be6818d9518de41c67758d908d7b0aec15e902d0d790cde0338779002a01ec83886f5033a43543b387710ac608fc19b50d5a08207e2869cc3d0ee5103e15d8ce30576005c008801507c2103c3b386d50e7a41a40e98c95037a1d547f5c27d1bf5103e00b8011002a0aec834840f0dea044c06b821b1fd5103e11f82450e8a103c3bd4feb9fd61c3a207c015002e004483483e1057612c4207878108761de42188d52a1a31dd4785832b0ee5433e1f78666a19b10f43c54fb59f6a010a865c54d0a8a1362864c37d1e55410e1fe90428b0b199c2c28174987b0aec1608c2f985e355461e83471b0d431e2a6852aa18b1d4c77f879ea17f1ac43c6507b857e0b0483d436981de0da285ac3ad0ec91ca615e82c1077e0f0437b878506e61ca21b4c2bd05820dcc1b44f178dfa39dc3784f0b857e0b043aa8e770eed36062188f169ae71b4477f86dc8edf1b8436b84090db210f415e82c10eda0b4c36e8eff1e161b4436b84090abe1b246c08fe28edb0aec15e82c11ae6350419f8d688ed71ea43b0878d0f4a1eac3818753087a157c14a8123078202142758769833a3f123b3c1f70da91d9615f82c10be91b2e38986cb0e1d1ca607783688e1b34ac698833f1a351bce1d790b48dab1b5485f87670ed610f40428765007a1bcc03e870d0ed21dbc76e87288ed306ac15e83b51e1605643b4863f0ed9430e0d58158a17f1b543b58767087a021485f809d0b3216843b2863d0d22392414d87690eda4306257837106cd42fe0cc819d0e1a01f437950bd84e63c5a85dc37d173942e60c6818902d930ae15e82c1216e0ba46b38347185542de6c48347187d360e68382ef16c92e6e6c18d4f068a364a365c6e705761b2c01e8b2317362e0c1a38b2697370d0c19f8b1e96470aec1608b2317360d345bf50b582563b8a859c2bb057a355c5c190b185da34fa691c2bb057a346469182eb16ed42be21e87828d8310b436050ad810a1e0a855cf7309e6086429650a9857a0b0406f80e12149429e2588201047142963a48eff0f1d11e623c8334849f139c127441f80c20c1220ec41d083e155a851c471067513762a9854909b9124e24983e49f7b3ef46ca50a18442136a763ce0500463b1a84fc4af06d5343e1f883eb1a1d42761f583f91ee1220e42088829eab09247aa81c686eb03bc257837506d5426e2108f90a13311940fe4e3d9c7a000a707c2ef1c1e364284bc1a90bb50ece68883b317b53f6601582b90ae615c41968f249c9702841a9833c80c7018c21481d29b7711d419d43259a660d4468c4069810a066c14983c1207e392c30a8fd90c261a3430a86430b42158c0d08f03087a02141f38325013610540388069086e36ec7d64e5f834209d40388e5e9e6f037c79b8d7a9ca709ac7294fb184863ec283fc56d20fd42561a58f82836b045c0d78465014e19ac2b881b51f19424e4dc88a8813302640bc809e88b7157c30886130d42)))) (q (q (ReplayFast.packedGroup 6 0xda415483b5057a0b0477f815105e6005c15d80d906fa0a1c37c8e2f0dfe103c37a437d802e0364365428782a20e3415d82bd05822c8c0618c29183e30c4175839b1e1508662798567050e0ee476c81a7025214b410c816c86cf0d9c1be82a9216a0bcc1608771076a1e0c38887870f120e6c2048d8886fb0d9c15490b50f061e2c3c34367855242d41798367076a31bc830837d00fa123431f878e891b0bcc204815105760af43b682d30e7e1c54207c39b20510df60a890d086cf0d9c1548151002e004400a82c1076a31bc3b98f0b0dae01f403d870f20d20e6c0388bec86cf0aa40a882f3002a0d9c169878f0e7e1d6c1da872f0dba37d43cd871500f610241cd807117e50d9e15e82c11aca0de416082bd1aca0f0c6b382a9216a0bcc03e8d6908121e4c3d0839b0e310aa60a882f3057a0afc16085f30d3a0aa43b08e770f4a0d9c3cf832b0f521e0420482d31ad10d9e15482c1057e05443b08e770f4a0d9c38e811f0d3a0f042f982f3057a3bfc1b487530e060a5c06f8243032e030c7f080850dc90d9e15482f3057a0b04207807d1dfe1c0c3d487530dca157c3d58780855317cc0a88367073e0df415483670be60e7c246869d02a20bcc15e82c10e2e1e84207807d087a3bfc717874d1f623c2a154c2f30d3a0f042ac84e507c6126c2f9848907321cb424685110d5a19cc154831f0cde128c2828d930e361bea282c2f307c6126c2f984890732123418b8d98891b0d9c2f983990a0a0e7c17984890ab21a741e083e309360544785837d0dc61e8421e840915fe12321bec2bf058239dc379870a86cf17cc17984890c5e0d9c27283e30936054415d82bd1e160df481543678e520f8c24d85f305e6122439682a90d3a19cc18f85590782054415e82bf05821454356866f093a128425184eb1cee1b8c6378eff06ce1bee17982bf05820f0c37d87d68e530f8c24d85f305e6122439682a90d3a19cc18f855907820da43b584e50a2a1ca4356866f094234e23b5c69d02a21cfc1698f0a8e7f0afc1608b988e530f8c24d85f305e6122439682a90d3a19cc18f85590782145435687290cdd1cb657a83c315f51ca61b4815105e612742508e6f04021d6a339c2bb057a0b0469e83c31ae918be11282670c5e37ec36a462f8e3617cc179848907c6126c151867306d218bc80246738be60bcc24486728e3717cc1798489057a0b0477f8673878617cc1f1849b02a20aec15e82c11b1640ac339471386560d5c377c17b1ba11a763b885f307c6126c0a882f3057e0b043c4878d0eae10242448e771b2e1e1c1e187d68be71e0c3cb82c1057e05443ac8e770f22139417985590be60b0415f81510eb239dc3c883bd0e360bcc3c9879d0ee517ce14982990be519ce3ba832b1e150aa615f82a91afd13262518241099113ae15e82c10eb63bfc3a044e18a9a14b2154c3c31af905460a882bd0582103c03e8eff05521be41c6cbab0ee50aa60a882bd0582103c77f807d0de60bcc1c682a91bce1b52154c4e7054609b431782a90342067c36442a9891215641548e950c220e6435086e31ffd05461c684e10daa09b417981510e2612241f1869d0936091c14882bb057a349c68f8b7d05d61c3a270c15105461d9c383838d0e0a38ec38c438d82a21a7415e82c10e3a0e3477f840f80fa31ba1c6c69d02a21c74379824700fa1dac372415185e61a740a8838d081e157c3d4438d857e0b0427084eb0f4a0eac1c6440f8d3a05443c6869d02a21ea434e81510dca0f04179869d02a2358414a843d0ce6190c08e8199010a1b0c6b5870306d21e7c724878082a30a5417982bd057e0b04273855902a20e5c1ce839f0f221c6c36d87931dc60e340c6854d0f0642b4857836f078219cc3c786431c921dca0a8c6ef02a2066436d41518e5a1ca437787830e360bcc2ac876f0e7e1d9c0a8843d0dde1e4a0a8c2730ab2139c08e82950d76402c2e186170c12121c0a68d7302a2103c773476f84e6139c08e829505760afc22286bb0d06170c34b814d217a019c112842d0ed30f0c18e472d8dde09cc1798559023a1cb43b4873f0ece1d9436d4769a152065c08e8f070c0e3cbc3c146ef87c61a7424d82f304e612243778769078630f23b4c4e705e6156413984890a2a1adc2e080bd1c621b54380c21b1bf51bbe15d82c11a66086c714469da16a0a54179877b077a13ac3cc869d0e361dcc3d187928d3b1dec3cc82f3052a13ac3b783b502460e6c377870109d60ef414a87790eea157c21e84a120121a72380c2950ef613ac3cc876f02460ed43778c6f07361c042f286d504d61da4615821f1a451da617982bb058235246ab840920c11bbe1cd8139077a0bcc00b82bb057a0b0477f83690dde036406187691856308a3b7c79905e60ed43b78c6f00fa1c4c38c870f0e2a1024169876c98df0de4112476f852a1dec2758799076a048c1de82f3057a0b0477f83690dde1da43b78bab85e61b6c3c987491723157c3d5c4091b811da63bc86d70e8a157c21e80850ed11dbe14a876f010a067401e87a70e9e037c1218ecf1d611e9e15d82bd058210248148b85067e2e72377c3bd05e61bfc37786f50f47157c3cec43d081237123ccc7990e230bcc38886d900fa3c241bc86f70ee21e241a9855f081237046b747998ef60bcc15d82bd0f060e6c1da878920521dc23cac19f207d) (q (ReplayFast.packedGroup 6 0x13c41d844f987e24252101c56d09f103c6078820284b3015c12c408f8022023a005c3bd0015186614b8fc4829709cc0a545f3854620e222ec19708b9172e2ae8ff288670fbc21945b58ace3a82118c0231e51070e0e182308a6f0bd419145358aba3bb228dc1a1207d14661db8da689d710f44d844ad832607d21f1c1a120dd0f860538f4a87bb156c2188512872b156c6c0437d889207d2160c51b0a6a146215fc2d30c7a193419385411f7d0af617583f1003e089c7d49042857713442698556855737641644225869a0d1c67c41d7895a100a0a8c55d1eea0a9a074c01f0d5d005600a8b6d05da346a00ac2eb05d22de2008c0e90e561b34112815106ee430415580150ac600440d0903f0c2239b42d88b97145a1bda0e9c19f0b6a3a6a074c1d3002b1b5411281ad078605442b6801507c20aec15f8d8d09f201ec07441d3855600440eb819f207e184430785b10d2e0b040e982ab0022067c81f86110b62158c0a890c106fa28b415e86da86fb03f415580df01c22e5c7368d6c857b004415d82bd145a3a6c36e86d9068e0b4c66e42c18556158c008815105760b0486087750ee6038474d8cfd0186120424c870f0f021bcc21885110eed075e0eb822502a20ddc155856300221b240d0903f1cda1bda00bc4b1002d0d9e1f882ca85571de41be82ab06cd0da666e836919cd0df600882bb057a3374673877906d30bb45ad436780220aec15e8b5b05e72d741748b668557004415e825185d60bbc67741d380220aec15e82c119da33841758b6082e712a43a84105863205a2008c1d302a204140b980110d921bac38186ff034209dc218906f0ded05e682b869102f23fd20e9c1d30022054411283770dfd074e0e990b504a20aac30a85c1044a05cc0d0801102a20ddc37586fd0df21b9c13a8071023e0e6c0a642ab82e6158c0088151105208941bb86eb04ea1b9a128c15102e606842b1825100223c241dc83770dd61bdc6fa8e6d1c861bc20e9c01102a21b240acc1ab076a05620b9c17300220f8c1f083dd1fee004437f86d50d921d9c37681d30de23a1471d86e71c2a1c0a0e9c0110dfe1b540a886c90ece1bb4041843f0ada074c0d287031dba1b9a128c01103af054408286f482e70544082c3770449027e26b82170ccd005e2b2904480230bcc0a8801507c20afc16081d70ece08fc04f81011e2e0d9c333818d032607ec0ea81f50a9e0e5475c8767033e004437085630d9a09a436f8ef902e500463b3819f0526005c0088015007a1dc43bc8369078202142b181850c2a390c834409f8ece067c14982bd0582172c04f8d6d04a213ac6b78eff020909463b3875b0e961e143cd85631cda390c80a409f8b961d9c04f86d30eae0b4c451875c813f172c3b3819f0526027c3a386d1020b02141be809c813f05441b38667031a06240fd809f044a0af415f86d905a62e2c1e18ee31d6e1b7a04fc0e1077e1d9c0cf82930be618f4326809f0b3a167c2d88613020a02f41288583024618641558e510a6e3efc3c4461984da09a430c878d1c921ea230cd07b0e6109460a882bb058202143c48e51215a09b481884990f19027e2f985ff0ece067c04e809f010a019c3c48251020a16c43088e531ca23bcc133826d02de0ee43c6425180ce02140be8767033e02f41288ef301861e0a128c16904ce0a3c12884e7217d17ce3b3819f0b5a16643068105013a027c05e808500ce1e247298e511f163bca2e5c767033e0a4c15e82c10eaa1d1436b87711dfe0f04042877506d203842e545059bf607e2246c54f0a59103e1778c9886d3048c08e87770de61c3a0ebc15103ae12c4333821709ae15b40fc41d7802a0bcc1f081d707c6005c15d82bd041a0da436a840f0a0a1b4c36b86cf0d9a06f424685f3044e31241758c4a8be70aec15e8c7d05d631ea282c2f306d21b542078151002e0f8c10680150a0a1cf46c6803d0e0e01ec2f987228a0b067417983690daa103c06f8151002e0f8c106801507c2075c282803d0eaa3634387807b0e5606f40388bc1044e2eea282c1510ada00541f081d70e761234754801500f6141438587270be701c458382271615141604181bd0e0a04742828a5f0b951416041822714c2172a246cb39044e2cba207c01507c2075c3a08f170da21ce4207870900f61c940de80711611103e1f08e150ea61c9421d874f037a10c45a3436985e61cec11f87411e2e1b4439c83690c320df60cf81510b3243043a583bf01c2160c091811d0e9a1bcc38442f385e608fc1be815121821d2c78b82c1057e39dc3a682bb057a1d143a4832b171a2dfc1748b9c871b0a4c08f8f5c86fb429c0a843698e72020c3684367896208f20d2c27f03490bce7f586d4855314b418b852a83a71b5414085690ece13cc00a83e10562061c0e98262850f007c7da41518552054400b836706d20a1c37c86f11c5e08641da80d90dce0e6c37a8c2b21650a1e15483b506ce0da4154815105e6005c008801505760afc14386d70eaa1dc40ce82190ef201ec834843d010a0df42af831d00e21b02143c36706d20a1c15e82c11dfe0aa485a82f3002e2eac1c6821901b20df4061840f0f421b841cd803d164d103e15d82bd081240a419f8c24871b0544179875d071a1b4a143c36706d20aa40a882f3076a0a1c6fa87590eaa1d7436986f1071b00f43d3428786ce) (ReplayFast.packedGroup 6 0x1e862b2852c853f0a7c3d046fb86a21bea5cecd5118720d446cb4b99867e361a5cbc27913b113562b284d4972735741a78d568297065c061839f029528ce15086ce8baf0f042eb46df84ea1b7a37ac3990de90bc622282f0871b066c1c64717833e28ca389c0250e2d13262b084c88ce7157c3394659804619622fcc5690e25002e2fc800a971b0efc76b4b8b83322e8a0dbc1af036d2e0e0cb8ecc871b0ef41c64b47852e3cda1eac3d51fb101360d8804c81470a5c051476584ea1d925a2c285215511be139846e96872c2c4a5497192e2251a5a0cc0306a2327259ccd4f1aaa0d3c61042cb8ae2186c165479986861e646a64b2f854208f2591ca39112a09145024871848a09044384b21910e030c5074b1f84d627a23cbce290f2e38b438a4b15816a36ea589c9571282090449244b38966155a583cb07109d135625584d50a3a155a585c8bf04f225e249fc26b127d2c262a7852e960f2164136884c92e322ec13c897095ff035400c410981c204222d6c95904f222d2084c109057e16b2153c561054d1e8e1ff87a280cb063403286ae815f1b5405744b7896e100a57dc73f025220e24d8cbc303b62f2224dc3db093523ce5d98345173d239e77a837891b326c447388d904e223ca57acce9179607746404a5f884e155a39ec6e10e7a06524f0c74b192e263a4eecd1d16f60bbc69a49d583be076c5e249cd939a077c0ec8c8a939b33640ee8c7e938f1e6c20781dd0ed926f63cd876d03be00524dcc25b0321239e134827711cd26c613a827b04de2782477c0350da9228e0e881cf07b2405a41cc839140a09c44ec483984ee09a44f448299052224c434824110fd20a679e823f048a271a3fcd01f05211f6e1a78b828faf017c0ea47ab985e210227bc5530a921362132c4f704c910ae2a6842a89ab12ac26a47a9883a10ea215c42b054104c6107813104c903ee00680fa8f4f11d46e147a597de13145f847a38dc20b9a3d0c2a10aad1e6e3cd8b1305de2faa3cfcba71aa60bbc6ca479d862e3e4a3cdcbe317d20bb45884799869a1c523cbc71506a238a23c9c80b0f7208fc3fc44b3896612dc1f247558eaa28623c8c2ef05da34ec6a283411a7d13ee405882504821fe2105c20b04ca13ec1f247518ea22e9a3c7cbb916291e3623a878b816a370a3c4ca0d113e08fc4e747878f0e0d341a78cea8f0f33941a88d0a8f0b0d2c60544b986a20d3c6a744b5896a309459482eb185912d625a82ef05d22c8225acb1f05da3072150c4b9096a0f9212bc2a10392095c34e819481f7004c07d474597c21d145ee47838316064c069810e8f031124365874303a91dee5868bcb05d62f321b2c03306c91de6477826f13b91dde6698d2d098a34ba39dc0230e751dd62628d1e8ee738d4066477185de2d0a3b7c0f31f451db66bb8d43170e0ba45c9440f99261db42078b408edb0ba41758b448ed712ac26b476780e223a23a3c10b021a065200ac0150e8e344a3b0cbef20362f923aece4517ad1d6e26283e921311d66296854d08061b02131c26309f61c1a3abcc010206320202ac05500f51d564de824311111d4e1a58d368ea3040c61d452b89321594295474f83961c1a3a6c18f031605b23a5c54d0a8a135a39fc74b0e7e23a23a5c27704ea23ea3a4c8f704ea28023a3cd2505de2dba3a2c2ef161d1d06291846c8e7f09ec502473d86c60b8a39dc3eb1ee11ce60c7819301751cb63fb88190482202232ac7d30fa209043ef433d801e0cf22fec9b913aa424a266ca09047e2732221c24511150e2e1c58425884a0c121c4c3890321110612d81d4880f13d41c943859952029c6054131826204b400c436586ca3af2125c4a10ac239943968e730482039c22184410caa19342fe86170d3e08cc81e8efd099a1194055824b080e0e12398c18b1d0507ae21f81ea81a7034c047472f8ace0ed41e4472d87820a5c0738f7f1ce51cae1cf87108e5312241cf82c0822306ac07781108e4f1b2c392c08f03e91c8e1f48db68e3b0dec19e471b962e3bd419c471987e238fa38bc3510cb638041b347158e2a1c5c61a834b183d1c5e19f8341184d1c568248c408e2713cc140852c8e231564748470f823a139c76a470b87fa19aa384c3f11c711c1e80183e48e0b0fac7a2465983ba1962199c6270c8e0cca37dcdcb0c36045c05384651f4e0fc46e586fb0c42090c79a47039ef60c1237fc0251c791bde37b88fa8dfb0fac01282cc8df7372c0128f608df3021421e8e788baf0a4c042853503423d6a276c33b08e213b429644a9876e3c3a235c4a906061bcc1ac846b0bae05d237bd03b11d11bd635b860b0d66194438946f389523fb2378c43909551bb610e90828dd712541f246e787e20d2c284857d0cd107b60f6853d1d251b962788fcc8c0b06f43028f068dc712240618b2c8dc300cc7ce46df80e211ea36ec6d502d5068e0d18e2302d11b6e0c181088db3154c2a484d68daf067401e84939c060a6a1ffc3ff0fb50046008849289eb004427a4575802215d236ac0111d6512ae00884aa8da7004473546d1802240ca367c0111cf91b360088de48d97004470646c9802237c2360c0111bd51abe0088db48d3b00446d940f3802203ca00cc01100310f9600883e48ce7102478944538812114c2a084c68c5f067c82f42c780460b1a0c8c1910aad0e5613883948763))) (q (ReplayFast.packedGroup 6 0x3c1432786510cae19c40bf8dd099f7105c0e34cef9b5633fa584c549161133b640c807111f133ae2048e1a99670a5c14989b2992b28944fd8a1b07c62052585c567076a3252498cb911261276e0cb86f88f232dfc3c880d0929b384418e494792ce10244b449439616286413d88f0840f004c1038f8091d7250c31f8946880f40044a4426b84d6101c46e826911d5101e137827513b50ec61d89067080d24ce38a83c3185d1e2e1af878a911f24cc4a6433d867a0b9a434c9c3111e039c43441b987f206e2635c6e5084a14a262fc33f19f529566978d2116ea32cc6698d17057a317a275c8b512aa2504275894e853b0ffc173425b80522d620c8c19104b60a72513ca1113a6090452a48f398d623cc69a907118c927064fd89c10482289a65aca39140a09044e44c6199aa32d46308d330eb634c2674ccd119b60d146664cbd99ca08946054c6b997a357c6ad8c6b0eb633a2658cb3316fa2d643ad8b4a926f317468f8cb10eb6333234dc4c50d3509ae4a188b704d624da278c9511322278c5128e3b145104be278812e992709044a14c7b802a103c0ec879a8aa335c42a88d5d07da356a2a8c3e707d2357a2a5c54b0aa12e9e1f684371b9a372a26fd04f1c2e0bca01fc01f059a137c01f4a5f94be31ec47d827111b5297e52f89589747341c2868cd68e0740d40fa457d87e215f205bc50b0ed9018605b80608a8b15342a28ba280c301841c387029713341c606814317ad2c2e585827704ea243a4f0c2e1206a0f640ea86d488b7102422d49d182860ea24dac44f1fb922060ce8c9290d739c44e840bb803202ec03d483d8fb21f0c3e887e10fbe39ec3d746498c9220f239cc86b110112ae1a18ce080230044255908489eb155c20184f481a303445c446d583ea1ce439240bb8daa02ea266c9b509991be62ad86f88e2f091438b427f84fe3a924d5c56b135507362ae8eda811b02340e6438b80c20e2a235c0e708d5002e012800a8f030664731474f974e2782211c7810845098e3a78262971b0a5c5c64cdd83b2321a646ce970bf23d62256c685079904ce72a84f102663e0223bc4770be5081610282a1047a1b2c25649b5848a26d22b4c5690eb11c9e5a38147028a2ed2104c2090e4d2e5e5ed8cdb03b232324f7c9a113de295471d8a50968f301466a8143179108ee6d28cea80cb019411d47758eea346a12fc42104be3a5a483c7d912b625144b3905307c523be6d38da911de05ba391c4c50e4515562a3855491db020c5a348d391a6241c12088ec96ff2dfc6ff40b3816604ac60d4389869e2e5a1aec35f06ba0e2264ec3eb1f0d05a60d38168982f1b8460b4b4f85d22d3a64cc4a11f5d055e0798156992f157c22c4c1b9c3202cc1ed8406972f0d2c6094b1f98360d3468f46f78dee2c7c5cb824704e61bda270ca01146e09e447b448d8a9212321b5c54709c1057e2aa836a82af057c0ab819482a309b40a84c958d8214b25cdc90511da1f241f188fc88f313c423c420b960a2e6c10582ef187e2fce0a08bf298fb116c3ca4c1786e20b8a5d0c4751c312e6e5bb8d1905de34c2068c0d117412e665cc8b9a9743352c1a08d5c8ea71d4c68d4b1f963e28125c4cd9d1aae0d146c44b7f97422dfc1a08b8897332e641a58c7c97332e646aa4325864a305a1c7c12b071d1c9e103872699270a648444c8f862e430a600c335089a30022aac54d0aa615542594c7d8682351a63dc26f04f627a25cac27d20fd11065ca8d791a8a0bb46ae405f80be1102637d0a10225312e5108241137d3126468824111f100d601a801898830a847304c3d925225a412089448347035c0d14c3b8d3a387261ac78303e930c603c869c9113042c44449ab895e3dba39fc243135516b64d181bd13e10da641c8941126a09b44ac42f38e7e16b2128c36904a20bca219c34b0a1210ca3fac1a10fe930b64e8823f141d0416082816c8ecf1d9c4044c2b90b23ff44a64c29906a08fc4584c239fbe34442868d089843281444a823f13911ae62ae86b8983f3ce44284c1d9fa2077c3ae4a5f916a09cc49a4433886619a23c2c787180e1e14608429d853a297c7c84c03903209143da48cf80e217ce2f988cf107a090c4784be7944e223412289fa97bb008c7a440658326019223bc27b04ea1d52236c47708da088a098c13105211a7e5ee8c8f03ba3472263c69f098d10ce6e684329113409403d487397ce222413888728ee3326c3b88c94980311d419a469b844e1a6a5f8c3111f252fbe21384fe97db10c45144beb80ae0a7434e8dd2839b07340fa438987120652200cef505c23e8c200823c97d33db43cccfab0bb10d9611c8365046d072e0e5879897cf09dc134887c97cb155c1ff84bc826f003400781370dc12f8e1508238978b007c0128b1a9783303c5ff81dd1769273621888ac936327344d88bd88923406403d448b912210c444a43cd89220f342454bbb9e0637b47ca46138c261a345d54bb983e6108a5dbc53d1eed2eae21884568b6717ac2d943df87be10ea462c6cb03e91e66047837c8f2f10fc21e88c48417082c5f38145176d082e0a38141184504b6096820a8857154c2154779a0261de482a47158f2e1c541a78798974f15542a584d69747107428e843a8a3f147c278842506390e261c48b1497273f1c5c98fc71f360d346ce4b9f8aca1daa2d6c5ad1281) (q (ReplayFast.packedGroup 6 0x137e6c886250b1a186c6dc82ef07f200a47b68f67193a3c44476804089ab0bbc84e44cf899e05140a18be0899f2fcc69844b9804200740128b10896f42443538fe2890b066c7a6447f967212e41a68d9288d711ac1e98ba688e715f41b343a787d61194286834b074d11ae1f6848f0d323812211c50b07da105c7ab867b1b7e045c2328f5488430ad438543a7891e1a64347438380520bbc7db436d993e07645fa433d90a221744458895107e181443a433798d60c72173cea710ee078a0e9c52503a50a7e1a686fc85030fac7a0426b8736133a12fc5670dc909762108e36811b1124046420788d608d2005c3510015074628e851e830f0e0c8438f0482cb10046c240fb8abe156c51c4011884203ec7a1851d03a2159c008850481f7108407d8b9f030d03ee09983c70842059471b83b50bee32342fc80fb03e61f5c290873d0ad10596103813306e20ed40c38c8d03e60592103c13306e23d0c0e8cdfb030f04cc0fc81f306f205962b385f7084212cc0b284b709e60d8c1e3871882bf065c0cc819b0f6503ee09983c70bee159c21083b50a5a0a046468f81053e03ea099c25d030e3d643ce8189034e06ac18b856706360c4c1858133040e108459785f709aa09840e881f304be057a130c4f3050a1bb429642078026081c7b98f8084bf10b4110821504362d143ac82d104be20a426f84eb0eee33b45e4425fa06e386c3bc826b0abe10245dd87b11a01057e59785670a0236ec0af825f1b46263c17184f31c6600344f0425f905236ec0af8cef10d2205451288f513f601a450d425d8e5e3d6211dc35b067908e63938b4717aa050460541d38bee1d0423981f304bd059636084b2822b00a400f83ef1b220bbc1fc861b213a3edc1438e0f1b7211440ce86a51ecd04361758584809b105c02640f7988a0b3c6138b2d1b222ff47758c1081eb0dc41b640f380563cb479240d982e20bc2057c92f0e05015679080af1f76015408680d880b3330c5a98cc51992118c45a4055862a02bc03d9019035602bc03d80552032085410d85d104ba088407980590bca368c52f8a5480b302bc03d805300aa4064110811500b2174410a81f906de07d42a9854f08fe0c6460d40f3815e01ec80c8115015e01ec029821b0ba2022417383db1bf60dba057c165015e25bc110815b1e42054c369819501aa08540fb80f501e6154c2a786cb08fe03dc03c801881ef059407b830d016503ce11080af02b63c840a986d3032a059418d8daf042a086c0fa80570d9a384407986e101660c545cc8a551b4620e44a840f582b6054c10a821b1e420cdc13181c904c2108c366854d0dc2100a057c21b1bf602bc0fc40d181ea08da057c153042a086c11080d7015e056c79086d3032a03cc11c826101aa006437086af01b6079c0b28139017a21cc6c687a10db207d4708909b183622341d38775062a034445981d303fb07f411d8d0a83fb07f467c834519c907f66d2834119c1074e52981d314210346068853303fa14342858cc718e21d6c6cd41fd83fa143c6af8bb318ee41c46d041fd975a31cc45c8d9c81a312fc5bf80d1184207f4242850f18e622e68388d58890b367c6af833f1b1d07f61f4850d0a16121466381fd18e11dd616784410eda094428587910a67274c11f8a10874f0e9c1678014874f12fc6308533074e1e243ba8950874f22cc18a83a6911b0d7c4464533862a14cc3a9834b126d2236167801510a2223424588f319d121ce790815302b602bc06b86d3032a1526079837886bf21cc58342398e960de2057c6d300ae02bc2a781f4815f015c36981f500ae00340ad8f2102a61b4c0ca80d7042a08842a985491d5208e4057835f08fe0dba1d3ccd519a2333465083a7199d22de04d8e87020d22d600f86e69167308c66d8cd50a123362458c0231d8922be0538889828a20d61a6802d804a00b23e1c37b01711dd65f68c9484b7096c6284719884240840ea46618eea333226ac4dd09a9152e10882388a8f0f94365808c81f703ec8104519821a1242256cdcb091b12b4310441f86a21c62086c10d11110ee66578ccb16ae313c83882cf197d0b7e5d48d5505de365a0b6c547218d025e0d0809681230b7c0488f09078e159c1dc828f02e205b47568b09024a064439288ae85bf0a3c16f436f918a07e216fc3b901220c6c0b8409181220c2c16f430f8f16065216fc091051e3c241e3856707720c3c297830d09de107c0b742198cc20b32093c74b0a51024672c8f09078e159c1dc821901220a3c28c816f106a049c110848d1d521f0c0fc429f83e60a7a048c3b902c60c6c03c854b0a623ab478e88b101e60dbc6e9902305be1b4c04848b18772058c18d8f090a6201f424c8378915f38540fc4835859e0c723e1cf8103e91dce21e843f13351d5e3ab8b3e899f047c70442f185e220d42678e8f1175133e45e88b5099e1dcc45f44cf916a22f417888350f86295c4588e8f1176133c45b47738c7e22da338c465014e1dca178c7c3117222cc4578671117622d417888b69853020c21f86d6916707dc45980fd19fa091461488bf013f12c42b5809e99fb19c445d88b50f8607dc45980e1145a16c4308851b117919c633889ab117d19c633888b498fb091463e46718f863bd44588b911179195e0ce803d0ac209147058c14857f021435882bf0b3105fe25084e50656) (ReplayFast.packedGroup 6 0x19fc3548aab1ef2097c52042d587862b42155c2550fae07541e08f690c6e198c83182cf15a60f041de83ab147509563eb825505560b5483c82cf15a50b5615581d50fae0b541888ad085ab0fb41e0835115360bdc1848ae31b7a142c16a42f783be0b5610d8ac285570b3c12a87d703aa0fb4033800107862b4c0118ddb15da2b4c18e806115ba29ac17582ab05ad09563eb834b06820d3c16a8255059e2b3a16ac34b059e2b4212ac1d50fae0e5c0338255059e000456580610639095628483bd059e2a4c16a83a50cbe15cc12a8a6685ab051c10d8abe84ab0f047b58ad483ab00040ea82cf15ad07560008af30fae0fc4000825515be0b54577806115d20754318406186b60b8c03083c70d990b5600087d707e20d14318832f15d2192c184862109f22be212ac00115fa008c3eb800106ce07561a583c315f100161848af080030c4c000885d0fae095418d8a7d03aa2a4c18b8ad3203a18dc319864b0c5200145678341065d00161238acb000a0b5456a4005848e2b2c53382ed15a9000642e82550fae0fc4000863120e60d141a583170fd62bb40028add048f3c7c1ad83db05c100161748af68003217412a81d506361f5c539800106960012000c001000b0c5c543400187820ef41df80010c3618842b986270c8e198c17c82f7065e0e8400283cf1506140416e824714fd00061f883c1077a0b34000821b05f229ec31b850d0cc620d242ec25506260c6c3eb831715a20fc483c86311509095618587d706362a041898acd03aa2a5c12a831715c9095627c861b0ae6095456d82d714d1095642e834b09f2186c323832f15c21404571824787be3c7a0eac31306160c6c3eb83bd03aa091c566835110d1091e3eb831b06160c4c43983e903aa218443b887307d20754430886c83ff0ef480741d587820ef453e8a8106a20c5c6e58a870c36188408b86270cc60bfc17c82f7074629d40228411028a075453d824704aa07fc53b4873951222341de8873159a21a618b8dcb15ca21a4310488d86a221de1a7831715a521ce43683f10c6121b61de8317203a41dc5694869828641d2430c3510c6121761de84f90696416a318d01d0c623e0a1b3c2e906ce213e6ec82d4907f0dc42b5906c906b0ef41d047eb86960d4454e47d794e21f5c581831b06260c2c5468ad915d64074313861b1b222c023ebc7d7085a0f041de8a1d04be288c50f8431129d1f5e5808a7105de0b3c56c47c780461e9e1f782c885af0f041df802b05d60b5a309c63120950fd62288ed31ae611942dc866b07ea26d2094c55305c21b240948dfc82ef06840bb45538d9a0b8a084c6130a6903d6084898d133e158c07a87a710c208fc4bd87eb033a154c00b89a3122e09dc29a84310f8e183c82b8481176d1f1e2a980f50f4e2184084898d047e25ec3d4c4b10ad6135a084c1090406154a084c5531b1a231c4d1899f0fd61e9c430819d122e01c437c899681eb265c3f580850f4e21840ce8553132200f42b481090b3a16644ce85b10c7a267c7ca8a2d05a2036c07a47a78aa6430c1bb891713221fac03e88c7063201c418887608aa726843f58991132e02143d388610aa6267a3d3c9a11322265c4cf863f1d1e26723d1c929047e214a3c6c3791f251e2e7e08775919e1ec23adc1f90eb3112c0fa47479296213c4a48b9112451d06178819b03321f4a28ccf210a311cf679090208e733c8460b429d9e420a72393cf210f151c667908c0089eb3c8427a435d9e420d720abcf2102ad1c4e7908ba088db3c84236470b9e422f92383cf210f4d04de79081368e073c843d445459e421512376cf21162912ce79084b28dc33c843d146dd9e421cf2369cf210e8d1b3679086e087ff3c841ff42bb9e420aea20ecf2108391b26790898e816b3c8405a46a59e421b222abcf210aad0656790819489a73c843c6430f902a254403888f482b73c8418741539e42054c57f815b0dc106463528191095217420c8c0571772088410e86a509a613440c885d1020b069c08246a589363d3c7c8821d0e0e04a42e8469984822342111c1fb090202f4111468384360ac2324c95711f2279c51a88191d0a264a266c34d099911d640a8a2513c623d47428990889b3c8422684748c07215c20488548c03251c4a845f9810a3ad22c2c58512a917de49a807111b5176e7c8894c8b0b01c447b457d8fce01c44614203835a080a2b4c19d1d19154e21e86d68a9b2364178893f111d02de22080b7002914ce0cb8fe48a3f091481e4507892e0f92282c1ab0bb5140e053883488d7142c23544b7896e0b3c60944b7963a12dc60c44cd869603da25bcc0520e22fe223ec47d136e21b4120888288fb30b44504473898a03da238c049082a1b12223cebf1d35012e232804a88271194362404b8836012a001c1030286000a1f9c4cd0e7222720afc15f0f8e1922165c3eb1d850ae62388f1e84a70d6c79f40d5801e035436e41e9857202a47a54087856600ac17582ca804f0fb4232801d08e6107c23e85070a06186c013861c80970adc02886c4804f1c4c3848197022e07fc08e8fa708ca029c0d98351004a0acc0438253082e19ac01384b707e61862013c027009615c2043c4a3052e037c05381b3004a0acc30186070c0217ec35081850d0638947f1808707e6113c20981e9088d13ae1678b848493076c124805119f5))))) (q (q (q (ReplayFast.packedGroup 6 0x301a000c001181e0c5c020400180022ed418c804080032c6c606802307de0acc54882ef1b22186c3128db90b1a0fd404a809317ee06bc1fc84d500523d9c7b68e0f0086037c25181e7000206ec0318df7181217a42f680490bf606142b880ab0465000660682ef17ee0fe47078d910c3636e47b384a3004613542278451035e0fbc1fa80950c3e19f431285971b7e019c21682b300820e5c5488bff1782105c02381c704623d5c00082f6808301045da8419181e02c460281df022902c658d8419181e01045da82cf180e008c606847f0f4e18942c6861b1b720fbc605826707ea2fdc04a84d500523d9c7b6804301be02c47c28df70b66041a20ccc0d0616302458d842d00822ed41678c0718162a4423f8bf7058b01246c886250b2e04fc30d86271b720fac01183f9005213547e58f671f32383c143855f0126037c251843f065e0e0420c82fc822b010411c80d880830c6c18a8c07181e0104606848117ee045458d4041862a301c606847f181e0fbc3c282c50c3618946dc858d00822c6a23fc2ef163501065e2804087ff19dc7b543f59f962fda1f2c3d9188101060338c0d17ee00a47b68f670082010c0ce808301be22da1e7c867048a1cfa1e5c87b13bd0f060708fe883db04740de81ec857f03840ce803d057d0efe18b852c877b422c09443a59dea31041bc43a387e22c621b0c3610e15073e0f881ce874307cc7d9400180020fd21c4c00109bd009e000802682ff00040bf434580022202198c0010d850cbe0008eae85ff00046e240a38002028a17cc0010c310bde000900a85d3000478c42dd80023bc216bc0011d95095600085c4843300042e34185800206120ffc0010b05075600085c8830300042a1417d80021aea0a2c0010cdd049e2b2812682430e2458f4077967211fc2668c3680c31b7c0be8764800b25643f0803d10b1000603081ff00ee299c03b8ab5000201dc002830d0636085c10c8acd15ae2acc113904b0ba63d9a030c0050002088412a821d061a0c6c0a28ac7153e2bf4030812115ed05161778145156e075455e414585de000410e82d703aa2b240c08061028a2be216bca9715820184572814585de0fac081834d028a1bfa090c50f024109565368001000a08741f58a650442085c52e8a610632029c4448a6a84330b3c55141ff800a0c5456a41d58c26433a0c0c00104422a8203bc3150009018618c800583020c240ea80611536018416b81d5000a0f0403b82ab043223f203bc1ff00c206040028f7904320b5c03b80051c0a188433183bd0746196455641ff83fe0c2c0c041ff95e6018616b8181000a01dc1de82e903fe0b740a183a30cbe198c323862104aa3814185818115be018457742dd8302075403b800109020c2c5478aa114ba045454f41ff83aa07fc54f800500ee008c1e083bd077e050c1d1865f0cca198c2b985ab0c423e0c1e582dd000e0332174ca6b05ae01dc55d8af70d1e3bac55242d780ee0ba41a68af1068e2bb416b8add03fe2bda174c1d500ee2a7454d833f15320b5c54a81ff153d0b5e030818083ff01dc1f5800500460ba442782c8830306040ea800500ee0ef40ff8ae5152e050c1a683a30cc6188437e8ae683ff0604002901d0c6e198c16b8077000a18c41f581d515ee07fc54f42d7800a4074313861b03aa01dc16b8a9f1b22297216bc18100ee0d3457b818100ee36445354181875606041e083bd147506060c083c1077a0edc47f418183aa0004240853f07820ef40c0853b077e0b5c1338527148a290c5c1811111310b5e1e181d5153600140a08ac285ab148c21c83ff07c901de167807715a6001400082d515ae0b5c55f814703be088406c42d7843a000216acad100ee2b4c002800106162b3480e86370cc60b542a2900d0576391a16ac001077a140429283a5028e2afa12ac343066101de03b831715ad01de0028309000209541e08acd1ed218ec2cb80490002077c03b822115250aae1d7812b034e05aa12ac21d157d08660a18af083ab08840004005800200141108a72800b00145444121877a0d3401283ef20b900160ea8a87000a0d34090400594b60014090c2cf14f9001617782d480030b3c00287d704aa00040908a7d15a60d3c02a8a928243000412a80050fae0d2c3f58055150d000615582550242007c17b805504aa0484155801f05ee00043eb83bd04320d1416b86270c8e0cbc18682f91b962ba457c862105fe198c55783a306cf04e42e8434582420aac00f87d707e2186c166421980021f5c54e8219154104863eb800115ae09545698121159a00141868a7c8557299c12a87d705560d2c53542ab86ce09541d082ab00aa2a72155c00104aa2be401282ab06890e8600087d7079e00941d043cf86ce015452e43a1843229ba1b3c00514b50d161868ae484330fc410c42d785d60b5c6ec841e85f31f5c1f882cd0c42198c155906315da2b9456e806115e10bde3eb83f1000a00045458a870433086483142ab9efa412a12ac319000a07561e18a84800b1f5c0ea83ed04aa0aac0118ddb059a18c4310866320c60014570830915d90b561e08a1a800b1f5c0ea82550556008c1f682cd0c42198c831861b0ae60b54002806106122b7416b8a6a85ab008c1f682cd0c42198c831863115ca0f0c57142ab859e0aac566825503aa00043eb83c105aa2b4c28490630cc6) (q (ReplayFast.packedGroup 6 0x4ee7de804e81b3019c06c40eb81d6043a02dc05b039d046e0cf851e816b064c05a41178436087407b40f3856a03ca074c39902fd03961a884ac818f0d7426940b583121c9a055c085147902960528c3f184a0cfc61940a58e6a0d3485b40a384ce37ea043c34f068205240bd835680eb009c2cc40738026015c392406d834206744424051878a40da025c9d910ea08fc4d640438fc221644ac8977126225e2016c5650de2155a013cdef0bfe07b2010c44d067500767f880b48017009c10e80270442000400e8313003e002c185842d00da028c11c8075069a00b463f81b1008e096c01080a7042e3282010c2b3004215e42bd85710b22169c30d8073018e00f4163402d80da0764641804b03b22aa40168c88804f0074189800b004e01d4005801d004e01b400d801f01462e5c185842d00a20d2c00082150086012c0d98465010d028e66e8cd4810f0fc415982cd0c361884342848f0a0210ec208866b07f22e8a028c027172e002c00e806d003e0c2c21680bd1b9608e431285ab0cb6010c028804a80db2cec0ec8b5880a3009c5cb801f003a0c4c0058dcb0c42198c3c3805118fe321c28689d080a300a40138b97003a002c1858dcb0c36189c01182b303b2423466780a91e561f0c668404b988e07646284027803a0c4c00f800b0616086c00087850042009c0a1813b00da04f46728c8716ca33cc685841b1b96186c02581fb17120e2462c404b87e20acc0008ca9036a3162021cab1169232946548cab189a00b617782c4804f002c00e821b00020084189801f0f0a0c2c1078027005a2d6c66f8c8118a6328c15b8049036200a41f0402d80020084687802d00120294053838516923134655813f0711009e00080210f0a164c2cb85a70c4a03340538385077213e4651401f862e0072005c01d062e013c00e8313003e0c2c5ea8bdb1796002c000821b161a08545eb8bc9074e2f1a005cb0d17962f545e78bc317b6372c30d862721922f44028841b05fa0dec2b9802506960fc40d8800b07be419c11d877b179a2f5c1fb80871c960b6a005cbcb17aa2f3c5e18bdb1b96186c31390c900a2106c17e86210d0a189453c85010eba009c1078bc700161c22013cdcb0c42198c05e8bd5069608e41d4401f86262f2c10e8bc90442000418b8bd517ae085c1f588af178d0076025801f003a2f2a00fc04b161a028c0258bd907de0acc5e184170362007c1778027178208841d98e4107f200a41c180e501d208547b68bc7037e1194117866b0d8a161c05583450085009e05182ef0096009a074c2ef003e0fbc7d440e58f323d9a013cbd91362099c10e820f07662f1c1a8802681472f5c025c9b1009608741d9404b8096007457a404b9362083c1f880230566012c0ee8b3b18f206cc2328c891b22186c72083f909aa10bc335404b995a119464581b116d20fc401182c3056634347e88e4117d20fe40e08db0803b26c410e8307041e086c72083b3000206bc0258bd9161a2f5c5e78bc3178e41641f6801d056e01440538412809706bc010804b03ba322459d8c791906029c23282b70145012e0d78b691a1a322c6568cf507d2029c02540e38ac2157c4a440d9817a0e5c0a180d880cb10ac0324007822e36e41138f8d000e06e2051c01b07ce11c2050c0850ca20952045c41d1c6e1cf47c081f31372065203acccd03b23202027cb631a02315c03a804f1a06022c0508075009e340c18d8bd315720b1418b8cfe814301d40278d0305de022e1898ce280eb33c403a830b1a0501d667880751bbd013e20a804e80eb006c67880750116028430d87a71bc1028667883f91b723db40f38de105663cc4050408b99e2006c55c83d30116338c6c8909d0c36113c6dc80e51eda07740f380a180c63212045c30719e101d61778de0809f01d404582b707ce0fe401481af01c6338c00f82ef1b2240b4707828709aa186c0ce84511b7206e47b680df01063a8c0508bd3068a01540278001014615c2050c62700923da40508f9481c70c545e981df19a608741078ddd1a09022e03a82b707ce0fe401481af0b9a188c6c88ce3062a2f4c00d804903be15fc669821b041e00040538ca680eb0adc1f383f9005206bc55c80e907ae173433685910c6a19f43118639086a36440dc844f19c60c545e9801b0092022c7b48f270afe01d47d68085064e066408f80e303aa1912074c3e70236113c21a86810c463644074411b95720394074c2cf19c503961fc82ef1c1e0514074408b87ce06bc1768ab90036012407283ff0116111408d80a10cea19ec7b28145086d028622f802b056a15cc313857107aa3c947d680a119ee0d4c38e4145893e138c2418559028a3e9208dc04900360f9c0d783f700560bb415a842107ae1b143368ec91bae161c2c786350c7215647998f0d1e4e3eb40dc819d0236139417c40e580920ffc18f8321003606bc1fb802b056a0f9c2068f6d0c5606dc22885d90baa36e431c80e50b1616542c0867d0cea19b47998f0d1e4e3eb421b8f65094a0cb40ce811b09ca0e040c3415d997a0894255415582aa05740ca43cb949e047c3b2431186e212a217bc8a9146a00f44174233853210fc17f41c780fa0bc208ac9431685032e1e783ca80a7015c029875a808300741138103014e0102058cfbb0ba21c92020c0cb0b4a36e408b83d11ddd000602080010622) (ReplayFast.packedGroup 6 0x25c44180ab032e37ec13e820300ea00f40c9855b029a24e44ad8295023a10f404282bf0d62258c2cc837102ca0ba40ff804f045a24a20c9c96b13e23a1405a414d8ab601c42188e9f016902ae6fd827d040601d448482f1025e237a04bc159015601f4178907f03ee242404b80f4825f38ec05a40ab815601d40fb85e501ea25ac4138e85172a27c2016c4f709b2432c0168e26815741fc0d4856d00ea156c52b90c303ee03d421f809712521f640cc80830756259400e811f09ca0dd45c68962812f01d421890c3072e0ddc13386ab0d121a5c160848109b501d604b89ed00ea28340a6889f015615ac097890510460284512803d0326294c2ae8e5e832712642798285077e14aa04bc12f120a028403a8a0d04ea053444f80ab1046025c5298499107e292c0708a25007a064c3174075829a227c0558823035a07dc07a808300ea00f4512414d815604bc4828823014201c48618397044628347f5820113da04740a642238156430c1cb80a1025e241441180610aba056452941fb8e960aa204bc823141a14d430a85a10b8204bc482807104f6066408e8149012e03fc2eb8a3c815704bc48280a103f609ec4118071033202ac50681f701ea020c74e8599004e3fac4f640ab83f604bc4828823014201c40cc85350c2a1684055809a83f729440508a53044a17945068561044607ea112ca5314a2227c1128e691419089641186571449088e097890510460e5c1d683ca8327064c3c4412f844608945068a25104600f40488a530aba08bc11d8a4b01c2092c09789ed04da064c73f424b944a089450688230122294c2ae8df9139d08ee188822f844a283451288230cae2942112ca25104601f444f803d033a028451e86b10b3237bc0df89ed209a02d2111c07d113d01d6411856d1b1a0ac448280a104ce09f4351807513d9080613d85e514a505364118199029a16fc2cf8e9d016907ee03e890503f6208c05080ab0dbd07ee2b090c314a1025e50680ab012d064e52b81a105461e2444f824514a207e42588fdb047a0284333819303f608044f682690d96005c0fa8a530376093c0e6420791ae0bc20f6cb93088212d41a8834f216211043ed84b483b312641dd874b051e1e820eac4a707fa0d620e7c1cf169e2d4a0e7c2eb05de33020a7c39f00e2053a0e0cfd30382158c23e84fb187a01f446980711e2a09d483586110ca2397c74789c1039e272c3fa8a3e839f1024176886b1499070623e81ab0382283c4e0872f06e6281c31f8a0a8383283c2af8c3d08fa13ec5138431038201f446985f9140d070621e8a06837f15bc0d241b3924e324c4af41b1906220743f787cb0c0a200a0c3c39f0e1d017e213805e82ff0474273833082f73fec3fc4151946a0914500412f85061af207cc4e702a102864aa80a110aa03e44b687dd057e2572050c1c70fba06644b380f912da1ccc05089771cd2159c1da8159129225544ba895d010a0b4c125892d07ca358c200812f12e60cd4195839b1acd04be09783010616141c37240a192ce03e44b6817b0142252472d86110c2a19443058e2b12e60eac861895d12ea3f9c4aa40a182f625540508975014605fa050c7dd0332259c07c896d2186295c1d5892d12e6257414b8173023e02820bfc96701f225b40bd87dd094225747df808505a6193c32986970c821cac29e832682f706ac4b387dd01f225b406d817b01ce24b452b897502fe00844a4417f8ab20e7c13c8b8b017a043a07cc0f91d1e215207cc0f91bce252407c831112ea06c43ee40f985e203e44bb817f1292061c496823f0be2259a0c3c0f912ee0bc40bf89491cb6183c34b860d0bfe18542e089671fde061a0bfc0f912ee0bc46fd826704fa24ec08e81b3125a05fc30385c108ba259a0d9c2f11bf609f449d811d01f225dc2738267032e06cc4ba883f12ce120410f80c308ba401c3ee8c67000216e4113853903ee37bc1fd891c836703e44bb82f11cf6259a0bfc17f1b9d03e607c8499107d03e607c89668363195c4aa40f992ea0bc406180f9125a090c0d985b10c2212140df40f981f206c411e41bf9cd225220d9c2430a6506c617884bb095e24b44ba80df048639a44a484850c2216c473a8966830f0bc44bb839f12921574203819b12760a442738d731dce088c28a417f83f60804773893a815b0c0c37980ad040d051615781f8826f22a44e6885681ef03dc2628baf0206310a07bc0f702062eca05ac1f701e90196174868680b71afc7cb405991ea20544a88a25061e286c4ed8a288043016c6fd856f035a007c1b983770e0239a484b87311c461b74107827d004208741e181f7059e1c5427884b504a2110402c8601098a27ba02cc0590df631a46a585a91a81016602c8cba80b715bc0d6801f0e02043c05a81f70899008683383df097a1c0a00fc1ad0ade1a0c08981ad0ade1a0c2b78e691d5237ec13e801e803b0074010401f97e207dc0d6856f079237ec820879d043a083c26d83090756016c032801f05e2010c41e804f026e051427886491cf624920a2c2df007a2e045a886fb164904de420833d0c062e7200fc56f035a37ec0fb8bf1043a016c1e490410f3a007c0a2833d0f56271c38c89bb089a04dc7cf84ff096505163c7814503ba1d4202dc05b0742228c3768da3185e13c20a2c75716821dc423a40b381660e3a09fc18d0da5))) (q (ReplayFast.packedGroup 6 0x2f6262850901c9025618d8b7a805f089c01781b881270acc6d687c6809b073c65d8cb905da2d32022c489047500fe0ce827500fa21fa00bc045009a025404988f71b1a3f544488a010142005c51b82770aba0c4440b8a2b143e03840428269007e11ea049c0a1002e28dc026889100ea04e40494045802e28dc0268891012a01d402288f70186065c1cf8001017a28046fd827d13ca35cc2de85b10d8e087c41f8a2a817b005c51b807511ee0e7c050855d00c2205a022c3b701b602f40268891012a3634500819f002e28dc2ae82ad0c2a18442d88293034e3c3c1b88a2b102e038472e81510089036e0268891012a3634500819f002e28dc2ae82ad0c2216c41db8f0f06e2041c0708a2a802f028404a84990ad60ed400b874b0a59005e04888170b0a39a43a4804d112223dc03a80c3012a1264142883f13ca28ac08e80e10b5e005c7ea404d812a01f4861807501b628dc1d5804c81b7056404ac09501a228d406d88f7012a280424286150b42205c0cd8a1f010a161404d409581b623dc04a8891102e16140cc8dfb04ce28d403a85e51fd628dc07d89e50912061a04acdfb01b602541458a3681b701f406d8de72071036e51a80751122024451b8489009e0de407f8dfb1402067c7a880db094609b44e28fef13c903fe0278379012228dc51a826701b60a2450040db80ea12241018ef51389025603a88f712aa024e13d8197102e287c04285851bc6053a026c8f71462047c50f8095112201340498a010cba170c051845c812b23dc1ce811f143e140440b8085012a16143c0409584ce41fc270409391ee28c428b832909ca287c03a826b1456024c13d80a08127065c272811f08ba16ec2e086b70e5628d41b88dc9213e205c4e280db010a0a5c10c404d91ee065c1ce811f0aba09e472d8615102e16840428b8b0d6203fc1c6404592aa09dc2ae847b010a287a01fc293033e073430a81a7076e00a403386110b6203f42eb8151023205bc01f82f70962152a01fc19f048a041a014c0bd01fe0542012c27912c1006607880188037076c211400399ae34b41678d1b0052006c25b8025007e2f841e18d31069a19a431285ab00062de201fc3191a6200a41678d1b003612dc012834d0cd2186c313830d1a52019c1f780451a6e09fc1418c9121923cac695837b1f76428a014cd35062e006c25b831b099e05c41678d1b1a620d346fd8b9a80370b3c15b801b00aa1da4696401b96f20adc69a8c63005201545f0801b158a0bd401f8093012a0c1c68d82b307de34b415487c7050e186c0808573055e349408682d9088a033c2e781dd00990abe20083c51bf605cc110874e85530c1c6968015055e10041e283c71bf6070439c89ab07161b2201fc2a916f20adc69a8c6300520b0c1f7902d002a0abc200803f01fa37ec3c942b78626346c5bc805517c2006c1858c63042a08846948029196e34dc02482bd1a5a349418b8d31048e1d4c2348d2a855f005481b83091a621c3415c875285530c1c68d42838ba209fe09c82170a0632da022cbe100aa12dc0128351158a372c30d86250c42189c2d5868506360c3469a8d29082a002417d8fad063234c428484330dce0dfc1e6843d08c2157c17f4009801201146ea807a84a70904495422f80ee07020b6cfbb04a505ae1bc8ef5038103ee07d8a370ab228d20a8c067012605ac08c81848213139c39540d183f201960b98fdb00ca1b2c1548a3280cb05cc046844901e21b3c00c82b10e4a072c0688f81042e05b40b982af0d7a0a0c77a8b231f86019413f889310fe1ed444888750916068408484e7098a1ae2032c15101f62c8c0b986bd1f8609fc218822f00ca0f8c6014065887a280c4fe89d9192e128403242af82e603c415782b0856b21fc3da88911116122c1f142b18032083c06842af82e63f6c36582a982e602347ed82a10a8e10042014283962e0854282427f84ce1af441c417382e620a413f807d189109fe0b9872d04fe0214625427f82e61cb481786df162505ce500872d02e632d4154827514062c4c13f828282e720a403e872d04ea0abc1da89f91402280c4d984a310521cb4042809b03561cbc2ce859903820dcc328863d13fa395c073817306ae0bd44ff83290be90abe3b38940855301f441442838df227e213fc76700e21a6213ac199034223a2134c1a10a6a393c358425b8ebe409c17790b084ab04740c2424f9dea0ce4333424b8506384a097cb6916b604bc586423b89423d7a117ca21088627e2093c499024d089622d879481c7158c071894a8447368c70386c883270c740c9830482c7058c28c4203854e184435084c88403130426184c505fd07fe02385df038906a61a8846a805b1594016419388520df20b2cfc1009d05760ae8000829b22740618902825f196459d40b596b2050c10d8000815700347cf40978126052202cc09700ea080c02c80ab104e02d4514808303ce0a8c441856d0ad216646f78df7034a16b44b540ab80b20a8c04b888300ea02ac188812f029a15b40fb81a501ea38ec4f5414d80ea0a8c04b888300b202ac188812f08620edc0ce855b0406021437c8f0300ce1a4413f85a10ad207dc278412f92a2258c15f895a815701642b680ab034a2002055c7d9025e01d202cc20300ea37ec13e8059104e1f64097880080b302ac10182a3012e016444140ab8546) (q (ReplayFast.packedGroup 6 0x3e82011c0231036005c01d8a050ac6037a01dc1f7008e2652011c02300762814023c81b010637ec4ac827d0512012201dc023054600de0f381f88047206c00b804b140a146c30885fb0ca2158c01b803b0efe008c51c8047009e111c1b88a2f145202fc4ac809703aa01fc0db4097945228bc11a89c901f631541e1834318b1008e40d8017009628142b18c7d080a025c4ac807f1036005c0258a050a3618442fd86510ac600dc01d877f0efa011c22380a71e9606dc38b8f010045029e05380a91af63c14011407f80d601fc0bb4097802e206c0258a05008e01a451140958b82047404b8094825f01844ac40df833e0ab430885b10db6305206bc1a71dbd033e3578236813b095c148400f801e1c1a040c0810139033606b807a816b050c28486708127146403c8afe809707dc4ca4049833a23ec4f48071052a047416e804781c2037c011ca2f1dea272200dc0171842156c659842d056a006c40489f9007e10f437c832f0ece139c1db81a70496012a00dc23f0fee0f8c4df400980120b3c5ad400980122da418b8b65008e2dac0048b6900360c6c58684f90c4a165c1858b5f0092008c1a583f11eb22cec0058ec1016a22c200dc04716d62d941a5850101262c3427c86210cc60ea44e8814700360002023c04700122da41108001069a0c5c5b24047808e2d94004831716d1011e023809380120c6c5b4404796ce0fac5868f830c42198c312859700122da4110800113a2050c2808f591676002c118401b8436001a004c2c316622d9c1fc81af16b60fbc159801b00aa2f141868b5f082a011c334861b0c4a36fc33585ab01262dac232846316922d8433486250b56186c313800100121f0c7d6409380aa000410e8217000e2d240538249019a0d9c59d404780020d3418c8b6480372cc45b383f9035e2d6c1f782b3161a006c0238001044208545b58b49069611945b2821b000e077c2858dd7082a0c245af401b96b62d9c5988b0d003606ec1fc81af07de298c702861b0c3a15cc6dc86270aee04bc5ae82510b120b641408f2302ea128421e84511d4e033c2f58049082a3eb40c084e9012504be00d842d00c6013a023c04716b5006e5ad819b0036011e1a6804f07862d9200dc19b16b62c3459d81dd082e006c5b3804707de10b47028bdd0bba04bc763861b0c3e11440a0813d028636fc33e81c51eae020c2738dc68337000400d822116d5006e5988b0d1676011c20b8b5b00460fbc159801b0336372c003861b036a083c5a4401b9676000410a821b1692006c00340e98ab212841e080e90dea1444326844f098d07ae038809a83c30dcc74041838812157c0c186930d4e388414d41838b4616dc2b481831459074e03a88830ff6225a0d0c4990aca07ea084c273021100fe0d0803e839f1d1c3e941cb86c2155a0dcc20517c5009e1378026835317dc3ff40e98ab203a20cdc1df0351035e06b8c3a830f134c7f8870682e3408c1b7416f81a21e2c2f98fc1019609bc3a24077885a01dc117800b120d05b6291851d210a141a0acc8ab04e221e20a8c08f06dd04b68338f59041210ec09681ca829f02844718071100504e602c8944821b2f2c5e68bd7161a2ef41f5810c802300447ac412182420c9208dc37d03160c5c63641198f4a2f4a088cced12ad03fe12082028173156405c40fb9dea1c6c127837881cb11cc00040d981ca1a9c3fe80d9106620c42af8fb91036102441840e58ffa036441982670c2e0394408903d0236066c3e0807d0f9903963fe80d901ca1f0414487cd01be1f042db8e75104d03964198831003e0dcc40d80db905618fc41040d99066090440880d910621a4c0fb87f3087e20cc14d881a81b309f440382890f9a047441887e104ce03640fb87f281b318242f781bd049a07aa05cc4891705025614a8254805f04441714007800e0b3c5b64007805e02545878007096e03645bb83c316e9001e10a8095161e008c1108b7d1696001c5bd84650dce2ddc00182c319620f0c81b400796b208845be8215169602e45b980db000e186a05cc0fb000500be5ac8095161e000c0178b3d03ba2dec1858b7101722dcc07284b7042a08845a58b7d01f71a6c59940e5812a2c3c0018705068e02a430d833301f502e604a8b0f005e2cf40ee8b7b06162dc45ac800307d6036c30d86271e560dec00384b701720c5c5bb8b050a06039205cc4b716fa1bec05c8b4a800f000c110821516fa2d2c0038b3281f70c5c5bb40db812a2c3c011800307d60b0c16482cd002a40dc18b824716ee0d3425b402f96b202541618b3301b62dd401780638ed20c2470880631ef20f1c0f88391070e1b72017c00307f20254587802307d60b0c5b7801505920b2c30d84c51b722df401780e5842e2d2a06dc00316660fe416181bb012a2c3c01183eb085a07842f1868901ca036c5b7801505920b2c30d8c970ae610f416c40db96b2000c04a8b0f00460c5c5bb8f590a02036a072c2c3062e2ddc7ac850100062ccc1fc8b59012a2c3c011873b002a036e06d8b7d07460d2c262848c81b715140e982d4817b10c400b4095812a036c59e800307ce2d6402a84b706320c3418a8b7716e22db414f861b1b72189c8648b73017a2df410b8b331696140c0178b75027205b45b740db96b2015425b8003062a174418c831b16da04e45bb8b7b07d6140c5a5821716fa) (ReplayFast.packedGroup 6 0x156424481bf10f2056427385150d5a37bc826809280db029400888ab00ea0284030806d110a073413b86110c2a183c328860b0c861a5c03f88a709ca1c444548311002e22947e7832b0dde0d5203fc2770aba0edc03a80611136021403f88a90b961c4443c853d1d12395203fc0611136021418880171f9e11ec191806705ea01fa052c011115601d40508061073e0e6442188a7113602140528013062201b444280171f9e15740e6827708f6185403386430a6e01fa052c011115601d41cf88431bce01d44548061002222ac1cc88a7113612242ac8085073e210c09583970142221413b847b01fe019c4378ebb05563ba42a5409383ee218a045cf1b08ce3b82030c08b0f5a1ef43d780110f82018413d87b7087a029400987bf1f2e1a2434b8092814b1ef43db843d01161eb43d780110f8209ec03087b302be415a049c7290f71022e00887c11bce024c05283110115029600887c11bce1ec477a808a81271ef43db843d1bce1ecc3d780110f8209dc03080c88117140404580610f5d022e3db808b0f7a156c3dd87b30f7a1ed421e817908b1022e3d982770f5d01fe15583af016501de0cc8dfb04ce37ca02ec4a11ffd016e273811d052a016c116822b030a404202dc4e7052a05f4024860904523b9a02ccde90d2101260cc817e805f01246d1401d835a15bc1d583c3185e07dc00e401380260f0c00f4013859e15bc0d68dfb135601640fb8701043a1b640c3871480230ed400985671bf600442978eab09de1b0416785db005e0f240c5875a805f004c0088eab0ace14bc27782cf0bb61b046fd802f012202240498567002600442da80911f7613b47558531092e14bc277805b041a0b3c2ed8b091bf61b540fc402f8a62074418e805d0eb5004618980910636004c6fd81a10872016c0fc80a700ee00443ac818f108a00bc069816e805f159c00981a11bf610b421c805b00ee029c0fc80110eb2062c1e4807f031e21140e08091005e0de42f980cb0aaa09bc0b68120805f004c6fd80a703f200442258c348023004c0d0843900b637ec03b81c101a207e4053844b0ace024412e8011026606ac04580c701d600bc71180a5002a0984675877880ef004c6fd81f9014e0f6c0f38091063601dc0058011026609740458e230356056c075802f02ba0434128830e80ef004c05383db1bf607e421c805b0616024418d81a105e201dc11c808b0eb2063c06983b106f200b470f855502da07f2045c3c7002637ec0fc856704ba022c09f8010814f10e42838b0a8117022c110836a80ff028407180d103663f0432a843d03c202145dd828d05a6094c4754077802637ec0d085671d02059202dc0130342159c59783a51ec5004e145805b0026159c0f083130a42149421686c900ee099c10d82510f0a325203bc05b2186004c21c8077074a07040b9856703c21484364821b002601dc18985250091016e0098077012210e405383a5043601fc02d816a814f004c21c8525173d01de00982cf050a04cc048831b0ace0f240c58f930a4a0514828837d0372086c03b402d8142214c4a8896903061f62009c21d1cd20b3c2b385291f1e097c016831d084a3de4009872503f100b62b3802d0a523e3c7348259186a07e2016c56701220b3c05e80b5059e159c0548499005a0dc405340a9816a39a40548091017e016e02d80d0817f02d416785671dea0de40538213166902d61678e690152049c0b58be7038210046d140a98ace024416780bd024e01fe16780a900ea39a41678091000201fc05480b50fb2202c3e4882508b63c52054c0a9000102d6000807f04ce39a416780b50152074c0c18a0e817b087c2489019066d02d62b18267012239a40af82a500fe39b422d814d147d01fe04882671cd20b3c10380a9192a0c3c03f40a9843a1e1a02dc26702be17cc2fe87b107e60a1421e87fb010a1e2c065809b20fa016a053c52908f21c5202dc80f129601c402d8a1502460e6c3c080851411016e50b880f1412021421e80a7143202a44438a03101e285c4a5805b0ad102a650b8a09087a203c03e88f1014e28640428edd1295029e05389df012223c408e880f0332159c50b8a09087a02141d5893d129601c404d85990b3618f42dd83270292280c1698a1303c22c82053c80f142e13f409a83ab14120e4c04282f51c9a19142d180a7012223c44a5819903d5029e50b8a09101e04d427e83ab07260bd4726863d0d0e10f450c8f971295025e3aa887113ad02564858071105d021e0728c3880e7015c00681f700e6153c098407f80ea012c40a8a1b1cd241ac4fd406987da02d2030c7c108621ef2025c0bd004501261e181ec808f209c03a8a110ff62902011c0171036008c44a807d11f600ec5028563008e430c1cb812e808f00ec068803b140a008c44a807d11f6206c00b80471472295c4d589c9145e288c0738068808f00ec502881b002e146c30a85c10c2219442b18023112a01f447d819914523a3c4ac82f3145e01c403084a1010e3d4201dc023112a01f447d881b002e25640fb89951fd63a144f4402380763fac01d802301fa2c8c8538c208077008c40d819d01fa005c4f4804711f600ec5028c210dee394c30886150b6228a477a80c3145e038404a9046808f379c01180fd1036005c5028b2318420da4023906b1445011e03384b1047a199c1db8da90422)))) (q (q (ReplayFast.packedGroup 6 0x7e4133808b00ce006c0268055043a18b436c874b016207640b081670ad626ac370876d0882096c0f68509008d013601a808b009a087426d404d816a07e401a808b00ce006c05e809903e207cc03184b50eda1e6c25c84b5078e0f0c2b589ab041e134c12d821d009a1c54034844080c7018c04cc0b503f2022c033801b0132271a05ec21b006902d6009808a806b022c00980348153006c60e40358116019c00d81f9006a02a416789bd016a0262031c01b00c502d600d8063137902ce00d89bd000e000c17780630d3d02a601a8067012b0b3c00d8761206e077c3cf403583f2022c01a84dd095202c201ac31503f2022c0338035012a02661b880ae812b019c0458315006a01542e881a1078e15ac4d583bc806b006c00a876d03b6103c01a85d0811700441678099011607e40f380670036025400389dd00060bbc1f38c5d07f23db46dc8675081610c40548a48812b02cc04a821b0356043a059c0950166044c04c8067059e086c81b40b3812a042c0c480ef01da063404c808b00ce154c167801504a2087401781c081330254045801104ce04547a98c31034502560458067012a004404c80b3007a203c13b88328167221c13b88ac8133019c04a82f701160262053c6bd012d02965f781ca812b0254003808b002204541db81a7001201fc4778007022a00d603c83b700aa04143a690b9024a00d204ac011014a022c04a826700ce029c00d82cf0ed9029e05380a9105e285c1348a58815310c450c87fb1065029e523843114910296045806704ce0bdc04cc0a5101e018440f819f087a415c0088098814b00f444387fb1139025604a800905ee019c00d801101320b3c7e84099886204dc01e8832812b02541078364812b0b44133808b00ce02543ba809100fd02563d885fd012a026401e88870ff60fca04dcef5015e015c10780ce812b1ec42fe85990c7a3e541f9407f85a210042fe80970f6201fc1f9408b83ee379c04589a5012a242c417819901063a742cc80271fd627ca045cde7011637ec1338feb002227bc04d87731f2d026e34886890d2e026c71d8395073e232a04dc8e5100a01c41cf8de88117004452c8feb0149019e00b80110046019c009856f011606944f381f71c76264a045c067002620640088023002e23e408881990df22882033c1f90022008c033826705e609dc1b48afb034e280c3a18263135615ac36583d903ae1dac05786cd044206442ba40678022012c00d8067000e000c632808b07d60b3c68e4067802e004402580671032029c501406780ce0044025801b0436087426d82cf06ee154404d80a902060ad2054c01b18b6022c68640678022012c00d8009175e2cdc10d821d00cd029e1f18a208137006c5958c4317f6022e0fc81e707f23e22033c01b00962cac5d987230cf2188c20f82cf170d006e00d809b01521cdc053855f085a116403381f91bf6099c216808a8153019c04d81f91bf6099c053842d0812115c045c6890bc60792033c0a70136157c0fc8dfb002209f4216806700e2022c21f80a9081211543438def0166201c82688208167029c04d855f011610fc21681f900ce02a420484550d121a5c34385ff00e237ec133827d1e0e1ca440040a980e200442b78ea91bf609f401181a90c0a204a045c06700e207e42b78ea90afa1fa40fc8dfb002209f43f282950fe6139c04d80a70812157c21e863f05fe1fb42518ef50fc5019e03380a70136157c0fc8dfb002209f474b82670ade3aa4216808b119a23042be84e7052a10245d5868900161a5c3cb82010a25022e04d81f90ade3aa46fd827d0f3a029c04588db0f8a2374614863f10760dcc470408b814e026c2af81f9002215bc754842d0152022c3e640a99c76026e0fc8dfb002209f474b82670ade3aa4053842d0136019c0a7829501522324486855909ce240482684450bce17ac00586970302130428940a983f200442b78ea91bf609f404d80710361026e0fc8dfb002215bc754827d0152026c0d840a983f237ec133856f1d5209f421688c911c606f417389008137026c04180851331026e0cc81f91bf6099c008827d014e10b405489f50136166c34b872900e902a60cc81f91bf6099c00880a7085a02a44d385591cce0e7c03a40a9837a02a2053c42d014e006c0fc80130ade37ec13e882f134a3aa413389f3037a020c04a890b0153078c01385e0803707dc00d80b50165006e008906707be006a053c01120ce0f7c05380a900371b2c00d85450dd60aec7ac811a803702f400883df00261b2c2b589ab191e1ea426b849d1eb202bc0fa818f00220c4c18d800b02f604b42a68c7b003502f600980b48153029c0548de7016b00441db81a707be3d6418d80d502a102a605380a9016702cc05a831b00220c4c83383df02e231ec032800a816b00447ac40b3802204b414840a983ee029e008842d03f2004c6fd828904fa1dcc052855b1f2e1a1c6f780a7103e1fc48268804814f1dcc7728eb511ca022c46540a59352243c4fb8e851065024e4ea836c80ff156c2188bba80db02840308075002222ac052806d108601c413d807f114e13945df811f110a3bdc00985c111521adc395407f802222ac050806d108609ec0308071014a0eac44d80851bd21e0430a811d0a6a21e44428e5504fa0c345ef406d814a00444558075014201b400988a91136) (q (ReplayFast.packedGroup 6 0x19442fd86f3015a0d0c1a480f8800f00240088005000e1f6401e8852801b002c01b8011013e15ac4d58c1f18560b3c0068223000f0b3c4d5856b004a001c11084950576134410e8217001e017402c84f50669003e008819100be05a4178839f0786082a003c2cf135615ac3a5800f0436001c38980b7062e1e42007c02f1266003c14e402580560092023c04700490196365802480c7151c012405d815e009202cc6d50049015e046802480ab1e0c0124053811e0092028c0a101fa00f434a81cf044a1f7a026c03d1061012e05089510fb2124c4b4403383ee0092013c0270b3100c66fb8ed11d3100960fc8feb00260094025803310920144050803112421c8438f87cf123e028c03e855b09ce0bc408e80f5122a1224084839f18ce1adc026846f1daa031406085a103fe00e404040518bca2122019c011009600946f3801f00a200d4273805506e603d4244805300662322029c03509120474084839f0d661adc35085c11dee014c3f7405580c2218c41b803f00e21be442f405180422192025c04b002600444d487f3134e01444be8b910045014600980fd1dea0de40258011004a24843f9856f1d522334038811d1f260e5c03b803d0045012e012804b0026269405184e701ea379c464811d0171012e009804b006a247a025c0510862012c48a87cf17223bd4488404b81ea004c07e89190096246c1d5878c80a3014407a40538fda19cc3f340518ab6009427384890296379c019404d922a1ad434686b30d42114a019c2f101460f7435a88c30d1a10245d54025804a23046f3804d13120094460807d10b61f944bf8657130100963f289870022262c012803312fd00964c08025009a2624008898b130e1f942048913014601c402c8baa804b0044012898a809b1f94008801313160134460807d10b60c444c28981057e260a026c97f130e1f94019c27913021fec4c140318f9e06740cc81c7109100961cf80f4802b250442889c3088d001e1bb8371000d00363d18138800f15ac0068221000d00362b580150022003483281a702a63aec0944015843e001c832803300620552003c74b0539000e0d582cf1bf6002c00181130e62388c36e80250029000e7478011059e37ec005804d000e0054001903700a240d417082ef07861c4c24d8d151a3e198468c834112d101366fd800b004b01f400880a105e20454747897111d618fc012400b801607e2025c48901d100fe0cc819700c100ae7fc86ca80530a84201400b859e002c0fb8035005200ac01f821d00aa013c25f8da301360c64117403f8016013c015820f03ee00ac0058035097e006c10d821d022600fc09d8119009a1e2a015c02903ee002c0158095006a12fc00d8055042e044c0258da30f3e0d94027804d00f6022402982e4809b17f40488431012d012e014800b062a0252015c00b009e002c01a8777003604ec0ef811900aa021c0fb802900560b3c16f402b80aa044c0ed84bf0a16131464d8ba50ba2040c04880a706bd002e015804b00fa002c025816702c20a3c0fb820f007e18b410e8163062a00d425f802900f20134366805703e21a941bc4057801602bc3b7835b0175013600d876d04b611041288509012d012e005807b002201ca005c00b03e20b3c0f9801b07860c741e283c71ef238440638390808f004403e81ab013900fe07882b1011a2f8a005c2cf001600a400d89c7015e07dc01a84bf00223a3c03f402b83ee00a401a84bf0036011c167802b136200444de807f1d1e02ba015c02903ee011c16780350056102425f804b007e001c00a8067080202bc74785fc809700a402382cf006a00ac20481f7005200d425f801b1fa21db420085fd186a02ac066403f83b600a401a802b08120b3c02381f7097e103c18c83c5080202bc0f0801100c617f4004402b859e011c0fb8029006a12fc001802b0096076c2078c8906320f1405781e1007d012e023800300560b3c0fb8029006a12fc00d8d0d00aa1db40578363078e043c01fc01100fd00ae00d8092805307dc0148035097e01940274029806a12fc032801703ce00441e183c70096008c0148277054e0324308854121020132014c0110046012c01a80170abe20243b189f9007e021421e8bbb1e061be475a868b0d221d9c035806f0b62194435085a100fa1ac443f802b00ae00a40708f0500ba07a4083402980de01ac00d862b01e62a9c06e8029020d015e00d8c75193218aa026c01100963252023c035097e013402381f700c9011e023805700d20b3c059406983ee011c02b81a303e2006c008854d03921a740d582cf032a04d41e1819280af015c066406780060bbc033404d809a07dc02381f10036004403e81ab059e17440ca869d0392153466c80b3009501360fb804703e2388c5f582cf002201a400d8afb009901a605480b280c701b401e880d04ee20c2023c035097e006c00881f700c603440258cd9008e0bcc57d80550209018e0fb803500c6000c003840905de01b401e880d048a019e1678ccc80c700440fb8035097e018c03388e7012e09c40654067806a12fc00881f700c6019c0d381f10392152477d40678a9a1af423b406383e60b3c0088035097e094405483c3078a01542e8846d2116035c20080a4809b012c66c4047802207c401a84bf10720bcc57d81c902d2069c709815706f100d616780b5006a) (ReplayFast.packedGroup 4 0x3fac6fd8289035a15bc341821d001600cc10782f10002003403080c30fb1003600180a1000e156c21f82f10026020c00688570dd221444268409099600e4273803103de08cc65584870385003601e8206800b001400180a10ab60a24178803f087e0a641338083001a215c428884d105a1024273805b023a08cc343884b093a0b5a006c0030142156c14482f1007a04040818957126a045c26080488017000c17880330006001c009800b0fbe018437187d88017000c01f80a1087e004c041800b10ae124c428400b8006020c003803f014210fc00982cf00960e7c061801d164d001e00180a1002600443f0897910b230a401d40058fbe018412188e70fa1000e0038005002201f400781131d1e086c001800b0019003e0028c6f000f002c0028037000e0154008837300fa00340018047041e086c148836f1c460992006c74101a225044ab802312a2254c1798044800f0ddc002c00b000a00440068fc10086001c49289570016128c05089410faa146c30886a11ffe2542003c00b1f82013c0058fc10012001c167837904a2339c1ad83c3005a317c6c1400d806e100407880531fb60194368801900ae00a4031400780a2180a002c00d009e002c050800d00120044002855b1356027c01b8007128221444928953002a25440cf903f0c22))) (q (ReplayFast.packedGroup 3 0x37ec14482670ade06b47f58005043a1a0c10780070016000c01a801b1fd610c400784091b421224006400f9c7610fc5c787fe801b006c6868c75188601046644007800e38ec00b806d007a1f2a005c01700da00f440184e7023a02e403a40078f8a20ec01e88da800b000c0008035006637ec2b781ad1fd6004c0028683041e087400483791dea001c03686e300e9001e01a801b086238ec5aa8baf166e089c4d740058006000401a80331bf60a242b781ad1fd6004c341821d00120014036824311ce2352002c01b086238ec07b883a8003000c01080030066001c6fd821d035a15bc34182891fd6004c00580050006) (q (ReplayFast.packedGroup 2 0x1c026806c800f000c0088feb0076002c01a8dfb0512004c0038e8501b23bd406d400b90fa00f44034009800600440008005007600d40198dfb051215bc0d68feb00161024341820f043a00245a98b2917621bec275400b906227d44868083004e1a8a003c43f0f9a211c04186d6800b000c00080350066) (ReplayFast.packedGroup 0 0x1801f00060084001800100660044002803b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21357 : (runProg 6 (evenMask 217) (s21357,get4 s21357 0) p21357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6401 := (m.poolC false [24, 27] [30] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h44 h48 h82 h84 h86 h88 h90 h102 h104 h106 h112
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u100 := (R u112 (R u104 (R u102 Z2067 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s21357 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4842 u72 72) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z1262 90),(R (R Z5714 u100 100) u120 120),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2634 113),Z7072,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3591⟩,⟨⟨(R u15 Z305 15),(R Z5004 u103 103),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1530,Z6071,Z1530,Z1530⟩,⟨Z2965,(R Z7424 u92 92),Z2965,Z2965⟩,Z3816⟩,⟨⟨Z573,(R (R Z5169 u103 103) u120 120),Z573,Z573⟩,⟨(R u102 Z1905 102),(R Z6707 u116 116),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3177,(R (R (R Z7679 u44 44) u92 92) u116 116),Z3177,Z3177⟩,Z4116⟩,⟨⟨(R u15 Z734 15),(R Z5444 u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2304,(R (R Z6843 u44 44) u68 68),Z2304,Z2304⟩,⟨Z3326,(R Z7816 u116 116),Z3326,Z3326⟩,(R Z4588 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4882 u72 72) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z5766 u100 100) u103 103),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u113 Z2733 113),(R Z7132 u44 44),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3637⟩,⟨⟨Z406,(R Z5040 u106 106),Z406,Z406⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6163,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z3024 63),(R Z7567 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3860⟩,⟨⟨(R u15 Z630 15),(R Z5326 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1990,(R Z6739 u68 68),Z1990,Z1990⟩,⟨Z3212,(R Z7700 u44 44),Z3212,Z3212⟩,(R Z4255 u86 86)⟩,⟨⟨(R u15 Z766 15),(R Z5492 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6873 u68 68),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3397,(R Z7852 u116 116),Z3397,Z3397⟩,(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4914 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1401,(R (R Z5822 u103 103) u106 106),Z1401,Z1401⟩,⟨(R u63 Z2820 63),Z7169,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3684⟩,⟨⟨Z466,Z5090,Z466,Z466⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6503,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z3075,(R Z7602 u116 116),Z3075,Z3075⟩,Z3883⟩,⟨⟨Z688,(R (R Z5363 u86 86) u100 100),Z688,Z688⟩,⟨Z2142,(R Z6784 u68 68),Z2142,Z2142⟩,⟨(R u63 Z3241 63),(R Z7738 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4424⟩,⟨⟨Z1027,(R (R Z5610 u100 100) u106 106),Z1027,Z1027⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6933,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3456,(R Z4750 u72 72)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4959 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1496,(R Z5979 u68 68),Z1496,Z1496⟩,⟨(R u49 Z2914 49),(R Z7349 u83 83),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3745⟩,⟨⟨(R u15 Z519 15),Z5132,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6607,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z3124,(R Z7646 u92 92),Z3124,Z3124⟩,(R (R Z4040 u72 72) u120 120)⟩,⟨⟨Z711,(R (R Z5396 u86 86) u103 103),Z711,Z711⟩,⟨Z2223,(R (R Z6823 u68 68) u92 92),Z2223,Z2223⟩,⟨(R u63 Z3271 63),(R Z7771 u44 44),(R u63 Z3271 63),(R u63 Z3271 63)⟩,Z4512⟩,⟨⟨(R (R Z1098 u18 18) u24 24),Z5662,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u113 Z2535 113),(R Z6989 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3527,(R (R Z4798 u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4849 u72 72) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z1268 90),(R Z5730 u103 103),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2664,(R Z7110 u92 92),Z2664,Z2664⟩,Z3596⟩,⟨⟨(R u15 Z318 15),Z5011,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1538 90),(R Z6091 u116 116),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2977,(R (R Z7431 u92 92) u116 116),Z2977,Z2977⟩,Z3827⟩,⟨⟨(R Z590 u44 44),(R Z5177 u106 106),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6716 u68 68),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z3194,(R Z7683 u92 92),Z3194,Z3194⟩,Z4140⟩,⟨⟨(R u79 Z743 79),Z5452,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2340,(R Z6847 u68 68),Z2340,Z2340⟩,⟨Z3352,(R Z7837 u116 116),Z3352,Z3352⟩,(R (R Z4640 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4892 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1344,(R (R Z5773 u100 100) u106 106),Z1344,Z1344⟩,⟨(R u113 Z2745 113),Z7139,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3644⟩,⟨⟨(R u1 Z415 1),(R Z5054 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1629,(R Z6301 u92 92),Z1629,Z1629⟩,⟨(R u63 Z3037 63),(R Z7574 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3866⟩,⟨⟨(R u79 Z647 79),(R (R Z5345 u86 86) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2083,(R (R Z6745 u68 68) u116 116),Z2083,Z2083⟩,⟨Z3224,(R Z7709 u116 116),Z3224,Z3224⟩,(R Z4272 u86 86)⟩,⟨⟨(R u79 Z790 79),Z5508,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z2374 u38 38) u48 48),(R (R Z6877 u44 44) u68 68),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,Z3418,(R Z4728 u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4937 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1452,(R Z5837 u103 103),Z1452,Z1452⟩,⟨(R u127 Z2847 127),(R Z7297 u83 83),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3701⟩,⟨⟨(R Z482 u26 26),(R Z5099 u120 120),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1735 u38 38),Z6527,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z3094 u44 44),(R Z7630 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z3976 u72 72)⟩,⟨⟨Z692,(R (R Z5370 u86 86) u120 120),Z692,Z692⟩,⟨Z2146,(R (R Z6806 u68 68) u92 92),Z2146,Z2146⟩,⟨(R u127 Z3250 127),Z7755,(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4444 u106 106)⟩,⟨⟨Z1063,(R Z5616 u100 100),Z1063,Z1063⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6971 u92 92),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,Z3463,(R (R Z4761 u72 72) u106 106)⟩⟩,⟨⟨⟨Z249,(R Z4981 u100 100),Z249,Z249⟩,⟨Z1502,(R Z5999 u68 68),Z1502,Z1502⟩,⟨(R u49 Z2930 49),(R (R Z7359 u83 83) u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3763⟩,⟨⟨(R u79 Z539 79),(R Z5138 u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1821,Z6623,Z1821,Z1821⟩,⟨(R u63 Z3136 63),(R Z7650 u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4059 u86 86)⟩,⟨⟨Z718,(R (R Z5401 u86 86) u106 106),Z718,Z718⟩,⟨(R Z2237 u111 111),(R (R Z6827 u68 68) u92 92),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3294 127),(R Z7784 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩,Z4532⟩,⟨⟨Z1148,(R Z5671 u100 100),Z1148,Z1148⟩,⟨(R u49 Z2543 49),(R Z6998 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3539,(R (R Z4805 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4858 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1320 90),(R Z5737 u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2700,(R Z7117 u92 92),Z2700,Z2700⟩,Z3616⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5018 u100 100) u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1550 u86 86),(R Z6121 u92 92),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2991 u26 26),(R Z7441 u116 116),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3831⟩,⟨⟨(R Z614 u92 92),(R Z5314 u86 86),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6721 u68 68),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z3198,(R Z7687 u92 92),Z3198,Z3198⟩,(R Z4160 u103 103)⟩,⟨⟨(R u79 Z749 79),(R (R Z5466 u100 100) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2344 u111 111),(R Z6852 u68 68),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3375,(R (R Z7843 u44 44) u116 116),Z3375,Z3375⟩,(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4902 u72 72) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1356,(R (R Z5780 u100 100) u120 120),Z1356,Z1356⟩,⟨Z2768,Z7159,Z2768,Z2768⟩,Z3661⟩,⟨⟨(R u65 Z437 65),(R Z5075 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1655 u92 92),(R Z6401 u92 92),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u127 Z3051 127),Z7578,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3875⟩,⟨⟨(R u79 Z658 79),(R Z5351 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2105,(R (R (R Z6767 u68 68) u83 83) u92 92),Z2105,Z2105⟩,⟨Z3228,(R Z7727 u116 116),Z3228,Z3228⟩,(R Z4296 u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5596,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z2382 102),(R (R Z6882 u68 68) u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3434,(R Z4738 u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4942 u86 86) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1470,(R (R Z5850 u106 106) u120 120),Z1470,Z1470⟩,⟨Z2870,(R (R Z7332 u83 83) u92 92),Z2870,Z2870⟩,Z3719⟩,⟨⟨Z486,(R Z5117 u100 100),Z486,Z486⟩,⟨Z1765,(R Z6551 u44 44),Z1765,Z1765⟩,⟨Z3100,(R Z7637 u92 92),Z3100,Z3100⟩,(R Z4000 u72 72)⟩,⟨⟨Z697,(R (R (R Z5375 u86 86) u100 100) u106 106),Z697,Z697⟩,⟨Z2156,(R (R Z6813 u44 44) u68 68),Z2156,Z2156⟩,⟨(R u127 Z3256 127),(R (R Z7760 u44 44) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4464⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R Z5636 u106 106),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u49 Z2515 49),(R Z6976 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3498,(R (R Z4786 u72 72) u86 86)⟩⟩,⟨⟨⟨Z261,Z4990,Z261,Z261⟩,⟨Z1509,(R Z6027 u68 68),Z1509,Z1509⟩,⟨(R u113 Z2946 113),(R Z7393 u83 83),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3773⟩,⟨⟨(R u79 Z550 79),Z5146,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z6675 u44 44),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u127 Z3153 127),(R (R Z7662 u44 44) u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4076⟩,⟨⟨Z722,(R Z5407 u86 86),Z722,Z722⟩,⟨(R u112 Z2274 112),(R Z6831 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3317,(R Z7790 u44 44),Z3317,Z3317⟩,(R (R Z4560 u100 100) u103 103)⟩,⟨⟨(R u88 Z1158 88),(R Z5692 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u49 Z2549 49),(R Z7030 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3553,(R Z4811 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z4866 u72 72) u100 100),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u90 Z1324 90),Z5752,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2717 49),(R Z7125 u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3620⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5031 u103 103),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6147,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u90 Z3004 90),(R Z7458 u116 116),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3848⟩,⟨⟨Z618,(R Z5321 u86 86),Z618,Z618⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z6728 u68 68) u116 116),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3202,Z7693,Z3202,Z3202⟩,(R Z4180 u120 120)⟩,⟨⟨(R u15 Z760 15),(R (R Z5485 u103 103) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2354,(R (R Z6869 u44 44) u68 68),Z2354,Z2354⟩,⟨Z3392,(R Z7848 u44 44),Z3392,Z3392⟩,Z4676⟩⟩,⟨⟨⟨Z148,Z4908,Z148,Z148⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5788 u100 100),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u102 Z2787 102),(R (R Z7164 u44 44) u116 116),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3668⟩,⟨⟨(R u65 Z452 65),(R (R Z5081 u86 86) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6473 u44 44) u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z3062 127),Z7588,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3879⟩,⟨⟨Z671,(R (R Z5356 u86 86) u106 106),Z671,Z671⟩,⟨(R Z2133 u106 106),(R Z6780 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3234 63),Z7733,(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4320⟩,⟨⟨(R Z941 u20 20),(R Z5605 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u112 Z2390 112),(R Z6896 u44 44),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3451,(R (R Z4744 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4951 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1482,(R Z5872 u120 120),Z1482,Z1482⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7339 u83 83) u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3737⟩,⟨⟨(R (R Z507 u66 66) u106 106),Z5127,(R (R Z507 u66 66) u106 106),(R (R Z507 u66 66) u106 106)⟩,⟨Z1788,Z6567,Z1788,Z1788⟩,⟨(R Z3120 u92 92),(R Z7641 u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩,(R (R Z4020 u72 72) u103 103)⟩,⟨⟨Z705,(R (R Z5381 u86 86) u100 100),Z705,Z705⟩,⟨(R Z2214 u44 44),(R (R Z6818 u68 68) u92 92),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3265 63),Z7765,(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R Z4488 u106 106)⟩,⟨⟨Z1084,(R Z5653 u100 100),Z1084,Z1084⟩,⟨(R u113 Z2530 113),(R Z6980 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3505,(R (R (R Z4792 u72 72) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u102 Z282 102),(R Z4999 u120 120),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1516,(R Z6053 u92 92),Z1516,Z1516⟩,⟨(R u113 Z2955 113),(R Z7411 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3799⟩,⟨⟨(R u79 Z557 79),(R Z5155 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1893 u38 38),Z6695,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3164 127),(R Z7674 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4096 u106 106)⟩,⟨⟨(R u15 Z728 15),(R Z5417 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z2292 u100 100) u106 106),(R (R Z6836 u68 68) u116 116),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3321,(R Z7795 u116 116),Z3321,Z3321⟩,(R (R Z4580 u100 100) u120 120)⟩,⟨⟨(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120),(R (R Z5709 u100 100) u103 103),(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120),(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120)⟩,⟨(R u49 Z2598 49),(R Z7057 u83 83),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3561,(R (R Z4831 u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4846 u72 72) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z1264 90),(R Z5715 u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z7077 u44 44),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3593⟩,⟨⟨(R u15 Z308 15),(R Z5005 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1532 90),Z6079,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2966,(R Z7426 u92 92),Z2966,Z2966⟩,Z3820⟩,⟨⟨Z579,(R Z5170 u103 103),Z579,Z579⟩,⟨(R u102 Z1906 102),Z6711,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z3182,(R (R Z7680 u44 44) u92 92),Z3182,Z3182⟩,Z4120⟩,⟨⟨(R u15 Z735 15),(R Z5446 u103 103),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2318,(R Z6844 u68 68),Z2318,Z2318⟩,⟨Z3327,(R Z7833 u44 44),Z3327,Z3327⟩,(R (R Z4624 u103 103) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4886 u72 72) u106 106) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R Z5767 u100 100) u103 103),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u113 Z2739 113),Z7133,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3639⟩,⟨⟨(R u1 Z408 1),(R Z5041 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1606,(R Z6255 u83 83),Z1606,Z1606⟩,⟨(R u63 Z3025 63),(R Z7568 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3861⟩,⟨⟨(R u15 Z634 15),(R Z5341 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1999 u40 40),(R Z6742 u68 68),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3214,Z7701,Z3214,Z3214⟩,(R Z4256 u86 86)⟩,⟨⟨(R u79 Z785 79),(R Z5493 u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R Z6874 u44 44) u68 68),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3399,Z4704⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4918 u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1404,(R Z5823 u103 103),Z1404,Z1404⟩,⟨(R u63 Z2823 63),(R Z7170 u116 116),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3686⟩,⟨⟨Z472,(R Z5092 u100 100),Z472,Z472⟩,⟨Z1712,(R Z6515 u44 44),Z1712,Z1712⟩,⟨Z3084,(R Z7620 u116 116),Z3084,Z3084⟩,Z3884⟩,⟨⟨Z689,(R (R Z5365 u86 86) u103 103),Z689,Z689⟩,⟨Z2143,(R (R Z6788 u44 44) u68 68),Z2143,Z2143⟩,⟨(R u63 Z3247 63),Z7739,(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4428⟩,⟨⟨Z1038,(R Z5611 u100 100),Z1038,Z1038⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z6934 u92 92),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3458,(R (R Z4752 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4963 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1497,(R (R Z5981 u68 68) u92 92),Z1497,Z1497⟩,⟨(R u49 Z2920 49),(R (R Z7350 u83 83) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3746⟩,⟨⟨(R u15 Z524 15),(R Z5135 u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6611 u44 44),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u63 Z3125 63),(R (R Z7647 u44 44) u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4044 u72 72)⟩,⟨⟨Z714,(R (R Z5397 u86 86) u106 106),Z714,Z714⟩,⟨Z2224,(R (R (R Z6824 u44 44) u68 68) u92 92),Z2224,Z2224⟩,⟨(R u63 Z3273 63),(R Z7773 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩,(R Z4513 u100 100)⟩,⟨⟨(R Z1100 u24 24),(R (R Z5665 u100 100) u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u113 Z2537 113),Z6992,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3528,(R Z4800 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4852 u72 72) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1280,(R Z5732 u106 106),Z1280,Z1280⟩,⟨(R Z2669 u20 20),(R Z7114 u92 92),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3613⟩,⟨⟨(R u15 Z320 15),(R (R Z5013 u100 100) u103 103),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1539 90),Z6095,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2988 u26 26),(R Z7432 u92 92),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3828⟩,⟨⟨Z595,(R Z5190 u120 120),Z595,Z595⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6718 u68 68),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z3195,(R Z7684 u92 92),Z3195,Z3195⟩,Z4144⟩,⟨⟨(R u79 Z744 79),Z5453,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2341,(R Z6848 u68 68),Z2341,Z2341⟩,⟨Z3357,Z7839,Z3357,Z3357⟩,(R Z4644 u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4893 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1345,(R (R Z5776 u100 100) u120 120),Z1345,Z1345⟩,⟨Z2750,Z7141,Z2750,Z2750⟩,Z3649⟩,⟨⟨(R u1 Z423 1),(R Z5055 u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1630 u24 24),Z6311,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z3045 127),(R (R Z7575 u92 92) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3868⟩,⟨⟨(R u79 Z648 79),(R Z5346 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2084,(R Z6746 u68 68),Z2084,Z2084⟩,⟨Z3225,(R Z7720 u116 116),Z3225,Z3225⟩,(R (R Z4276 u86 86) u100 100)⟩,⟨⟨(R u112 (R u79 Z791 79) 112),Z5587,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R u112 (R u102 Z2376 102) 112),(R (R Z6878 u68 68) u116 116),(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,Z3420,Z4732⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4939 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1453,(R (R Z5840 u106 106) u120 120),Z1453,Z1453⟩,⟨(R u127 Z2850 127),(R Z7298 u83 83),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3703⟩,⟨⟨(R Z483 u26 26),Z5100,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1736,Z6535,Z1736,Z1736⟩,⟨(R Z3095 u44 44),(R Z7631 u116 116),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z3980 u72 72)⟩,⟨⟨Z694,(R Z5371 u86 86),Z694,Z694⟩,⟨Z2153,(R Z6807 u68 68),Z2153,Z2153⟩,⟨(R u127 Z3252 127),(R Z7756 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4448⟩,⟨⟨Z1064,(R (R Z5625 u103 103) u106 106),Z1064,Z1064⟩,⟨(R u49 Z2509 49),(R Z6972 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3464,(R (R Z4765 u72 72) u120 120)⟩⟩,⟨⟨⟨Z250,(R Z4983 u103 103),Z250,Z250⟩,⟨Z1503,(R Z6015 u68 68),Z1503,Z1503⟩,⟨(R u49 Z2932 49),(R Z7360 u83 83),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3765⟩,⟨⟨(R u79 Z543 79),(R Z5140 u103 103),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1822,Z6627,Z1822,Z1822⟩,⟨(R u63 Z3140 63),(R Z7651 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4060 u86 86)⟩,⟨⟨Z719,(R (R Z5402 u86 86) u106 106),Z719,Z719⟩,⟨(R Z2238 u111 111),(R (R Z6828 u68 68) u92 92),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7787 u44 44),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩,(R Z4544 u120 120)⟩,⟨⟨(R Z1151 u24 24),(R (R Z5680 u103 103) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u49 Z2544 49),(R Z7006 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3540,(R (R Z4806 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4860 u72 72) u100 100) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1321 90),Z5741,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u49 Z2701 49),Z7118,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3617⟩,⟨⟨Z354,(R Z5019 u100 100),Z354,Z354⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6131,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2992,Z7444,Z2992,Z2992⟩,Z3832⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R Z5315 u86 86),(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6722 u68 68),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z3199,Z7688,Z3199,Z3199⟩,(R Z4164 u106 106)⟩,⟨⟨(R u79 Z751 79),(R Z5471 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2345 u111 111),(R Z6854 u68 68),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3376,(R Z7845 u44 44),Z3376,Z3376⟩,(R (R Z4664 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4903 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1364,(R Z5781 u100 100),Z1364,Z1364⟩,⟨(R Z2774 u38 38),(R Z7160 u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3663⟩,⟨⟨(R u65 Z441 65),(R Z5077 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6411,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z3056 127),(R Z7583 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3876⟩,⟨⟨(R u79 Z659 79),(R Z5352 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2108,(R (R Z6768 u68 68) u83 83),Z2108,Z2108⟩,⟨Z3229,Z7729,Z3229,Z3229⟩,(R (R Z4303 u86 86) u120 120)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5598 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2384,(R Z6883 u68 68),Z2384,Z2384⟩,Z3436,(R Z4740 u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4945 u86 86) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1471,(R (R Z5851 u106 106) u120 120),Z1471,Z1471⟩,⟨(R Z2880 u40 40),(R (R Z7333 u83 83) u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3721⟩,⟨⟨(R u90 Z488 90),(R Z5120 u106 106),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1770,Z6555,Z1770,Z1770⟩,⟨Z3109,(R (R Z7638 u44 44) u92 92),Z3109,Z3109⟩,(R Z4004 u72 72)⟩,⟨⟨Z702,(R (R Z5376 u86 86) u100 100),Z702,Z702⟩,⟨Z2189,(R (R Z6815 u68 68) u116 116),Z2189,Z2189⟩,⟨(R u127 Z3257 127),(R Z7761 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4468⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R Z5637 u106 106),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u49 Z2518 49),(R (R Z6977 u44 44) u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3500,(R (R Z4788 u72 72) u86 86)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4991,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1510,Z6031,Z1510,Z1510⟩,⟨(R u113 Z2947 113),(R Z7394 u83 83),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3774⟩,⟨⟨(R u79 Z551 79),Z5147,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6683 u44 44),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z3154 127),(R Z7663 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4080⟩,⟨⟨Z723,(R (R Z5409 u86 86) u120 120),Z723,Z723⟩,⟨(R u112 Z2275 112),(R Z6833 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3318,(R Z7791 u116 116),Z3318,Z3318⟩,(R (R Z4564 u100 100) u106 106)⟩,⟨⟨(R u88 Z1159 88),(R Z5705 u120 120),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u49 Z2595 49),(R Z7031 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3555,(R Z4812 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4867 u72 72) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R (R Z5761 u100 100) u103 103) u106 106),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u49 Z2719 49),Z7127,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3632⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5033 u103 103) u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6151 u44 44),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z3012 u106 106) u114 114),(R (R Z7480 u44 44) u116 116),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩,Z3849⟩,⟨⟨(R u15 Z619 15),(R Z5322 u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z6736 u68 68) u92 92),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z3203,(R Z7694 u116 116),Z3203,Z3203⟩,Z4184⟩,⟨⟨(R u15 Z761 15),(R Z5486 u103 103),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2355,(R Z6870 u68 68),Z2355,Z2355⟩,⟨Z3393,(R Z7849 u116 116),Z3393,Z3393⟩,(R Z4684 u120 120)⟩⟩,⟨⟨⟨Z152,Z4909,Z152,Z152⟩,⟨(R Z1390 u92 92),(R (R Z5818 u103 103) u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R (R Z2801 u86 86) u114 114) u120 120),(R Z7165 u44 44),(R (R (R Z2801 u86 86) u114 114) u120 120),(R (R (R Z2801 u86 86) u114 114) u120 120)⟩,Z3670⟩,⟨⟨Z455,(R Z5082 u86 86),Z455,Z455⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6479 u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z3063 127),(R Z7594 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3880⟩,⟨⟨Z676,(R (R Z5360 u86 86) u120 120),Z676,Z676⟩,⟨(R Z2134 u106 106),(R (R Z6781 u68 68) u92 92),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3235 63),Z7735,(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4324⟩,⟨⟨Z1023,Z5606,Z1023,Z1023⟩,⟨(R u102 Z2394 102),(R Z6917 u83 83),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3452,(R Z4745 u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4954,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1493,(R Z5955 u68 68),Z1493,Z1493⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7341 u83 83) u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3739⟩,⟨⟨Z512,(R Z5128 u100 100),Z512,Z512⟩,⟨Z1789,Z6571,Z1789,Z1789⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z7642 u92 92),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩,(R (R Z4024 u72 72) u106 106)⟩,⟨⟨Z708,(R (R (R Z5390 u86 86) u103 103) u106 106),Z708,Z708⟩,⟨Z2217,(R (R Z6819 u68 68) u92 92),Z2217,Z2217⟩,⟨(R u63 Z3266 63),(R Z7766 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4492⟩,⟨⟨Z1085,(R Z5655 u103 103),Z1085,Z1085⟩,⟨(R u113 Z2531 113),(R Z6981 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3506,(R (R Z4793 u72 72) u86 86)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u86 86),Z5000,(R (R (R Z294 u66 66) u72 72) u86 86),(R (R (R Z294 u66 66) u72 72) u86 86)⟩,⟨Z1520,Z6059,Z1520,Z1520⟩,⟨(R u113 Z2956 113),Z7413,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3810⟩,⟨⟨Z562,(R Z5156 u100 100),Z562,Z562⟩,⟨(R Z1894 u38 38),Z6697,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3165 127),(R (R Z7675 u92 92) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4100⟩,⟨⟨(R u15 Z731 15),(R Z5436 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2295,(R Z6837 u68 68),Z2295,Z2295⟩,⟨Z3323,(R (R Z7809 u44 44) u116 116),Z3323,Z3323⟩,(R Z4584 u100 100)⟩,⟨⟨Z1235,(R (R Z5710 u100 100) u106 106),Z1235,Z1235⟩,⟨(R u49 Z2609 49),(R Z7066 u83 83),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3575,(R Z4836 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4847 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 Z1265 90),(R Z5716 u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2652,(R Z7107 u92 92),Z2652,Z2652⟩,Z3594⟩,⟨⟨(R u15 Z309 15),(R Z5009 u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1533 90),(R Z6083 u44 44),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2971,(R (R Z7429 u44 44) u92 92),Z2971,Z2971⟩,Z3823⟩,⟨⟨(R Z587 u44 44),(R (R Z5175 u106 106) u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1923 u103 103),(R Z6713 u68 68),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z3185,(R (R Z7681 u44 44) u92 92),Z3185,Z3185⟩,(R Z4128 u86 86)⟩,⟨⟨(R u15 Z741 15),Z5448,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2328,(R (R Z6845 u68 68) u116 116),Z2328,Z2328⟩,⟨Z3328,(R (R Z7834 u44 44) u116 116),Z3328,Z3328⟩,(R Z4628 u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4887 u72 72) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1341,(R (R (R Z5771 u100 100) u106 106) u120 120),Z1341,Z1341⟩,⟨(R u113 Z2743 113),(R Z7134 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3641⟩,⟨⟨(R u1 Z411 1),(R Z5044 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1627 u24 24),(R Z6279 u83 83),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z3030 63),(R Z7570 u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3863⟩,⟨⟨(R u79 Z645 79),(R (R Z5342 u86 86) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z2001 u40 40),(R (R Z6743 u44 44) u68 68),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3221,(R Z7702 u116 116),Z3221,Z3221⟩,(R Z4264 u86 86)⟩,⟨⟨(R u79 Z787 79),(R Z5506 u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z2372 u38 38) u48 48),(R (R (R Z6875 u44 44) u68 68) u116 116),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,Z3412,Z4708⟩⟩,⟨⟨⟨Z194,Z4919,Z194,Z194⟩,⟨Z1413,(R Z5831 u103 103),Z1413,Z1413⟩,⟨(R u63 Z2826 63),(R Z7171 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3688⟩,⟨⟨Z477,(R Z5094 u103 103),Z477,Z477⟩,⟨(R Z1733 u38 38),(R Z6521 u116 116),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z3086,(R Z7627 u116 116),Z3086,Z3086⟩,Z3885⟩,⟨⟨Z690,(R (R Z5366 u86 86) u106 106),Z690,Z690⟩,⟨Z2144,(R (R Z6790 u68 68) u116 116),Z2144,Z2144⟩,⟨(R u127 Z3248 127),Z7740,(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4432 u100 100)⟩,⟨⟨Z1046,(R (R Z5614 u100 100) u120 120),Z1046,Z1046⟩,⟨(R u112 (R u104 Z2497 104) 112),(R Z6943 u116 116),(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,Z3460,(R Z4756 u72 72)⟩⟩,⟨⟨⟨Z244,Z4965,Z244,Z244⟩,⟨Z1499,(R Z5987 u68 68),Z1499,Z1499⟩,⟨(R u49 Z2921 49),(R Z7351 u83 83),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3749⟩,⟨⟨(R u15 Z525 15),Z5136,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6615,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u63 Z3127 63),(R Z7648 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4048 u72 72)⟩,⟨⟨Z715,(R (R Z5398 u86 86) u106 106),Z715,Z715⟩,⟨Z2235,(R (R Z6825 u68 68) u92 92),Z2235,Z2235⟩,⟨(R u127 Z3291 127),(R Z7782 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩,(R Z4516 u100 100)⟩,⟨⟨(R (R Z1102 u18 18) u24 24),(R (R Z5669 u100 100) u120 120),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z6996 u44 44),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3536,(R Z4801 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4856 u72 72) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1287 u81 81),(R (R Z5735 u106 106) u120 120),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2670 u20 20),(R (R Z7115 u92 92) u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3614⟩,⟨⟨(R u79 Z340 79),(R (R Z5014 u100 100) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1542,Z6099,Z1542,Z1542⟩,⟨(R Z2989 u26 26),(R Z7433 u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3829⟩,⟨⟨Z604,(R Z5191 u120 120),Z604,Z604⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z6719 u68 68) u92 92),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3196,(R (R Z7685 u92 92) u116 116),Z3196,Z3196⟩,Z4148⟩,⟨⟨(R u79 Z747 79),(R Z5457 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2342 u111 111),(R Z6850 u68 68),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3359,(R Z7841 u116 116),Z3359,Z3359⟩,(R Z4648 u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4896 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1351,(R Z5777 u100 100),Z1351,Z1351⟩,⟨Z2753,(R Z7142 u116 116),Z2753,Z2753⟩,Z3652⟩,⟨⟨(R u1 Z426 1),Z5056,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1631 u24 24),Z6335,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z3049 127),(R Z7576 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3873⟩,⟨⟨(R u79 Z656 79),(R (R Z5349 u86 86) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2099,(R Z6747 u68 68),Z2099,Z2099⟩,⟨Z3226,(R (R Z7724 u44 44) u116 116),Z3226,Z3226⟩,(R (R Z4288 u86 86) u106 106)⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5588 u100 100),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u112 Z2377 112),(R Z6880 u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3432,(R Z4733 u72 72)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4940 u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1468,(R Z5841 u106 106),Z1468,Z1468⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7320 u83 83) u92 92),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3716⟩,⟨⟨(R Z484 u26 26),Z5101,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1737 u38 38),Z6539,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z3096 u44 44),(R Z7633 u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z3988 u72 72) u86 86)⟩,⟨⟨Z695,(R Z5372 u86 86),Z695,Z695⟩,⟨Z2154,(R Z6808 u68 68),Z2154,Z2154⟩,⟨(R u127 Z3253 127),Z7758,(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4452⟩,⟨⟨Z1065,(R Z5630 u103 103),Z1065,Z1065⟩,⟨(R u49 Z2511 49),(R Z6973 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3465,(R Z4767 u72 72)⟩⟩,⟨⟨⟨Z255,(R Z4984 u106 106),Z255,Z255⟩,⟨Z1504,(R (R Z6019 u68 68) u116 116),Z1504,Z1504⟩,⟨(R u113 Z2940 113),(R (R Z7365 u44 44) u83 83),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3767⟩,⟨⟨(R u79 Z544 79),(R Z5141 u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1828,Z6659,Z1828,Z1828⟩,⟨(R u127 Z3151 127),(R Z7654 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4064⟩,⟨⟨Z720,(R (R Z5405 u86 86) u120 120),Z720,Z720⟩,⟨(R Z2240 u111 111),(R Z6829 u68 68),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3297 127),(R (R Z7788 u44 44) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩,Z4548⟩,⟨⟨(R Z1153 u24 24),(R (R Z5690 u106 106) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2546 49),Z7023,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3542,(R Z4807 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4861 u72 72) u100 100) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5745,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u49 Z2706 49),Z7122,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3618⟩,⟨⟨Z364,(R Z5020 u100 100),Z364,Z364⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6135,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u90 Z2995 90),(R Z7448 u44 44),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3842⟩,⟨⟨(R (R Z616 u68 68) u92 92),(R (R Z5317 u86 86) u100 100),(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z6726 u44 44) u68 68),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3200,Z7691,Z3200,Z3200⟩,Z4168⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5472 u100 100),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z2347 u111 111),(R Z6855 u68 68),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3378,(R (R Z7846 u44 44) u116 116),Z3378,Z3378⟩,(R Z4668 u106 106)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4905 u86 86),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1366,(R (R Z5786 u100 100) u120 120),Z1366,Z1366⟩,⟨(R Z2776 u38 38),Z7162,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3665⟩,⟨⟨(R u65 Z447 65),(R (R Z5078 u86 86) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6455 u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z3057 127),Z7584,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3877⟩,⟨⟨(R u79 Z660 79),(R (R Z5353 u86 86) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z2130 u106 106),(R (R (R Z6774 u44 44) u68 68) u83 83),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3232 63),(R Z7730 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R (R Z4304 u86 86) u120 120)⟩,⟨⟨Z937,(R Z5600 u103 103),Z937,Z937⟩,⟨(R u112 (R u102 Z2388 102) 112),(R Z6889 u92 92),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,Z3437,(R (R Z4741 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4949 u86 86) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1478,(R Z5852 u106 106),Z1478,Z1478⟩,⟨(R Z2881 u24 24),(R (R Z7337 u83 83) u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3724⟩,⟨⟨(R u90 Z491 90),(R Z5124 u120 120),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1786,(R Z6559 u116 116),Z1786,Z1786⟩,⟨(R Z3118 u116 116),(R Z7639 u92 92),(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R Z4008 u72 72)⟩,⟨⟨Z703,(R (R (R Z5379 u86 86) u100 100) u120 120),Z703,Z703⟩,⟨(R Z2211 u44 44),(R Z6816 u68 68),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3259 127),(R Z7762 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4476 u100 100)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R Z5650 u120 120),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u49 Z2522 49),(R Z6978 u92 92),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3501,(R (R (R Z4789 u72 72) u86 86) u100 100)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4992 u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1514,Z6043,Z1514,Z1514⟩,⟨(R u113 Z2952 113),(R (R Z7395 u83 83) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3793⟩,⟨⟨(R u79 Z555 79),(R (R Z5150 u100 100) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1871,(R Z6685 u44 44),Z1871,Z1871⟩,⟨(R u127 Z3162 127),(R Z7665 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4084 u100 100)⟩,⟨⟨(R u15 Z726 15),(R (R Z5415 u86 86) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2278,(R (R Z6834 u44 44) u68 68),Z2278,Z2278⟩,⟨Z3319,Z7793,Z3319,Z3319⟩,(R Z4568 u100 100)⟩,⟨⟨(R Z1181 u83 83),(R Z5706 u120 120),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u49 Z2596 49),(R Z7034 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3559,(R Z4827 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z4880 u72 72) u103 103) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z5763 u100 100) u103 103),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u113 Z2727 113),Z7128,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3633⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5034 u103 103),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6155,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z3018,(R Z7482 u44 44),Z3018,Z3018⟩,Z3854⟩,⟨⟨(R u15 Z621 15),(R (R Z5324 u86 86) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 Z1975 102),(R Z6737 u68 68),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3208,Z7695,Z3208,Z3208⟩,Z4188⟩,⟨⟨(R u15 Z763 15),(R Z5488 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2358,(R (R Z6871 u68 68) u116 116),Z2358,Z2358⟩,⟨Z3394,(R Z7850 u116 116),Z3394,Z3394⟩,Z4688⟩⟩,⟨⟨⟨Z159,Z4910,Z159,Z159⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R (R Z5820 u103 103) u106 106) u120 120),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u63 Z2814 63),(R Z7166 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3680⟩,⟨⟨Z459,(R (R Z5085 u86 86) u120 120),Z459,Z459⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6487 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z3068,Z7595,Z3068,Z3068⟩,Z3881⟩,⟨⟨Z682,(R Z5361 u86 86),Z682,Z682⟩,⟨Z2135,(R Z6782 u68 68),Z2135,Z2135⟩,⟨(R u63 Z3238 63),(R Z7736 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4332 u100 100)⟩,⟨⟨Z1025,Z5607,Z1025,Z1025⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6920 u83 83) u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3454,(R (R Z4748 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4956 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1494,(R Z5959 u68 68),Z1494,Z1494⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7343 u83 83),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3741⟩,⟨⟨(R u15 Z513 15),(R Z5130 u103 103),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1791,Z6587,Z1791,Z1791⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z7643 u92 92),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩,(R Z4028 u72 72)⟩,⟨⟨Z709,(R (R (R Z5394 u86 86) u103 103) u120 120),Z709,Z709⟩,⟨Z2218,(R (R Z6820 u68 68) u92 92),Z2218,Z2218⟩,⟨(R u63 Z3268 63),(R Z7767 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R Z4504 u120 120)⟩,⟨⟨Z1086,(R Z5660 u120 120),Z1086,Z1086⟩,⟨(R u113 Z2532 113),Z6982,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3517,(R (R (R Z4796 u72 72) u86 86) u120 120)⟩⟩,⟨⟨⟨Z300,Z5001,Z300,Z300⟩,⟨(R u90 Z1527 90),Z6063,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2958 113),Z7414,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3813⟩,⟨⟨Z565,(R (R Z5165 u103 103) u106 106),Z565,Z565⟩,⟨(R Z1896 u38 38),(R Z6703 u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3166 127),(R Z7677 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4104⟩,⟨⟨(R u15 Z732 15),Z5442,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2300,(R Z6838 u68 68),Z2300,Z2300⟩,⟨Z3324,(R Z7811 u44 44),Z3324,Z3324⟩,(R Z4585 u100 100)⟩,⟨⟨(R Z1259 u26 26),(R Z5711 u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2610 49),(R Z7067 u83 83),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3579,(R Z4837 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4848 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z1267 90),(R (R Z5725 u103 103) u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2661,(R Z7108 u92 92),Z2661,Z2661⟩,Z3595⟩,⟨⟨(R u15 Z315 15),Z5010,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1536,Z6087,Z1536,Z1536⟩,⟨Z2976,(R Z7430 u92 92),Z2976,Z2976⟩,Z3826⟩,⟨⟨(R Z588 u44 44),(R Z5176 u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z6715 u68 68) u83 83),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3188,(R (R Z7682 u92 92) u116 116),Z3188,Z3188⟩,Z4132⟩,⟨⟨(R u79 Z742 79),(R Z5451 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2339,(R Z6846 u68 68),Z2339,Z2339⟩,⟨Z3351,(R Z7836 u44 44),Z3351,Z3351⟩,(R Z4632 u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4888 u72 72) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1343,(R (R Z5772 u100 100) u106 106),Z1343,Z1343⟩,⟨(R u113 Z2744 113),Z7136,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3642⟩,⟨⟨(R u1 Z414 1),(R Z5048 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1628 u24 24),(R Z6285 u83 83),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 Z3035 63),(R (R Z7573 u44 44) u92 92),(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z3864⟩,⟨⟨(R u79 Z646 79),(R (R Z5344 u86 86) u103 103),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z2002 u40 40),(R Z6744 u68 68),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3222,Z7704,Z3222,Z3222⟩,(R Z4268 u86 86)⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5507 u120 120),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z2373 u38 38),(R (R Z6876 u44 44) u68 68),(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3417,(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4920,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1447,(R (R Z5835 u103 103) u120 120),Z1447,Z1447⟩,⟨Z2829,(R (R Z7295 u83 83) u92 92),Z2829,Z2829⟩,Z3697⟩,⟨⟨Z481,(R Z5095 u106 106),Z481,Z481⟩,⟨(R Z1734 u38 38),(R Z6523 u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z3092 u44 44),Z7628,(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z3886⟩,⟨⟨Z691,(R Z5367 u86 86),Z691,Z691⟩,⟨Z2145,(R Z6791 u68 68),Z2145,Z2145⟩,⟨(R u127 Z3249 127),(R Z7754 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4440 u103 103)⟩,⟨⟨Z1048,(R Z5615 u100 100),Z1048,Z1048⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z6959 u92 92),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3462,(R Z4757 u72 72)⟩⟩,⟨⟨⟨Z247,Z4979,Z247,Z247⟩,⟨Z1500,(R Z5991 u68 68),Z1500,Z1500⟩,⟨(R u49 Z2927 49),(R Z7352 u83 83),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3756⟩,⟨⟨(R u15 Z531 15),Z5137,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1817 u103 103),(R Z6619 u116 116),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z3128 63),(R (R Z7649 u92 92) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4052⟩,⟨⟨Z717,(R (R (R Z5400 u86 86) u106 106) u120 120),Z717,Z717⟩,⟨(R Z2236 u111 111),(R (R (R Z6826 u68 68) u92 92) u116 116),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7783,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩,(R Z4524 u103 103)⟩,⟨⟨Z1129,(R Z5670 u100 100),Z1129,Z1129⟩,⟨(R u49 Z2542 49),Z6997,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3538,(R (R Z4803 u72 72) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4857 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5736 u106 106),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R Z2671 u20 20),(R Z7116 u92 92),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3615⟩,⟨⟨(R u79 Z343 79),(R Z5015 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1545 90),(R Z6107 u83 83),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2990 u26 26),Z7434,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3830⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z5192,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u102 Z1960 102),(R Z6720 u68 68),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z3197,(R (R Z7686 u92 92) u116 116),Z3197,Z3197⟩,(R Z4152 u100 100)⟩,⟨⟨(R u79 Z748 79),(R (R Z5465 u100 100) u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2343 u111 111),(R (R Z6851 u44 44) u68 68),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3372,Z7842,Z3372,Z3372⟩,(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4901 u72 72) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1355,(R Z5778 u100 100),Z1355,Z1355⟩,⟨Z2757,(R Z7158 u44 44),Z2757,Z2757⟩,Z3654⟩,⟨⟨(R u65 Z434 65),(R Z5073 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 Z1646 88),Z6343,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u127 Z3050 127),(R Z7577 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3874⟩,⟨⟨(R u79 Z657 79),(R Z5350 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2104,(R (R Z6764 u68 68) u83 83),Z2104,Z2104⟩,⟨Z3227,(R Z7726 u44 44),Z3227,Z3227⟩,(R Z4292 u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5595 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u112 Z2378 112),(R (R Z6881 u68 68) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3433,(R (R Z4735 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4941 u86 86),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1469,(R (R Z5844 u106 106) u120 120),Z1469,Z1469⟩,⟨Z2860,(R Z7331 u83 83),Z2860,Z2860⟩,Z3718⟩,⟨⟨(R Z485 u26 26),Z5116,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114),Z6547,(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114),(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114)⟩,⟨(R Z3097 u44 44),(R Z7635 u92 92),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z3992 u72 72)⟩,⟨⟨Z696,(R (R (R Z5374 u86 86) u100 100) u103 103),Z696,Z696⟩,⟨Z2155,(R Z6809 u68 68),Z2155,Z2155⟩,⟨(R u127 Z3254 127),(R Z7759 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4460 u120 120)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R (R Z5635 u106 106) u120 120),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u49 Z2514 49),(R Z6974 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3467,(R (R Z4784 u72 72) u86 86)⟩⟩,⟨⟨⟨Z259,(R Z4988 u120 120),Z259,Z259⟩,⟨Z1508,(R Z6023 u68 68),Z1508,Z1508⟩,⟨(R u113 Z2943 113),(R (R Z7390 u44 44) u83 83),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3769⟩,⟨⟨(R u79 Z545 79),(R Z5145 u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1834,Z6667,Z1834,Z1834⟩,⟨(R u127 Z3152 127),(R (R Z7657 u92 92) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4072⟩,⟨⟨Z721,(R Z5406 u86 86),Z721,Z721⟩,⟨(R Z2241 u111 111),(R Z6830 u68 68),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7789 u44 44),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩,Z4552⟩,⟨⟨(R Z1154 u24 24),(R Z5691 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2547 49),(R (R Z7028 u44 44) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3543,(R (R Z4810 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4865 u72 72) u100 100) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5750 u120 120),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u49 Z2707 49),Z7124,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3619⟩,⟨⟨(R Z374 u24 24),(R (R Z5029 u103 103) u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6139,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u90 Z2998 90),(R Z7450 u116 116),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3847⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R (R Z5320 u86 86) u106 106),(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z6727 u68 68),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z3201,(R Z7692 u44 44),Z3201,Z3201⟩,Z4172⟩,⟨⟨(R u15 Z759 15),(R (R Z5481 u103 103) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2348,(R (R Z6860 u68 68) u116 116),Z2348,Z2348⟩,⟨Z3380,(R (R Z7847 u44 44) u116 116),Z3380,Z3380⟩,(R Z4672 u106 106)⟩⟩,⟨⟨⟨Z146,Z4906,Z146,Z146⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5787 u100 100) u120 120),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R Z2778 u38 38),(R Z7163 u44 44),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3666⟩,⟨⟨(R u65 Z450 65),(R (R Z5080 u86 86) u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6463 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z3061 127),(R Z7585 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3878⟩,⟨⟨Z669,(R (R Z5355 u86 86) u103 103),Z669,Z669⟩,⟨(R Z2131 u106 106),(R (R Z6777 u68 68) u83 83),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3233 63),(R Z7731 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4308 u86 86)⟩,⟨⟨(R Z940 u20 20),(R Z5601 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u112 (R u102 Z2389 102) 112),Z6891,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,Z3439,(R (R Z4743 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4950 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1481,(R Z5860 u120 120),Z1481,Z1481⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7338 u44 44) u83 83) u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3735⟩,⟨⟨(R u90 Z497 90),Z5125,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1787,Z6563,Z1787,Z1787⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z7640 u92 92) u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,(R (R Z4012 u72 72) u100 100)⟩,⟨⟨Z704,(R (R Z5380 u86 86) u100 100),Z704,Z704⟩,⟨(R Z2212 u44 44),(R Z6817 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7763 u116 116),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩,(R Z4484 u103 103)⟩,⟨⟨(R Z1075 u81 81),Z5652,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u49 Z2524 49),(R (R Z6979 u92 92) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3503,(R (R (R Z4791 u72 72) u86 86) u103 103)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4995 u106 106),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1515,Z6051,Z1515,Z1515⟩,⟨(R u113 Z2953 113),(R Z7397 u83 83),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3794⟩,⟨⟨(R u79 Z556 79),(R (R Z5154 u100 100) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1892 u38 38),(R Z6691 u116 116),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z3163 127),(R (R Z7673 u44 44) u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4092 u103 103)⟩,⟨⟨(R u15 Z727 15),(R (R Z5416 u86 86) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u112 Z2287 112),(R Z6835 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3320,(R Z7794 u116 116),Z3320,Z3320⟩,(R Z4572 u100 100)⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),Z5707,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u49 Z2597 49),(R (R Z7056 u83 83) u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3560,(R (R Z4828 u72 72) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4881 u72 72) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1333 90),(R (R (R Z5765 u100 100) u103 103) u120 120),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u113 Z2731 113),Z7131,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3635⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5039 u106 106) u120 120),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6159 u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z3019 63),(R Z7486 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3858⟩,⟨⟨(R u15 Z622 15),(R Z5325 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1989,(R Z6738 u68 68),Z1989,Z1989⟩,⟨Z3209,Z7696,Z3209,Z3209⟩,(R Z4253 u86 86)⟩,⟨⟨(R u15 Z764 15),(R (R Z5491 u106 106) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2367,(R Z6872 u68 68),Z2367,Z2367⟩,⟨Z3395,Z7851,Z3395,Z3395⟩,Z4692⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4911 u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1400,(R (R Z5821 u103 103) u106 106),Z1400,Z1400⟩,⟨(R u63 Z2815 63),(R Z7167 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3683⟩,⟨⟨Z463,(R Z5086 u86 86),Z463,Z463⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6495,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z3071,Z7596,Z3071,Z3071⟩,Z3882⟩,⟨⟨Z686,(R Z5362 u86 86),Z686,Z686⟩,⟨Z2141,(R Z6783 u68 68),Z2141,Z2141⟩,⟨(R u63 Z3239 63),Z7737,(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R Z4344 u106 106)⟩,⟨⟨Z1026,(R (R Z5609 u100 100) u103 103),Z1026,Z1026⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6927 u44 44) u83 83),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3455,(R Z4749 u72 72)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4958 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1495,(R (R Z5967 u68 68) u83 83),Z1495,Z1495⟩,⟨Z2912,(R (R Z7348 u44 44) u83 83),Z2912,Z2912⟩,Z3742⟩,⟨⟨(R u15 Z518 15),(R Z5131 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1811,Z6595,Z1811,Z1811⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7644 u92 92),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩,(R Z4032 u72 72)⟩,⟨⟨Z710,(R (R Z5395 u86 86) u103 103),Z710,Z710⟩,⟨Z2219,(R (R Z6821 u68 68) u92 92),Z2219,Z2219⟩,⟨(R u63 Z3269 63),Z7768,(R u63 Z3269 63),(R u63 Z3269 63)⟩,Z4508⟩,⟨⟨Z1096,Z5661,Z1096,Z1096⟩,⟨(R u113 Z2534 113),Z6988,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3524,(R (R Z4797 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z5002 u100 100),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1529,Z6067,Z1529,Z1529⟩,⟨Z2961,(R Z7423 u92 92),Z2961,Z2961⟩,Z3814⟩,⟨⟨Z567,(R Z5167 u103 103),Z567,Z567⟩,⟨Z1897,(R Z6705 u116 116),Z1897,Z1897⟩,⟨Z3175,(R (R Z7678 u44 44) u92 92),Z3175,Z3175⟩,(R Z4112 u120 120)⟩,⟨⟨(R u15 Z733 15),Z5443,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z2303,(R Z6842 u68 68),Z2303,Z2303⟩,⟨Z3325,Z7814,Z3325,Z3325⟩,(R Z4587 u100 100)⟩,⟨⟨(R Z1260 u26 26),(R Z5712 u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2632 113),(R Z7070 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3589,(R (R Z4839 u72 72) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21357 ok21357)
