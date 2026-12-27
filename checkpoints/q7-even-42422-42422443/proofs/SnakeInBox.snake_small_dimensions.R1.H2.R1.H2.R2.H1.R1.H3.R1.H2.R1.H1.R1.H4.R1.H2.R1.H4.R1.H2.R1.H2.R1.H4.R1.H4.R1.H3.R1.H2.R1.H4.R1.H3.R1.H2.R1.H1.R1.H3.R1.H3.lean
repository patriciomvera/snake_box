import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s26377 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008906383028650038) (lf 57349) (lf 57349)) (node (lf 8929061901273685835922) (lf 117653516156968) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057693) (lf 12818513962) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056891) (lf 9003001981259928535060) (lf 1056891) (lf 1056891))) (node (node (lf 13624270987) (lf 105563585773596) (lf 13624270987) (lf 13624270987)) (node (lf 11585104751532957909018) (lf 981886979388571706) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6912794663) (lf 1099000918718709842) (lf 6912794663) (lf 6912794663)) (node (lf 3326221) (lf 990889780731117618) (lf 3326221) (lf 3326221))) (node (node (lf 5838659591) (lf 113263120072776) (lf 5838659591) (lf 5838659591)) (node (lf 1035941177416278150) (lf 9298167932724164952142) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16175194319) (lf 1044909887320309768) (lf 16175194319) (lf 16175194319)) (node (lf 3162451) (lf 120953527566424) (lf 3162451) (lf 3162451))) (node (node (lf 1368227) (lf 900805692481929244) (lf 1368227) (lf 1368227)) (node (lf 12470404365078690807826) (lf 122610311200780) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130775) (lf 909828284765110284) (lf 16712130775) (lf 16712130775)) (lf 3473789))) (node (node (node (lf 1335431) (lf 1080983768276009050) (lf 1335431) (lf 1335431)) (node (lf 12416622741) (lf 1135043453861691432) (lf 12416622741) (lf 12416622741)) (node (lf 778331) (lf 891817741928415288) (lf 778331) (lf 778331)) (node (lf 2056415) (lf 9002839861568947552294) (lf 2056415) (lf 2056415))) (node (node (lf 3154239495) (lf 14362001448) (lf 3154239495) (lf 3154239495)) (node (lf 16980123805) (lf 9150566950839874437184) (lf 16980123805) (lf 16980123805)) (node (lf 66528037642281) (lf 120953527591004) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195173) (lf 8117477220718175928376) (lf 3195173) (lf 3195173))) (node (node (lf 14698111123) (lf 123159127523406) (lf 14698111123) (lf 14698111123)) (node (lf 1663051) (lf 74773166129160) (lf 1663051) (lf 1663051)) (node (lf 1974511) (lf 8117396129536604045320) (lf 1974511) (lf 1974511)) (lf 3293533)) (node (node (lf 10847144912192706764806) (lf 8043744272225569259548) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 2007189) (lf 860288693830090772) (lf 2007189) (lf 2007189)) (node (lf 113643749955258445950943320) (lf 7248478220) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 963859940119330832))) (node (node (node (lf 2617319431) (lf 123154966773776) (lf 2617319431) (lf 2617319431)) (node (lf 135802102669463) (lf 9298122879135705120814) (lf 135802102669463) (lf 135802102669463)) (node (lf 876645) (lf 108858027212870) (lf 876645) (lf 876645)) (node (lf 8657969217) (lf 101160975794218) (lf 8657969217) (lf 8657969217))) (node (node (lf 10805715081) (lf 100067638165556) (lf 10805715081) (lf 10805715081)) (node (lf 1441187619047669792) (lf 8265105225299742343240) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1080992019110461640) (lf 945830694041518088) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3277107) (lf 9003056044246666379320) (lf 3277107) (lf 3277107))) (node (node (lf 270351) (lf 138554572243056) (lf 270351) (lf 270351)) (node (lf 1053962173398212746) (lf 945830694914506760) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16443662515) (lf 945830694444744712) (lf 16443662515) (lf 16443662515)) (lf 3178857)) (node (node (lf 57728185999369) (lf 1135002771930857512) (lf 57728185999369) (lf 57728185999369)) (node (lf 66526426882121) (lf 1044916484390510612) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315186360) (lf 1098959680723828756) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 622659))) (node (node (node (lf 40134926016521) (lf 9298023783451228373008) (lf 40134926016521) (lf 40134926016521)) (node (lf 66524816023605) (lf 8855337974269622157364) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990819) (lf 1044946171204460618) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 8560118010396182773810) (lf 3285391) (lf 3285391))) (node (node (lf 14161207443) (lf 138550679928886) (lf 14161207443) (lf 14161207443)) (node (lf 56630151028807) (lf 1080981565829988428) (lf 56630151028807) (lf 56630151028807)) (node (lf 68727060930637) (lf 9002677715489687502856) (lf 68727060930637) (lf 68727060930637)) (node (lf 3547567) (lf 9003056051943247773766) (lf 3547567) (lf 3547567))) (node (node (lf 1564823) (lf 6715425576528734748700) (lf 1564823) (lf 1564823)) (node (lf 13893181585) (lf 122605478772748) (lf 13893181585) (lf 13893181585)) (node (lf 139104933028069) (lf 1044916484389896204) (lf 139104933028069) (lf 139104933028069)) (lf 3506545)) (node (node (lf 1974447) (lf 1008908577555300392) (lf 1974447) (lf 1974447)) (node (lf 120410684874907) (lf 105014501244966) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 828743702544842772) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1134996726765027356)))) (node (node (node (node (lf 90119) (lf 900825489529700416) (lf 90119) (lf 90119)) (node (lf 7852171315) (lf 136347495530536) (lf 7852171315) (lf 7852171315)) (node (lf 12839492374438441861148) (lf 134153237332010) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1007735) (lf 801731996492840998) (lf 1007735) (lf 1007735))) (node (node (lf 42333143932939) (lf 119857237147676) (lf 42333143932939) (lf 42333143932939)) (node (lf 16845856923) (lf 9298059838636526469184) (lf 16845856923) (lf 16845856923)) (node (lf 15638257831) (lf 127556167467096) (lf 15638257831) (lf 15638257831)) (node (lf 3522833) (lf 8560280139982768406578) (lf 3522833) (lf 3522833))) (node (node (lf 12282159239) (lf 131954818023496) (lf 12282159239) (lf 12282159239)) (node (lf 57730333745223) (lf 9298140915524447191126) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911055) (lf 7305712368694143107080) (lf 16040911055) (lf 16040911055)) (node (lf 3293523) (lf 134148204101720) (lf 3293523) (lf 3293523))) (node (node (lf 160535408967720) (lf 8265042150715703230492) (lf 160535408967720) (lf 160535408967720)) (node (lf 16309215443) (lf 127558314950668) (lf 16309215443) (lf 16309215443)) (node (lf 16577781975) (lf 1044936275599491084) (lf 16577781975) (lf 16577781975)) (lf 3383707))) (node (node (node (lf 729663413244969092) (lf 1135039058432458864) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1098979476296319124) (lf 7600869301964008489006) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1827035) (lf 122607895248952) (lf 1827035) (lf 1827035)) (node (lf 2023615) (lf 8560199068592405823526) (lf 2023615) (lf 2023615))) (node (node (lf 13892722831) (lf 16643981352) (lf 13892722831) (lf 13892722831)) (node (lf 2072733) (lf 9298276011418640646208) (lf 2072733) (lf 2072733)) (node (lf 108807751488355205487820840) (lf 127558314983528) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326245) (lf 8117513249515194957880) (lf 3326245) (lf 3326245))) (node (node (lf 1286173) (lf 123159664394326) (lf 1286173) (lf 1286173)) (node (lf 99740291233317385855918146) (lf 1004384089891045384) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1990771) (lf 7748524298456525225992) (lf 1990771) (lf 1990771)) (lf 3408225)) (node (node (lf 1035927981531652258) (lf 8265123215508996046876) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 65426915254343) (lf 891794096455729172) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955257345633878072) (lf 1099005860212703244) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1116982327450206224))) (node (node (node (lf 79187223900077411688054791) (lf 7084252365015470014480) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 9076653869361651925158) (lf 7084369478396991160372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843843) (lf 1044943972181205062) (lf 843843) (lf 843843)) (node (lf 17249050849) (lf 945866977925742634) (lf 17249050849) (lf 17249050849))) (node (node (lf 1543675923) (lf 113261777895476) (lf 1543675923) (lf 1543675923)) (node (lf 1581241) (lf 8265123239698251857992) (lf 1581241) (lf 1581241)) (node (lf 1925227) (lf 74774038544392) (lf 1925227) (lf 1925227)) (node (lf 3277113) (lf 8560199086184591867974) (lf 3277113) (lf 3277113))) (node (node (lf 778255) (lf 819740897712603164) (lf 778255) (lf 778255)) (node (lf 59929625468941) (lf 122604674023432) (lf 59929625468941) (lf 59929625468941)) (node (lf 2007157) (lf 990866690986934280) (lf 2007157) (lf 2007157)) (lf 3342697)) (node (node (lf 1342130966160039946) (lf 98961147199528) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1549304248486510664) (lf 1099000914557960212) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 8389615723) (lf 7748434233061047418900) (lf 8389615723) (lf 8389615723)) (lf 16107462768))) (node (node (node (lf 9740205152082650513412) (lf 1080943082922934288) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 136901614297269) (lf 1008905279020564532) (lf 136901614297269) (lf 136901614297269)) (node (lf 7852597349) (lf 1098989367538212938) (lf 7852597349) (lf 7852597349)) (node (lf 3457287) (lf 8117459203021131530290) (lf 3457287) (lf 3457287))) (node (node (lf 7748434236364146507923) (lf 123157785346106) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 56630687883271) (lf 1117012562409111628) (lf 56630687883271) (lf 56630687883271)) (node (lf 13429788193594314408012) (lf 747672310840082440) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3293511) (lf 1044946171204403274) (lf 3293511) (lf 3293511))) (node (node (lf 2214830097) (lf 8043591149838238384156) (lf 2214830097) (lf 2214830097)) (node (lf 15101141137) (lf 108864469516300) (lf 15101141137) (lf 15101141137)) (node (lf 16980549861) (lf 891803990382395404) (lf 16980549861) (lf 16980549861)) (lf 3309941)) (node (node (lf 131954281660560) (lf 1008911876090232872) (lf 131954281660560) (lf 131954281660560)) (node (lf 9224371956933029675162) (lf 1044940128051331110) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 909808494495481876) (lf 68727329366109) (lf 68727329366109)) (lf 10939367464)))) (node (node (node (node (lf 548883) (lf 1135012670153392192) (lf 548883) (lf 548883)) (node (lf 64325255864341) (lf 1117010363385823272) (lf 64325255864341) (lf 64325255864341)) (node (lf 16980353243) (lf 945860937054306354) (lf 16980353243) (lf 16980353243)) (node (lf 115457138689183988937637950) (lf 8117369124431514189862) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9887797105876965343236) (lf 11677319208) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12953542813) (lf 1008911876090331200) (lf 12953542813) (lf 12953542813)) (node (lf 16577781927) (lf 12818677848) (lf 16577781927) (lf 16577781927)) (node (lf 3326229) (lf 9003056040948131495986) (lf 3326229) (lf 3326229))) (node (node (lf 3959660571) (lf 14362001484) (lf 3959660571) (lf 3959660571)) (node (lf 1646791) (lf 8855446081551400173658) (lf 1646791) (lf 1646791)) (node (lf 1974385) (lf 8117369107938839773192) (lf 1974385) (lf 1974385)) (lf 3227993)) (node (node (lf 1368103) (lf 927827290380402716) (lf 1368103) (lf 1368103)) (node (lf 1810643) (lf 134148203995148) (lf 1810643) (lf 1810643)) (node (lf 66528440393833) (lf 990900775847247884) (lf 66528440393833) (lf 66528440393833)) (lf 3539327))) (node (node (node (lf 73733) (lf 98965710602256) (lf 73733) (lf 73733)) (node (lf 65424633258023) (lf 900815588086579246) (lf 65424633258023) (lf 65424633258023)) (node (lf 12987084341976450695256) (lf 1044957721445335096) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658067577) (lf 9003001991155533185062) (lf 8658067577) (lf 8658067577))) (node (node (lf 7600842263877932630150) (lf 109962840309806) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 516155) (lf 1008916274136842312) (lf 516155) (lf 516155)) (node (lf 108807751488355205353373736) (lf 134148204101727) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3244331) (lf 990893079266000952) (lf 3244331) (lf 3244331))) (node (node (lf 10478164982626875818004) (lf 123159932829786) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 99740291233317385788735498) (lf 860285394489851912) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679219) (lf 891787500258377736) (lf 7852679219) (lf 7852679219)) (lf 3514795)) (node (node (lf 3825541159) (lf 9298275991627431346204) (lf 3825541159) (lf 3825541159)) (node (lf 118211661586583) (lf 945860935041040404) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283625) (lf 7453232284685629177876) (lf 141303956283625) (lf 141303956283625)) (lf 11678277678))) (node (node (node (lf 13355835527) (lf 79169937801232) (lf 13355835527) (lf 13355835527)) (node (lf 1515577) (lf 8043645206227906461748) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 1098987168514957382) (lf 1925349) (lf 1925349)) (node (lf 17248952545) (lf 1098989367538040874) (lf 17248952545) (lf 17248952545))) (node (node (lf 3422740499) (lf 131953475846196) (lf 3422740499) (lf 3422740499)) (node (lf 614467) (lf 9150593976835685220424) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 6567707497755597504520) (lf 16040943819) (lf 16040943819)) (node (lf 3473723) (lf 945864780647383110) (lf 3473723) (lf 3473723))) (node (node (lf 1319055) (lf 927827290380107804) (lf 1319055) (lf 1319055)) (node (lf 12322920488879339913230) (lf 74774039224328) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936103172250681444) (lf 8560280116893024223240) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3309933)) (node (node (lf 61026049810471) (lf 1080962874132037672) (lf 61026049810471) (lf 61026049810471)) (node (lf 104576584825608357357961242) (lf 1004400584578973734) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 801722104780570644) (lf 16980599027) (lf 16980599027)) (lf 85766403588124))) (node (node (node (lf 900799099506311300) (lf 8265105194513416765456) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1116998273120780468) (lf 8855364995867386429492) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 958565) (lf 122609640079442) (lf 958565) (lf 958565)) (node (lf 3260681) (lf 909824987169898546) (lf 3260681) (lf 3260681))) (node (node (lf 1243022086335799314) (lf 113262583201856) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 98531217821732469624815622) (lf 1135030259721961548) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211051) (lf 9002758780282980319240) (lf 7584211051) (lf 7584211051)) (node (lf 3260747) (lf 1044946171472969802) (lf 3260747) (lf 3260747))) (node (node (lf 6509830161) (lf 7084369465202851627036) (lf 6509830161) (lf 6509830161)) (node (lf 131956429406352) (lf 122609103093772) (lf 131956429406352) (lf 131956429406352)) (node (lf 8121147507) (lf 1098969576328445964) (lf 8121147507) (lf 8121147507)) (lf 3424633)) (node (node (lf 32439284424723) (lf 109956263641128) (lf 32439284424723) (lf 32439284424723)) (node (lf 53332555817037) (lf 1098969576328912934) (lf 53332555817037) (lf 53332555817037)) (node (lf 14020102025499227553884) (lf 8117513229723985657876) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 138549404860456)))) (node (node (node (node (lf 1204357) (lf 981897979403911246) (lf 1204357) (lf 1204357)) (node (lf 134702591025331) (lf 1080987063388209192) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101304989) (lf 1044957721042681906) (lf 15101304989) (lf 15101304989)) (node (lf 2105567) (lf 828753596807315494) (lf 2105567) (lf 2105567))) (node (node (lf 1140973579) (lf 12885426216) (lf 1140973579) (lf 1140973579)) (node (lf 1581237) (lf 9150512907644345892928) (lf 1581237) (lf 1581237)) (node (lf 66528037642343) (lf 134148203995224) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359007) (lf 8560181064089500958776) (lf 3359007) (lf 3359007))) (node (node (lf 10537361555) (lf 16643981388) (lf 10537361555) (lf 10537361555)) (node (lf 1908937) (lf 9298276029010826690656) (lf 1908937) (lf 1908937)) (node (lf 1657395039200723052) (lf 7305739390291907379208) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3490139)) (node (node (lf 30239724199943) (lf 1080949679992700956) (lf 30239724199943) (lf 30239724199943)) (node (lf 16443400341) (lf 81370236141588) (lf 16443400341) (lf 16443400341)) (node (lf 66528306077753) (lf 115454627168268) (lf 66528306077753) (lf 66528306077753)) (lf 819744752043212816))) (node (node (node (lf 10000343173) (lf 9664299024) (lf 10000343173) (lf 10000343173)) (node (lf 101717107957911) (lf 1008901980485681198) (lf 101717107957911) (lf 101717107957911)) (node (lf 17248821469) (lf 945864786217418822) (lf 17248821469) (lf 17248821469)) (node (lf 8658034801) (lf 909824986230177834) (lf 8658034801) (lf 8658034801))) (node (node (lf 1224996691971784716) (lf 123156980039726) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1564859) (lf 8265069196502723313736) (lf 1564859) (lf 1564859)) (node (lf 136905372803301) (lf 801715503818178568) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359023) (lf 8560280143281303289912) (lf 3359023) (lf 3359023))) (node (node (lf 10805813397) (lf 131956428636256) (lf 10805813397) (lf 10805813397)) (node (lf 128657491869899) (lf 1004411577682149384) (lf 128657491869899) (lf 128657491869899)) (node (lf 7718199347) (lf 8117477194329896861704) (lf 7718199347) (lf 7718199347)) (lf 3228003)) (node (node (lf 57727112241161) (lf 900815587817930792) (lf 57727112241161) (lf 57727112241161)) (node (lf 1108007568553853078) (lf 81370236518420) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315284712) (lf 9002758786880050085908) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 12886237248))) (node (node (node (lf 7305658333200028598407) (lf 7600923328666862616592) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737953558569) (lf 900818886621462580) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990887) (lf 111057050468426) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 1099005860212703274) (lf 3187075) (lf 3187075))) (node (node (lf 10134659219) (lf 12214435894) (lf 10134659219) (lf 10134659219)) (node (lf 1876101) (lf 1008919572671742028) (lf 1876101) (lf 1876101)) (node (lf 62129722712141) (lf 666607517547266056) (lf 62129722712141) (lf 62129722712141)) (node (lf 3440961) (lf 1098987168514900038) (lf 3440961) (lf 3440961))) (node (node (lf 1269903) (lf 1080949679992406044) (lf 1269903) (lf 1269903)) (node (lf 16040714439) (lf 1098953083654496264) (lf 16040714439) (lf 16040714439)) (node (lf 13724936103172250566708) (lf 1098953083654602760) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3408241)) (node (node (lf 16040452263) (lf 1008906378532012072) (lf 16040452263) (lf 16040452263)) (node (lf 138003542139083) (lf 909818390569893926) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 7748461254658811691028) (lf 16846315707) (lf 16846315707)) (lf 900809546141335580))) (node (node (node (lf 1138699) (lf 10469310492) (lf 1138699) (lf 1138699)) (node (lf 1531963) (lf 9298239976024551850036) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 1044957723190165586) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 945853784188928050) (lf 3195149) (lf 3195149))) (node (node (lf 10537312403) (lf 131954281152576) (lf 10537312403) (lf 10537312403)) (node (lf 127008023109831) (lf 8043744299713359953998) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927727) (lf 909801896485928968) (lf 7449927727) (lf 7449927727)) (node (lf 3408207) (lf 8560280157574954451026) (lf 3408207) (lf 3408207))) (node (node (lf 15100813469) (lf 7600923335263932383260) (lf 15100813469) (lf 15100813469)) (node (lf 63228026216531) (lf 12818513932) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986798679) (lf 990889780730806284) (lf 7986798679) (lf 7986798679)) (lf 3219847)) (node (node (lf 6863008549520194945170) (lf 1080973869248479272) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133398229021) (lf 111055640977450) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249050869) (lf 81371108933652) (lf 17249050869) (lf 17249050869)) (lf 837769597188259894))))) (node (node (node (node (node (lf 90117) (lf 1080963977066709046) (lf 90117) (lf 90117)) (node (lf 1482805) (lf 119852807847976) (lf 1482805) (lf 1482805)) (node (lf 68725718491165) (lf 120952655151146) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056887) (lf 1044916484659019796) (lf 1056887) (lf 1056887))) (node (node (lf 13624369291) (lf 109961632350236) (lf 13624369291) (lf 13624369291)) (node (lf 11585104751532957843482) (lf 900825483691229248) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16040927463) (lf 120959097602136) (lf 16040927463) (lf 16040927463)) (node (lf 3375377) (lf 1044932977064869938) (lf 3375377) (lf 3375377))) (node (node (lf 5838921751) (lf 117661166649416) (lf 5838921751) (lf 5838921751)) (node (lf 1035945575462789254) (lf 8265123247394833252438) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16175194287) (lf 74774038790152) (lf 16175194287) (lf 16175194287)) (node (lf 3195219) (lf 1098999263142838360) (lf 3195219) (lf 3195219))) (node (node (lf 1466531) (lf 7600959364060951412764) (lf 1466531) (lf 1466531)) (node (lf 12470512451469747699730) (lf 127550328659980) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130743) (lf 945857082320945164) (lf 16712130743) (lf 16712130743)) (lf 3506557))) (node (node (node (lf 1204363) (lf 1080987066810892384) (lf 1204363) (lf 1204363)) (node (lf 16443187381) (lf 6715425586424339398702) (lf 16443187381) (lf 16443187381)) (node (lf 778327) (lf 1004411580903374904) (lf 778327) (lf 778327)) (node (lf 2056383) (lf 891803991590617126) (lf 2056383) (lf 2056383))) (node (node (lf 5301985295) (lf 14630469672) (lf 5301985295) (lf 5301985295)) (node (lf 1482909) (lf 9298140903429819285568) (lf 1482909) (lf 1482909)) (node (lf 62129453998121) (lf 122610311331932) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227941) (lf 909828287046959160) (lf 3227941) (lf 3227941))) (node (node (lf 14698111115) (lf 136353267253326) (lf 14698111115) (lf 14698111115)) (node (lf 50033081294923) (lf 666607515869544456) (lf 50033081294923) (lf 50033081294923)) (node (lf 17248952553) (lf 8560117987306438590472) (lf 17248952553) (lf 17248952553)) (lf 3342685)) (node (node (lf 100617059360903) (lf 8265105201110486532124) (lf 100617059360903) (lf 100617059360903)) (node (lf 134155184259220) (lf 828743701672427540) (lf 134155184259220) (lf 134155184259220)) (node (lf 113643749955258445950943288) (lf 134148203937804) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 981874338628845584))) (node (node (node (lf 4764803079) (lf 131951059927056) (lf 4764803079) (lf 4764803079)) (node (lf 100617327796375) (lf 8855446057362144362542) (lf 100617327796375) (lf 100617327796375)) (node (lf 942181) (lf 122608834773062) (lf 942181) (lf 942181)) (node (lf 8657838145) (lf 1044936275599491114) (lf 8657838145) (lf 8657838145))) (node (node (lf 1187977) (lf 105565196386356) (lf 1187977) (lf 1187977)) (node (lf 1441222253865320504) (lf 8855401035659521736776) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1117020816129425608) (lf 74772696367112) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309875) (lf 1098979471933669432) (lf 3309875) (lf 3309875))) (node (node (lf 778273) (lf 138555109113976) (lf 778273) (lf 778273)) (node (lf 59929625469003) (lf 1004418174752014344) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577880243) (lf 8117513223126915891208) (lf 16577880243) (lf 16577880243)) (lf 3211625)) (node (node (lf 10920940896786378440712) (lf 819754091852234792) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 66526963769417) (lf 1044957719029415956) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058410180968632) (lf 6789203541226405904404) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 13825761358))) (node (node (node (lf 9740061023700435124228) (lf 7600959357463881646096) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 66524279119913) (lf 9298059832039456702516) (lf 66524279119913) (lf 66524279119913)) (node (lf 1089999768121016482) (lf 1044957722653294666) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3293443) (lf 828760195219259442) (lf 3293443) (lf 3293443))) (node (node (lf 12013756563) (lf 105565599039546) (lf 12013756563) (lf 12013756563)) (node (lf 43435608825863) (lf 1117010363385823308) (lf 43435608825863) (lf 43435608825863)) (node (lf 68726792429645) (lf 747672307753074696) (lf 68726792429645) (lf 68726792429645)) (node (lf 3162439) (lf 945866978328461386) (lf 3162439) (lf 3162439))) (node (node (lf 1826967) (lf 7379508363183486566428) (lf 1826967) (lf 1826967)) (node (lf 16175079631) (lf 105014500835340) (lf 16175079631) (lf 16175079631)) (node (lf 16980582645) (lf 1098959680723648524) (lf 16980582645) (lf 16980582645)) (lf 3539313)) (node (node (lf 1581201) (lf 900825483422728232) (lf 1581201) (lf 1581201)) (node (lf 138003407790235) (lf 122606687289382) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 8117459186528457113620) (lf 2072701) (lf 2072701)) (lf 1134992876326379548)))) (node (node (node (node (lf 155655) (lf 927847087293972544) (lf 155655) (lf 155655)) (node (lf 64324987412501) (lf 138546787221544) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101305051) (lf 134155384815658) (lf 15101305051) (lf 15101305051)) (node (lf 1007727) (lf 909818389160345638) (lf 1007727) (lf 1007727))) (node (node (lf 15944059559941) (lf 123155772080156) (lf 15944059559941) (lf 15944059559941)) (node (lf 138001260109979) (lf 927847081589702720) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911047) (lf 127550328922200) (lf 16040911047) (lf 16040911047)) (node (lf 3178773) (lf 990889781804892210) (lf 3178773) (lf 3178773))) (node (node (lf 14429642887) (lf 136352864600136) (lf 14429642887) (lf 14429642887)) (node (lf 48933166964745) (lf 8855446079352376918102) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911023) (lf 7453286321284087955464) (lf 16040911023) (lf 16040911023)) (node (lf 3342675) (lf 1044956067077619804) (lf 3342675) (lf 3342675))) (node (node (lf 160535408869380) (lf 8855337961075482624028) (lf 160535408869380) (lf 160535408869380)) (node (lf 16309248211) (lf 7248535564) (lf 16309248211) (lf 16309248211)) (node (lf 16577781943) (lf 101162317971468) (lf 16577781943) (lf 16577781943)) (lf 3408255))) (node (node (node (lf 1089541) (lf 85771570872336) (lf 1089541) (lf 1089541)) (node (lf 1499191) (lf 8264952088618760306734) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 1004423675531460664) (lf 1827031) (lf 1827031)) (node (lf 1958111) (lf 8560235097389424853030) (lf 1958111) (lf 1958111))) (node (node (lf 11745222795) (lf 16912449576) (lf 11745222795) (lf 11745222795)) (node (lf 1135012671697354908) (lf 927851479636213832) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 108807456308923179341512744) (lf 1099005865245966440) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162407) (lf 8560235107285029503032) (lf 3162407) (lf 3162407))) (node (node (lf 18143888187405) (lf 131955757547606) (lf 18143888187405) (lf 18143888187405)) (node (lf 99739700883462732043010058) (lf 860278797419986952) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986913395) (lf 891787498916200456) (lf 7986913395) (lf 7986913395)) (lf 3440993)) (node (node (lf 1035923583015338118) (lf 8855446047466539712540) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 103367511432038939215151126) (lf 1004411578487455764) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554793) (lf 747678904822841364) (lf 136905775554793) (lf 136905775554793)) (lf 1134996725959720976))) (node (node (node (lf 11208302727) (lf 783705503087001616) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361651925142) (lf 7379562419573154644020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942187) (lf 1044957722384859206) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 111056580591658) (lf 17249018097) (lf 17249018097))) (node (node (lf 1812111379) (lf 117659824472116) (lf 1812111379) (lf 1812111379)) (node (lf 17248559289) (lf 8855419050058031251528) (lf 17248559289) (lf 17248559289)) (node (lf 7315742795) (lf 1098953083653816328) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 945864779305205830) (lf 3359035) (lf 3359035))) (node (node (lf 86441664369572614215221262) (lf 864776894657396764) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1695823) (lf 990866691188293640) (lf 1695823) (lf 1695823)) (node (lf 68727597867123) (lf 1044909887320686600) (lf 68727597867123) (lf 68727597867123)) (lf 3178861)) (node (node (lf 1342130966965346314) (lf 927840484519739432) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1794139) (lf 105014500868134) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 801722103438393364) (lf 8389615707) (lf 8389615707)) (lf 16644333688))) (node (node (node (lf 9740205152083120300036) (lf 1116971880478769168) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 136902151184567) (lf 1080962874132234292) (lf 136902151184567) (lf 136902151184567)) (node (lf 860261) (lf 1099000918181838922) (lf 860261) (lf 860261)) (node (lf 3178761) (lf 8560181060790966075442) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 136351925076026) (lf 1220629) (lf 1220629)) (node (lf 98531217821735768226848834) (lf 1135026961187029068) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788191944845590604) (lf 8117315064743311228936) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3342663) (lf 1098989367538155594) (lf 3342663) (lf 3342663))) (node (node (lf 4362346525) (lf 8264952078723155656732) (lf 4362346525) (lf 4362346525)) (node (lf 131956429406408) (lf 108858027065356) (lf 131956429406408) (lf 131956429406408)) (node (lf 16980549813) (lf 990883183660941324) (lf 16980549813) (lf 16980549813)) (lf 3342709)) (node (node (lf 1466419) (lf 1080969471201902632) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 105014501408806) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419804) (lf 8117477200926966628372) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 113260637044776)))) (node (node (node (node (lf 9518817189505810874372) (lf 1008916278633300040) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 7852171285) (lf 1135024762163740712) (lf 7852171285) (lf 7852171285)) (node (lf 14832853149) (lf 1004418177570586674) (lf 14832853149) (lf 14832853149)) (node (lf 2105595) (lf 801732000385220646) (lf 2105595) (lf 2105595))) (node (node (lf 9887797112474035109892) (lf 12080021544) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1532085) (lf 1080969471202000960) (lf 1532085) (lf 1532085)) (node (lf 15503777959) (lf 7248535640) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 1098976173398786098) (lf 3375389) (lf 3375389))) (node (node (lf 6107144219) (lf 14630469708) (lf 6107144219) (lf 6107144219)) (node (lf 15638012103) (lf 9298167939321234718810) (lf 15638012103) (lf 15638012103)) (node (lf 13577380161132323242088) (lf 8560090965708674318344) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3277145)) (node (node (lf 30239724216359) (lf 963856087936237596) (lf 30239724216359) (lf 30239724216359)) (node (lf 16443482323) (lf 134155384815628) (lf 16443482323) (lf 16443482323)) (node (lf 66528440295513) (lf 1044943972181000204) (lf 66528440295513) (lf 66528440295513)) (lf 10939924496))) (node (node (node (lf 1409392645) (lf 102264245534736) (lf 1409392645) (lf 1409392645)) (node (lf 93696104730989123407855638) (lf 7600959373956556062766) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106390194929471084095537184) (lf 1098983324787834936) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067569) (lf 1044926380263669798) (lf 8658067569) (lf 8658067569))) (node (node (lf 1187857) (lf 11677564974) (lf 1187857) (lf 1187857)) (node (lf 516151) (lf 1080973869248512072) (lf 516151) (lf 516151)) (node (lf 136905372803303) (lf 134155384815724) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260715) (lf 1044936275599753272) (lf 3260715) (lf 3260715))) (node (node (lf 10478164982626875817996) (lf 131956025983066) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 129207314800843) (lf 860288693024784392) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986896979) (lf 9002902895471056437256) (lf 7986896979) (lf 7986896979)) (lf 3539297)) (node (node (lf 2751782921) (lf 810743593928343592) (lf 2751782921) (lf 2751782921)) (node (lf 1108007568553951430) (lf 945837291984273428) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956283577) (lf 7748380189865518874644) (lf 141303956283577) (lf 141303956283577)) (lf 12080930868))) (node (node (node (lf 11208417415) (lf 927820693310341136) (lf 11208417415) (lf 11208417415)) (node (lf 35737953558581) (lf 8265006135112823734324) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990885) (lf 1099000917913403462) (lf 1990885) (lf 1990885)) (node (lf 17248821441) (lf 1044950569250865194) (lf 17248821441) (lf 17248821441))) (node (node (lf 3422773267) (lf 136351522422836) (lf 3422773267) (lf 3422773267)) (node (lf 680003) (lf 9298167929425630068808) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 6789068426640514777096) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 990900775847395398) (lf 3350935) (lf 3350935))) (node (node (lf 1564833) (lf 963856087935942684) (lf 1564833) (lf 1564833)) (node (lf 13893198023) (lf 122604674187272) (lf 13893198023) (lf 13893198023)) (node (lf 13724936103172250681396) (lf 990866692060708872) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3342701)) (node (node (lf 11142328850567594852366) (lf 1135006070465789992) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357895706) (lf 860288695038050342) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 9002812830075578630164) (lf 16980599019) (lf 16980599019)) (lf 819744752848519196))) (node (node (node (lf 109960357789828) (lf 8855401004873196158992) (lf 109960357789828) (lf 109960357789828)) (node (lf 1116998273120780468) (lf 8265123228703135580212) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16443580645) (lf 990907373118521426) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 8117477217419641045042) (lf 3293449) (lf 3293449))) (node (node (lf 1243022085866012676) (lf 117660629778496) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 98531217821735768159698950) (lf 1117024657037197388) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211047) (lf 801715503818424328) (lf 7584211047) (lf 7584211047)) (node (lf 3293515) (lf 9003056054142271029322) (lf 3293515) (lf 3293515))) (node (node (lf 6510092321) (lf 7084387479601361141788) (lf 6510092321) (lf 6510092321)) (node (lf 1080987069697294480) (lf 115461539381260) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 8121147495) (lf 111055640805388) (lf 8121147495) (lf 8121147495)) (lf 3449251)) (node (node (lf 63225878470707) (lf 927851479636181032) (lf 63225878470707) (lf 63225878470707)) (node (lf 68725987057755) (lf 1099000915765919782) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025498824900700) (lf 9002956945263654748180) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 138546787147816)))) (node (node (node (node (lf 1335429) (lf 1008919577168183374) (lf 1335429) (lf 1335429)) (node (lf 12148170901) (lf 1117015860944044072) (lf 12148170901) (lf 12148170901)) (node (lf 139103322218653) (lf 122607492759602) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105535) (lf 8117396146029278461990) (lf 2105535) (lf 2105535))) (node (node (lf 1140973575) (lf 13422362664) (lf 1140973575) (lf 1140973575)) (node (lf 12953493661) (lf 8265105220901695832128) (lf 12953493661) (lf 12953493661)) (node (lf 66528037642341) (lf 134155384815704) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490079) (lf 891813888537444408) (lf 3490079) (lf 3490079))) (node (node (lf 10537361547) (lf 16912449612) (lf 10537361547) (lf 10537361547)) (node (lf 1646729) (lf 9298276037806919712880) (lf 1646729) (lf 1646729)) (node (lf 1657395039200723048) (lf 7453313342881852227592) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3178845)) (node (node (lf 56628540203047) (lf 1116978477548535836) (lf 56628540203047) (lf 56628540203047)) (node (lf 2007261) (lf 122605478952980) (lf 2007261) (lf 2007261)) (node (lf 66528305946681) (lf 1044950569250865164) (lf 66528305946681) (lf 66528305946681)) (lf 837759150552727568))) (node (node (node (lf 1122437) (lf 113259361976336) (lf 1122437) (lf 1122437)) (node (lf 135802102669491) (lf 8265069182209072152622) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101304993) (lf 945864779774967878) (lf 15101304993) (lf 15101304993)) (node (lf 8658034785) (lf 1044932977064558634) (lf 8658034785) (lf 8658034785))) (node (node (lf 1224996691971784712) (lf 131953073193006) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1564855) (lf 8855365006862502707272) (lf 1564855) (lf 1564855)) (node (lf 136904835899593) (lf 828737101985054728) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506479) (lf 990893080339775544) (lf 3506479) (lf 3506479))) (node (node (lf 14832378013) (lf 136354475212896) (lf 14832378013) (lf 14832378013)) (node (lf 119860593516682) (lf 909801897895477256) (lf 119860593516682) (lf 119860593516682)) (node (lf 16577896691) (lf 8560199052099731406856) (lf 16577896691) (lf 16577896691)) (lf 3260771)) (node (node (lf 3825541129) (lf 95662612267048) (lf 3825541129) (lf 3825541129)) (node (lf 9076798001593970114710) (lf 122605479329812) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360888) (lf 801722100888190996) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 12885450816))) (node (node (node (lf 1122313) (lf 8043645186436697161744) (lf 1122313) (lf 1122313)) (node (lf 66524816023607) (lf 7600959377255090946100) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892515) (lf 122609103208522) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 7748461271151486107698) (lf 3219847) (lf 3219847))) (node (node (lf 10403094675) (lf 119858981978166) (lf 10403094675) (lf 10403094675)) (node (lf 15302459524) (lf 1135020364117164108) (lf 15302459524) (lf 15302459524)) (node (lf 68726792478797) (lf 8117233999950018412552) (lf 68726792478797) (lf 68726792478797)) (node (lf 3473729) (lf 8560280150977884684358) (lf 3473729) (lf 3473729))) (node (node (lf 1564827) (lf 1116978477548240924) (lf 1564827) (lf 1564827)) (node (lf 8781650092016033906830) (lf 1099000913752653832) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028083) (lf 747678904554258444) (lf 139104933028083) (lf 139104933028083)) (lf 3441009)) (node (node (lf 1071961176664227982) (lf 1135007169977434152) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510733373595) (lf 945860936248999974) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 828743701202665492) (lf 16846250203) (lf 16846250203)) (lf 927831143905607708))) (node (node (node (lf 2885787659) (lf 95667980976156) (lf 2885787659) (lf 2885787659)) (node (lf 32439015923739) (lf 8265006136212335362102) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047274567) (lf 115455969452114) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 8117513246216660074546) (lf 3244301) (lf 3244301))) (node (node (lf 10537312389) (lf 136352327729216) (lf 10537312389) (lf 10537312389)) (node (lf 118211393151111) (lf 8265105228598277226574) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449731119) (lf 945830694041763848) (lf 7449731119) (lf 7449731119)) (node (lf 3457359) (lf 1044950569519480914) (lf 3457359) (lf 3457359))) (node (node (lf 15100813457) (lf 8043645193033766928412) (lf 15100813457) (lf 15100813457)) (node (lf 50033618214931) (lf 6376062988) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986667575) (lf 1044932977064558604) (lf 7986667575) (lf 7986667575)) (lf 3375485)) (node (node (lf 8929061901273753084066) (lf 1117002666804314152) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725718605853) (lf 111063492804650) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050845) (lf 1098959680724205588) (lf 17249050845) (lf 17249050845)) (lf 864791194952532022))))) (node (node (node (node (node (lf 155653) (lf 1135007172595253302) (lf 155653) (lf 155653)) (node (lf 3825639475) (lf 123151745384488) (lf 3825639475) (lf 3825639475)) (node (lf 12839492374438441861196) (lf 122610311200810) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1056879) (lf 9003056024455457079316) (lf 1056879) (lf 1056879))) (node (node (lf 111061010333835) (lf 10469605404) (lf 111061010333835) (lf 111061010333835)) (node (lf 12550824091) (lf 8855337980866691924032) (lf 12550824091) (lf 12550824091)) (node (lf 16577798375) (lf 120952655151192) (lf 16577798375) (lf 16577798375)) (node (lf 3457297) (lf 97863783350322) (lf 3457297) (lf 3457297))) (node (node (lf 12282159251) (lf 119860189937736) (lf 12282159251) (lf 12282159251)) (node (lf 1035945575865442438) (lf 8855419057754612645974) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040943823) (lf 1098953083654062088) (lf 16040943823) (lf 16040943823)) (node (lf 3227987) (lf 127550597431384) (lf 3227987) (lf 3227987))) (node (node (lf 6778429481) (lf 7896107269240841109532) (lf 6778429481) (lf 6778429481)) (node (lf 12470512453668770955282) (lf 127556167467020) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880279) (lf 101160975794188) (lf 16577880279) (lf 16577880279)) (lf 3539325))) (node (node (node (lf 1335435) (lf 1117015863829921888) (lf 1335435) (lf 1335435)) (node (lf 134702591025301) (lf 7379508373079091216430) (lf 134702591025301) (lf 134702591025301)) (node (lf 778319) (lf 945860937456959544) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 8560181054193896308774) (lf 2023663) (lf 2023663))) (node (node (lf 9731956875) (lf 15033172008) (lf 9731956875) (lf 9731956875)) (node (lf 2072757) (lf 8855446067257749012544) (lf 2072757) (lf 2072757)) (node (lf 66527500509225) (lf 1099000919389798492) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260709) (lf 9002920936257845018680) (lf 3260709) (lf 3260709))) (node (node (lf 14698373275) (lf 138552290541646) (lf 14698373275) (lf 14698373275)) (node (lf 58829979639883) (lf 860268901815189512) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974505) (lf 828737105475076104) (lf 1974505) (lf 1974505)) (lf 3318163)) (node (node (lf 127005875364007) (lf 8855401011470265925660) (lf 127005875364007) (lf 127005875364007)) (node (lf 1761367) (lf 1004403881905946644) (lf 1761367) (lf 1761367)) (node (lf 113643491687329514818043960) (lf 1044956066809085964) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 1008895936393117712))) (node (node (node (lf 2617434119) (lf 136349106503696) (lf 2617434119) (lf 2617434119)) (node (lf 135801968418983) (lf 9298167915131978907694) (lf 135801968418983) (lf 135801968418983)) (node (lf 876647) (lf 990900776048754758) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 1098979471933243434) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319057) (lf 109963242962996) (lf 1319057) (lf 1319057)) (node (lf 11806492703664705568800) (lf 9150548940839411433544) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1117024664621465800) (lf 990866690986311688) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3359031) (lf 7748542346939895201862) (lf 3359031) (lf 3359031))) (node (node (lf 221199) (lf 783712100156768284) (lf 221199) (lf 221199)) (node (lf 51132458688525) (lf 105012487979016) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846315699) (lf 8560235080896750436360) (lf 16846315699) (lf 16846315699)) (lf 3260777)) (node (node (lf 32438747488267) (lf 864790088797028392) (lf 32438747488267) (lf 32438747488267)) (node (lf 12691900407449987498056) (lf 81371108990996) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056315) (lf 7305712375291212873748) (lf 2056315) (lf 2056315)) (lf 14362632278))) (node (node (node (lf 9740205138888510980100) (lf 9150485859658302554128) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 66524816023593) (lf 927840484519936052) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876069) (lf 111057922941002) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 7748524321546269409330) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 12482871354) (lf 14161240211) (lf 14161240211)) (node (lf 56630687948871) (lf 1135024762163740748) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429788193594314408036) (lf 6789149491433807593480) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211591) (lf 8560235117180634153034) (lf 3211591) (lf 3211591))) (node (node (lf 1564815) (lf 810733699934355484) (lf 1564815) (lf 1564815)) (node (lf 15101190289) (lf 122606686879756) (lf 15101190289) (lf 15101190289)) (node (lf 16712114405) (lf 801731996492808204) (lf 16712114405) (lf 16712114405)) (lf 3178869)) (node (node (lf 1974465) (lf 105558217064488) (lf 1974465) (lf 1974465)) (node (lf 9224371956933029675210) (lf 990896932522786854) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732019293) (lf 8560181044298291658772) (lf 68727732019293) (lf 68727732019293)) (lf 105564055535656)))) (node (node (node (node (lf 548871) (lf 981890282822516800) (lf 548871) (lf 548871)) (node (lf 3825639445) (lf 1008919572671741992) (lf 3825639445) (lf 3825639445)) (node (lf 139103322218715) (lf 860288695843356722) (lf 139103322218715) (lf 139103322218715)) (node (lf 974959) (lf 1044926379994726438) (lf 974959) (lf 974959))) (node (node (lf 42333143965709) (lf 136349911810076) (lf 42333143965709) (lf 42333143965709)) (node (lf 1126004372998078618) (lf 963875879145537600) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040911015) (lf 127558314950744) (lf 16040911015) (lf 16040911015)) (node (lf 3277077) (lf 9003001997752602951730) (lf 3277077) (lf 3277077))) (node (node (lf 14429905047) (lf 138551887888456) (lf 14429905047) (lf 14429905047)) (node (lf 57729259986953) (lf 9150593984532266614870) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040714415) (lf 7748434226463977652232) (lf 16040714415) (lf 16040714415)) (node (lf 3424599) (lf 9003056064037875679324) (lf 3424599) (lf 3424599))) (node (node (lf 1315106070263562244) (lf 9150485866255372320796) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 14698569875) (lf 14966161420) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 1098979471933243404) (lf 16577650871) (lf 16577650871)) (lf 3473791))) (node (node (node (lf 872488965) (lf 9664004112) (lf 872488965) (lf 872488965)) (node (lf 31339772796967) (lf 9297969756748374245422) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 1044940129259290680) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 1044926379995103270) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 11745222791) (lf 98967723868206) (lf 11745222791) (lf 11745222791)) (node (lf 1564735) (lf 963880277192048712) (lf 1564735) (lf 1564735)) (node (lf 108807751456828358694338600) (lf 1099005860212703327) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424553) (lf 945857084065988664) (lf 3424553) (lf 3424553))) (node (node (lf 51129237020685) (lf 136353804124246) (lf 51129237020685) (lf 51129237020685)) (node (lf 99740291179273090748661770) (lf 1004393985495842824) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255348851) (lf 8117459179931387346952) (lf 8255348851) (lf 8255348851)) (lf 3473761)) (node (node (lf 1035927981061849222) (lf 9150593952646429409308) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 103367511432038939215052822) (lf 909808494965243924) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775554745) (lf 6567788569145960087572) (lf 136905775554745) (lf 136905775554745)) (lf 10940022812))) (node (node (node (lf 13355786375) (lf 864770297587630096) (lf 13355786375) (lf 13355786375)) (node (lf 9076653869361651826838) (lf 864790089602433076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13060808272824844976194) (lf 108858899685446) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17249018081) (lf 1044946171204288554) (lf 17249018081) (lf 17249018081))) (node (node (lf 3422724115) (lf 119858847760436) (lf 3422724115) (lf 3422724115)) (node (lf 12953526433) (lf 9298140907827865796680) (lf 12953526433) (lf 12953526433)) (node (lf 7315742763) (lf 6124985639985762959368) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 8117513257211776352326) (lf 3391803) (lf 3391803))) (node (node (lf 1319067) (lf 900805692213231644) (lf 1319067) (lf 1319067)) (node (lf 12322848423038629232654) (lf 1004423672310235144) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68727597867109) (lf 74774039166984) (lf 68727597867109) (lf 68727597867109)) (lf 3244397)) (node (node (lf 1433647) (lf 981883680853491752) (lf 1433647) (lf 1433647)) (node (lf 51133398278219) (lf 122606686912550) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 8117369114535909539860) (lf 8389615675) (lf 8389615675)) (lf 16912769148))) (node (node (node (lf 79174032212100) (lf 8265069165716397735952) (lf 79174032212100) (lf 79174032212100)) (node (lf 136902151184565) (lf 1135006070465986612) (lf 136902151184565) (lf 136902151184565)) (node (lf 7852630117) (lf 115461539430482) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 9002902918560800620594) (lf 3211529) (lf 3211529))) (node (node (lf 29139004465157) (lf 109964048269376) (lf 29139004465157) (lf 29139004465157)) (node (lf 98530627489893313900199942) (lf 1080987063388209228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788193594314358860) (lf 8560036922513145774088) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3162443) (lf 8560280153176907939914) (lf 3162443) (lf 3162443))) (node (node (lf 6509830173) (lf 8855247889082935050268) (lf 6509830173) (lf 6509830173)) (node (lf 123159128375440) (lf 122608834625548) (lf 123159128375440) (lf 123159128375440)) (node (lf 9298276040563618513076) (lf 1044926379994693644) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3252619)) (node (node (lf 32439284441139) (lf 1116998268757737512) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956382669815962) (lf 122606687453222) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619436) (lf 8560199058696801173524) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 123156241842216)))) (node (node (node (node (lf 1106053) (lf 1080973872671359048) (lf 1106053) (lf 1106053)) (node (lf 12416622771) (lf 1008926169741606952) (lf 12416622771) (lf 12416622771)) (node (lf 139103053766813) (lf 105015306551346) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105591) (lf 9002812839971183280166) (lf 2105591) (lf 2105591))) (node (node (lf 9887797112474236461060) (lf 12214255656) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1532061) (lf 1116998268757835840) (lf 1532061) (lf 1532061)) (node (lf 9076870068535266164902) (lf 14966161496) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 891813887195267128) (lf 3391773) (lf 3391773))) (node (node (lf 3959644171) (lf 15033172044) (lf 3959644171) (lf 3959644171)) (node (lf 13490512009) (lf 9150666047623862812768) (lf 13490512009) (lf 13490512009)) (node (lf 13577380161132323242088) (lf 801715507710803976) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3293529)) (node (node (lf 56628003282983) (lf 981870486714155036) (lf 56628003282983) (lf 56628003282983)) (node (lf 2007251) (lf 860278798225293332) (lf 2007251) (lf 2007251)) (node (lf 70926621122649) (lf 111056580591628) (lf 70926621122649) (lf 70926621122649)) (lf 734172510832263184))) (node (node (node (lf 106501) (lf 105562780467216) (lf 106501) (lf 106501)) (node (lf 93696104730989123407757334) (lf 8855337970971087274030) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12987084341976450695200) (lf 1099000916973879352) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067553) (lf 9003056034351061729318) (lf 8658067553) (lf 8658067553))) (node (node (lf 9346855575561) (lf 113261375242286) (lf 9346855575561) (lf 9346855575561)) (node (lf 516143) (lf 1117002666804346952) (lf 516143) (lf 516143)) (node (lf 132506789404873) (lf 666607512983797768) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309867) (lf 101162318233656) (lf 3309867) (lf 3309867))) (node (node (lf 10537361557) (lf 136354072559706) (lf 10537361557) (lf 10537361557)) (node (lf 120410416439435) (lf 828737104602660872) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986896947) (lf 7748542312855034740744) (lf 7986896947) (lf 7986896947)) (lf 3162467)) (node (node (lf 7046766631) (lf 837765192095219752) (lf 7046766631) (lf 7046766631)) (node (lf 999917328870719638) (lf 1004418175557320724) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641238713) (lf 8560036929110215540756) (lf 136905641238713) (lf 136905641238713)) (lf 12215148598))) (node (node (node (lf 13355901063) (lf 1008885487810969616) (lf 13355901063) (lf 13355901063)) (node (lf 31339772813353) (lf 8855301945472603127860) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876131) (lf 945866978798223434) (lf 1876131) (lf 1876131)) (node (lf 9482761497348356702400) (lf 127550328864810) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 5570256915) (lf 138550545711156) (lf 5570256915) (lf 5570256915)) (node (lf 1876169) (lf 9298239987019668127816) (lf 1876169) (lf 1876169)) (node (lf 137454927306954) (lf 7305577260705321746440) (lf 137454927306954) (lf 137454927306954)) (node (lf 3375425) (lf 1044943972181147718) (lf 3375425) (lf 3375425))) (node (node (lf 1826977) (lf 981870486713860124) (lf 1826977) (lf 1826977)) (node (lf 16040714443) (lf 1098953083654234120) (lf 16040714443) (lf 16040714443)) (node (lf 13724918087124272316468) (lf 1044909887589253128) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3285391)) (node (node (lf 11142328850567594819598) (lf 864791188308672552) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510733439179) (lf 1004403883113906214) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 7305739396888977145876) (lf 16980599003) (lf 16980599003)) (lf 864780749122306076))) (node (node (node (lf 109960827576454) (lf 9298122862643030704144) (lf 109960827576454) (lf 109960827576454)) (node (lf 136352328261814) (lf 8855446060660679245876) (lf 136352328261814) (lf 136352328261814)) (node (lf 1908965) (lf 1004423677276291154) (lf 1908965) (lf 1908965)) (node (lf 3326217) (lf 8560199075189475590194) (lf 3326217) (lf 3326217))) (node (node (lf 10182836931262867980292) (lf 119859653066816) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 118211393167559) (lf 1135039055815114828) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211023) (lf 828737101985300488) (lf 7584211023) (lf 7584211023)) (node (lf 3342667) (lf 1044950569250914386) (lf 3342667) (lf 3342667))) (node (node (lf 10805813393) (lf 7379562406379015110684) (lf 10805813393) (lf 10805813393)) (node (lf 131956429357200) (lf 115455096930316) (lf 131956429357200) (lf 131956429357200)) (node (lf 8121147479) (lf 127550328487948) (lf 8121147479) (lf 8121147479)) (lf 3539321)) (node (node (lf 11289920813158069854226) (lf 981894675969933352) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 53332555816989) (lf 105015708942378) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599029) (lf 990873288056700948) (lf 16980599029) (lf 16980599029)) (lf 819754099167117364)))) (node (node (node (node (lf 1138823) (lf 1080977171206242382) (lf 1138823) (lf 1138823)) (node (lf 16443154611) (lf 1135030259721961512) (lf 16443154611) (lf 16443154611)) (node (lf 1135030266232520860) (lf 1098976173398417458) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056439) (lf 8560118003799113007142) (lf 2056439) (lf 2056439))) (node (node (lf 3154255887) (lf 622632) (lf 3154255887) (lf 3154255887)) (node (lf 1581213) (lf 8265123235300205346880) (lf 1581213) (lf 1581213)) (node (lf 62129454227529) (lf 1044956066809110620) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522847) (lf 9002902921859335503928) (lf 3522847) (lf 3522847))) (node (node (lf 12550643867) (lf 117661569302606) (lf 12550643867) (lf 12550643867)) (node (lf 15638012041) (lf 12818571352) (lf 15638012041) (lf 15638012041)) (node (lf 1657395039200706664) (lf 7748461248061741924360) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3244381)) (node (node (lf 56628003266567) (lf 1134992876326453276) (lf 56628003266567) (lf 56628003266567)) (node (lf 1810581) (lf 801722103908155412) (lf 1810581) (lf 1810581)) (node (lf 70926621024313) (lf 120952453791756) (lf 70926621024313) (lf 70926621024313)) (lf 864780748316999696))) (node (node (node (lf 1220741) (lf 117657408552976) (lf 1220741) (lf 1220741)) (node (lf 101717107859607) (lf 9150512897748741242926) (lf 101717107859607) (lf 101717107859607)) (node (lf 1153045214564941984) (lf 1004418178912763974) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034753) (lf 1098976173398310954) (lf 8658034753) (lf 8658034753))) (node (node (lf 1224996691971768328) (lf 136351119769646) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1564847) (lf 9150512912042392404040) (lf 1564847) (lf 1564847)) (node (lf 136905372803273) (lf 891787497707765768) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522863) (lf 9003002001051137835064) (lf 3522863) (lf 3522863))) (node (node (lf 14832345237) (lf 138553498501216) (lf 14832345237) (lf 14832345237)) (node (lf 128656686538890) (lf 1004413776705437704) (lf 128656686538890) (lf 128656686538890)) (node (lf 16846332147) (lf 909801898767892488) (lf 16846332147) (lf 16846332147)) (lf 3309923)) (node (node (lf 7046897705) (lf 927837185984806952) (lf 7046897705) (lf 7046897705)) (node (lf 53332287348809) (lf 990873288258060308) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153058410315284664) (lf 909808493555695636) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 13423108168))) (node (node (node (lf 22541129293831) (lf 8855301925681393827856) (lf 22541129293831) (lf 22541129293831)) (node (lf 66524279136297) (lf 8043681235024925491252) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990891) (lf 990902975072010314) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 828760193877082162) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 123157516910646) (lf 12013707411) (lf 12013707411)) (node (lf 1630279) (lf 981902372551442508) (lf 1630279) (lf 1630279)) (node (lf 68727060930661) (lf 8559955857719852957704) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506497) (lf 990900776921169990) (lf 3506497) (lf 3506497))) (node (node (lf 1826971) (lf 1134992876326158364) (lf 1826971) (lf 1826971)) (node (lf 15101190345) (lf 105013292728332) (lf 15101190345) (lf 15101190345)) (node (lf 16712114419) (lf 828743699054886924) (lf 16712114419) (lf 16712114419)) (lf 3457393)) (node (node (lf 1581231) (lf 900822184887795752) (lf 1581231) (lf 1581231)) (node (lf 138003542139035) (lf 945847187588923430) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846250171) (lf 8117396136133673811988) (lf 16846250171) (lf 16846250171)) (lf 981874339434151964))) (node (node (node (lf 5033271307) (lf 98966515908636) (lf 5033271307) (lf 5033271307)) (node (lf 67623924949035) (lf 9298023804341949300790) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047274535) (lf 122609640243282) (lf 7047274535) (lf 7047274535)) (node (lf 3260685) (lf 8560235103986494619698) (lf 3260685) (lf 3260685))) (node (node (lf 12147990677) (lf 138551351017536) (lf 12147990677) (lf 12147990677)) (node (lf 1035945575865450695) (lf 9150548944137946316878) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16175194347) (lf 74772696612872) (lf 16175194347) (lf 16175194347)) (node (lf 3490127) (lf 9003056058540317540434) (lf 3490127) (lf 3490127))) (node (node (lf 15101075617) (lf 8855301932278463594524) (lf 15101075617) (lf 15101075617)) (node (lf 63228026183699) (lf 14965997580) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130803) (lf 1098976173398310924) (lf 16712130803) (lf 16712130803)) (lf 3391869)) (node (node (lf 8929043885775664726162) (lf 1135017065582231592) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 68725987057741) (lf 111057050353706) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980549853) (lf 8560280123490093989908) (lf 16980549853) (lf 16980549853)) (lf 900819991971561526))))) (node (node (node (node (node (lf 548869) (lf 927843788759089210) (lf 548869) (lf 548869)) (node (lf 3557187605) (lf 131948912148520) (lf 3557187605) (lf 3557187605)) (node (lf 12839366271999406604316) (lf 127558314950698) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1056863) (lf 1098959680724369428) (lf 1056863) (lf 1056863))) (node (node (lf 15944059559947) (lf 117658213859356) (lf 15944059559947) (lf 15944059559947)) (node (lf 16845856947) (lf 9150485886046581620800) (lf 16845856947) (lf 16845856947)) (node (lf 15638257863) (lf 122610311200856) (lf 15638257863) (lf 15638257863)) (node (lf 3490065) (lf 1098976173398622258) (lf 3490065) (lf 3490065))) (node (node (lf 14429642899) (lf 123158724870216) (lf 14429642899) (lf 14429642899)) (node (lf 1646665) (lf 9150566962934502342742) (lf 1646665) (lf 1646665)) (node (lf 16040943791) (lf 6789203534629336137736) (lf 16040943791) (lf 16040943791)) (node (lf 3277139) (lf 1099005860212703320) (lf 3277139) (lf 3277139))) (node (node (lf 160532187643908) (lf 8043681221830785957916) (lf 160532187643908) (lf 160532187643908)) (node (lf 14698602707) (lf 127550328922124) (lf 14698602707) (lf 14698602707)) (node (lf 16577880247) (lf 990893079265738764) (lf 16577880247) (lf 16577880247)) (lf 3359103))) (node (node (node (lf 1335443) (lf 1117024659922944112) (lf 1335443) (lf 1335443)) (node (lf 16443154581) (lf 810743595539005486) (lf 16443154581) (lf 16443154581)) (node (lf 1843423) (lf 105015709204536) (lf 1843423) (lf 1843423)) (node (lf 2023647) (lf 7748542329347709157414) (lf 2023647) (lf 2023647))) (node (node (lf 9731956871) (lf 16107044904) (lf 9731956871) (lf 9731956871)) (node (lf 16980025501) (lf 9150666030031676768320) (lf 16980025501) (lf 16980025501)) (node (lf 108807751488355205487820872) (lf 127550597431391) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309861) (lf 945857082723811384) (lf 3309861) (lf 3309861))) (node (node (lf 8043618171440365453450) (lf 119861129461846) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 50033081278475) (lf 666607518017028104) (lf 50033081278475) (lf 50033081278475)) (node (lf 2105585) (lf 9002839845076273135624) (lf 2105585) (lf 2105585)) (lf 3375457)) (node (node (lf 819750800901554310) (lf 9298122869240100470812) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48934106587207) (lf 891817739512496148) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445145505848) (lf 127550597431308) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1080953530431176720))) (node (node (node (lf 4765048839) (lf 138548129792016) (lf 4765048839) (lf 4765048839)) (node (lf 7010591510958326464662) (lf 6863008549512073887796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942183) (lf 1004423676470984774) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 909835981346619434) (lf 17249050865) (lf 17249050865))) (node (node (lf 1204243) (lf 12080218164) (lf 1204243) (lf 1204243)) (node (lf 1441222253865320480) (lf 9298122893429356281928) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1117024664621449416) (lf 1044909887320064008) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3424567) (lf 8117477228414757322822) (lf 3424567) (lf 3424567))) (node (node (lf 188431) (lf 810733698323644444) (lf 188431) (lf 188431)) (node (lf 59928551710733) (lf 74773166751752) (lf 59928551710733) (lf 59928551710733)) (node (lf 16309182643) (lf 945830695786921992) (lf 16309182643) (lf 16309182643)) (lf 3309929)) (node (node (lf 58827831894059) (lf 900818886352863272) (lf 58827831894059) (lf 58827831894059)) (node (lf 1549291054346977352) (lf 122605479493652) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 8389615731) (lf 7453286327881157722132) (lf 8389615731) (lf 8389615731)) (lf 15033720928))) (node (node (node (lf 79791760605864921497911300) (lf 963849490866470928) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11511308769138242388008) (lf 981883680853688372) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 7315726437) (lf 122609103372362) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 891810588660383794) (lf 3326211) (lf 3326211))) (node (node (lf 14161436819) (lf 117660227125306) (lf 14161436819) (lf 14161436819)) (node (lf 47834057990151) (lf 1008926169741606988) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429734148749317144652) (lf 7453232278088559411208) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3260743) (lf 990902974870650954) (lf 3260743) (lf 3260743))) (node (node (lf 8191210140627507527822) (lf 7600869292068403839004) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16175079625) (lf 105015306240012) (lf 16175079625) (lf 16175079625)) (node (lf 16712114357) (lf 828753594659684364) (lf 16712114357) (lf 16712114357)) (lf 3277173)) (node (node (lf 1974417) (lf 963875879145439272) (lf 1974417) (lf 1974417)) (node (lf 8191345281055680184474) (lf 1004423674323501094) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558125) (lf 9002902902068126203924) (lf 70926889558125) (lf 70926889558125)) (lf 105557613084712)))) (node (node (node (node (lf 155659) (lf 1080969474624847936) (lf 155659) (lf 155659)) (node (lf 7852204085) (lf 1008923970718318632) (lf 7852204085) (lf 7852204085)) (node (lf 123709890977949) (lf 1004411580500721714) (lf 123709890977949) (lf 123709890977949)) (node (lf 909407) (lf 1098969576328478758) (lf 909407) (lf 909407))) (node (node (lf 9887580933094851559428) (lf 138548935098396) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1581243) (lf 981890277923455040) (lf 1581243) (lf 1581243)) (node (lf 16577781959) (lf 7248478271) (lf 16577781959) (lf 16577781959)) (node (lf 3293461) (lf 1044932977333436466) (lf 3293461) (lf 3293461))) (node (node (lf 963870385950048390) (lf 13825065036) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 57730333745161) (lf 9298167937122211463254) (lf 57730333745161) (lf 57730333745161)) (node (lf 8855513644349823500462) (lf 801715506368626696) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178841) (lf 1099005860212736104) (lf 3178841) (lf 3178841))) (node (node (lf 160535408967684) (lf 9298059818845317169180) (lf 160535408967684) (lf 160535408967684)) (node (lf 1089990970954113170) (lf 134153237331980) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2039929) (lf 108857557303308) (lf 2039929) (lf 2039929)) (lf 3506559))) (node (node (node (lf 1409359877) (lf 95667175669776) (lf 1409359877) (lf 1409359877)) (node (lf 30239992635415) (lf 864786791067549742) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843297) (lf 1044936275599810616) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 8560280133385698639910) (lf 2105473) (lf 2105473))) (node (node (lf 13892968591) (lf 105564793733166) (lf 13892968591) (lf 13892968591)) (node (lf 532543) (lf 981894675969966152) (lf 532543) (lf 532543)) (node (lf 108807751488355205487591464) (lf 1099005867393450088) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3162411) (lf 9002956965054864048184) (lf 3162411) (lf 3162411))) (node (node (lf 85837127537679366701088780) (lf 138552827412566) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 99740291233316286277107722) (lf 122604673646600) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7852679251) (lf 8560181037701221892104) (lf 7852679251) (lf 7852679251)) (lf 3490145)) (node (node (lf 8486322024707295297670) (lf 9150666010240467468316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 135804116164807) (lf 1004413777510744084) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456441) (lf 6789149498030877360148) (lf 136905775456441) (lf 136905775456441)) (lf 1335336))) (node (node (node (lf 11208351879) (lf 900799095143464976) (lf 11208351879) (lf 11208351879)) (node (lf 9076653868811560468630) (lf 7600923348458071916596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 122608834936902) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 111057922768938) (lf 17249018049) (lf 17249018049))) (node (node (lf 5570207763) (lf 123157382692916) (lf 5570207763) (lf 5570207763)) (node (lf 581699) (lf 8855446071655795523656) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 666607514460258312) (lf 7181262891) (lf 7181262891)) (node (lf 3440955) (lf 8560235114981610897478) (lf 3440955) (lf 3440955))) (node (node (lf 1319063) (lf 85767007567900) (lf 1319063) (lf 1319063)) (node (lf 12322920488879339945998) (lf 1044909887320743944) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727597867061) (lf 1098953083654438920) (lf 68727597867061) (lf 68727597867061)) (lf 3260781)) (node (node (lf 25841409253391) (lf 1008905279020367912) (lf 25841409253391) (lf 25841409253391)) (node (lf 67626072694859) (lf 860285396503117862) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255135803) (lf 8560090972305744085012) (lf 8255135803) (lf 8255135803)) (lf 16912449603))) (node (node (node (lf 900799099506311300) (lf 8043744265628499492880) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105565532897460) (lf 8265069185507607035956) (lf 105565532897460) (lf 105565532897460)) (node (lf 893029) (lf 115455096979538) (lf 893029) (lf 893029)) (node (lf 3227913) (lf 7748542335944778924082) (lf 3227913) (lf 3227913))) (node (node (lf 1243008891726479364) (lf 12885524544) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 98531217785703672605851654) (lf 1117015860944044108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 747672312182259720) (lf 1957999) (lf 1957999)) (node (lf 3244363) (lf 9003002010946742485066) (lf 3244363) (lf 3244363))) (node (node (lf 4362346513) (lf 9297969746852769595420) (lf 4362346513) (lf 4362346513)) (node (lf 131955221397648) (lf 111057050353676) (lf 131955221397648) (lf 131955221397648)) (node (lf 2023543) (lf 91266713174028) (lf 2023543) (lf 2023543)) (lf 3408249)) (node (node (lf 32439150206995) (lf 1135012667535654952) (lf 32439150206995) (lf 32439150206995)) (node (lf 1810525) (lf 1098983323579875366) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227619420) (lf 9002920916466635718676) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 131952334995496)))) (node (node (node (node (lf 1138821) (lf 1117002669690388552) (lf 1138821) (lf 1138821)) (node (lf 101716973740181) (lf 1135026961187029032) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980386013) (lf 1004423675128807474) (lf 16980386013) (lf 16980386013)) (node (lf 2105583) (lf 7748461264554416341030) (lf 2105583) (lf 2105583))) (node (node (lf 1171471) (lf 12482723880) (lf 1171471) (lf 1171471)) (node (lf 2072763) (lf 1135012667535753280) (lf 2072763) (lf 2072763)) (node (lf 1908841) (lf 134153237332056) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 8117459206319666413624) (lf 3490077) (lf 3490077))) (node (node (lf 6107389979) (lf 16107044940) (lf 6107389979) (lf 6107389979)) (node (lf 15638012103) (lf 9298240000213807661152) (lf 15638012103) (lf 15638012103)) (node (lf 1657386792662171752) (lf 9002812823478508863496) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3391835)) (node (node (lf 56627600613383) (lf 1008892084881031196) (lf 56627600613383) (lf 56627600613383)) (node (lf 1728661) (lf 1004393986301149204) (lf 1728661) (lf 1728661)) (node (lf 66528306077785) (lf 1044946171204288524) (lf 66528306077785) (lf 66528306077785)) (lf 89619861667856))) (node (node (node (lf 172037) (lf 109960827043856) (lf 172037) (lf 172037)) (node (lf 101717107957927) (lf 9298059828740921819182) (lf 101717107957927) (lf 101717107957927)) (node (lf 12987084341976450662432) (lf 1004413780866187334) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067521) (lf 1098969576329019430) (lf 8658067521) (lf 8658067521))) (node (node (lf 1224988445433233416) (lf 117659421818926) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1581247) (lf 1135017065582264392) (lf 1581247) (lf 1581247)) (node (lf 136904835915977) (lf 747672307484426248) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326251) (lf 1098979471933505592) (lf 3326251) (lf 3326251))) (node (node (lf 14832345243) (lf 138553095848026) (lf 14832345243) (lf 14832345243)) (node (lf 129207314768011) (lf 891787499385962504) (lf 129207314768011) (lf 129207314768011)) (node (lf 8255332435) (lf 909801897425715208) (lf 8255332435) (lf 8255332435)) (lf 3195235)) (node (node (lf 57728185999399) (lf 864786790262095912) (lf 57728185999399) (lf 57728185999399)) (node (lf 1108007568553951382) (lf 105013293285396) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956185273) (lf 747678909252026388) (lf 141303956185273) (lf 141303956185273)) (lf 12483584058))) (node (node (node (lf 13356032135) (lf 8264952072126085890064) (lf 13356032135) (lf 13356032135)) (node (lf 66524279136309) (lf 9298023803242437673012) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925351) (lf 1004418179181199434) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 127550597431338) (lf 3162371) (lf 3162371))) (node (node (lf 5570453523) (lf 105565330604086) (lf 5570453523) (lf 5570453523)) (node (lf 1646725) (lf 9298276015816687157320) (lf 1646725) (lf 1646725)) (node (lf 68727060930667) (lf 7453151213295266594824) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408193) (lf 108858899628102) (lf 3408193) (lf 3408193))) (node (node (lf 1269911) (lf 1008892084880736284) (lf 1269911) (lf 1269911)) (node (lf 13893197967) (lf 1098983321566609416) (lf 13893197967) (lf 13893197967)) (node (lf 13724936101522781798452) (lf 9003056017858387312648) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3375473)) (node (node (lf 11745419407) (lf 900819985864507432) (lf 11745419407) (lf 11745419407)) (node (lf 138003542139091) (lf 1004411579695415334) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 7453313349478921994260) (lf 16846315739) (lf 16846315739)) (lf 864776894858919964))) (node (node (node (lf 109960827576452) (lf 8265123208911926280208) (lf 109960827576452) (lf 109960827576452)) (node (lf 136352328261812) (lf 9298167918430513791028) (lf 136352328261812) (lf 136352328261812)) (node (lf 2007269) (lf 1044950569250971730) (lf 2007269) (lf 2007269)) (node (lf 3178765) (lf 9002920932959310135346) (lf 3178765) (lf 3178765))) (node (node (lf 1243022086335799300) (lf 123158187999296) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 127008023060679) (lf 1135043453861691468) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584210991) (lf 891787497708011528) (lf 7584210991) (lf 7584210991)) (node (lf 3359055) (lf 115455969394770) (lf 3359055) (lf 3359055))) (node (node (lf 12953329821) (lf 864776895462899740) (lf 12953329821) (lf 12953329821)) (node (lf 1728595) (lf 122609640030220) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 97862440861708) (lf 8121147447) (lf 8121147447)) (lf 3187075)) (node (node (lf 11289920815357227327506) (lf 1008916274136809512) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 68725718605901) (lf 122608834625578) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599005) (lf 1044916484390453268) (lf 16980599005) (lf 16980599005)) (lf 1135006073083625524)))) (node (node (node (node (lf 1204359) (lf 1135020366734786638) (lf 1204359) (lf 1204359)) (node (lf 134702322573461) (lf 1135039055815114792) (lf 134702322573461) (lf 134702322573461)) (node (lf 794719) (lf 1099000916571226162) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 828753598149492774) (lf 2056431) (lf 2056431))) (node (node (lf 5301739535) (lf 13825065000) (lf 5301739535) (lf 5301739535)) (node (lf 2072769) (lf 8855419045659984740416) (lf 2072769) (lf 2072769)) (node (lf 66528037642313) (lf 1044957723861254236) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178789) (lf 909828285704781880) (lf 3178789) (lf 3178789))) (node (node (lf 14698127515) (lf 119860592590926) (lf 14698127515) (lf 14698127515)) (node (lf 15638012041) (lf 105012487356424) (lf 15638012041) (lf 15638012041)) (node (lf 16175194345) (lf 828737104132898824) (lf 16175194345) (lf 16175194345)) (lf 3277149)) (node (node (lf 10847144907794660253702) (lf 8265069172313467502620) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 16443482261) (lf 1004400583371014164) (lf 16443482261) (lf 16443482261)) (node (lf 66527500640313) (lf 127550328864780) (lf 66527500640313) (lf 66527500640313)) (lf 927831143100301328))) (node (node (node (lf 1105927) (lf 119856431841296) (lf 1105927) (lf 1105927)) (node (lf 135802102669479) (lf 9298086850338686091310) (lf 135802102669479) (lf 135802102669479)) (node (lf 843877) (lf 108864469663814) (lf 843877) (lf 843877)) (node (lf 8657969249) (lf 909828284765110314) (lf 8657969249) (lf 8657969249))) (node (node (lf 1187983) (lf 138550143057966) (lf 1187983) (lf 1187983)) (node (lf 1581121) (lf 8043744296414825070664) (lf 1581121) (lf 1581121)) (node (lf 1117024664621465828) (lf 909801896485683208) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162419) (lf 1044936275868319800) (lf 3162419) (lf 3162419))) (node (node (lf 990879889489084564) (lf 136355548954736) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 128657491845258) (lf 945860934235734024) (lf 128657491845258) (lf 128657491845258)) (node (lf 16443662547) (lf 9002920909869565952008) (lf 16443662547) (lf 16443662547)) (lf 3342691)) (node (node (lf 7046766601) (lf 1008901980485435432) (lf 7046766601) (lf 7046766601)) (node (lf 66526963769431) (lf 1004423673115541524) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521933496) (lf 1044916484390076436) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1335372))) (node (node (node (lf 22541129293829) (lf 9150449830861283524624) (lf 22541129293829) (lf 22541129293829)) (node (lf 35737953542185) (lf 8265042163909842763828) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925283) (lf 1004423676739420234) (lf 1925283) (lf 1925283)) (node (lf 3252619) (lf 8117396152626348228658) (lf 3252619) (lf 3252619))) (node (node (lf 12013723795) (lf 136351656640566) (lf 12013723795) (lf 12013723795)) (node (lf 47834058006599) (lf 1008923970718318668) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129722662989) (lf 666607518889443336) (lf 62129722662989) (lf 62129722662989)) (node (lf 3522881) (lf 1044943972449714246) (lf 3522881) (lf 3522881))) (node (node (lf 1237135) (lf 7084333436405832597532) (lf 1237135) (lf 1237135)) (node (lf 16174932169) (lf 81370235961356) (lf 16174932169) (lf 16174932169)) (node (lf 16980549875) (lf 81369766199308) (lf 16980549875) (lf 16980549875)) (lf 3482023)) (node (node (lf 1433745) (lf 102259682132008) (lf 1433745) (lf 1433745)) (node (lf 138003407855819) (lf 1004418176765280294) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 8560117993903508357140) (lf 16846119099) (lf 16846119099)) (lf 1080953531236483100))) (node (node (node (lf 5033517067) (lf 100066027552796) (lf 5033517067) (lf 5033517067)) (node (lf 11585104751532957909034) (lf 864793388137316410) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7986798631) (lf 1098993770618060882) (lf 7986798631) (lf 7986798631)) (node (lf 3293453) (lf 9002956961756329164850) (lf 3293453) (lf 3293453))) (node (node (lf 810733704834072708) (lf 13422395464) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 963883583378350214) (lf 8855446074954330406990) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16175194343) (lf 990866690986557448) (lf 16175194343) (lf 16175194343)) (node (lf 3539279) (lf 1044956066809086040) (lf 3539279) (lf 3539279))) (node (node (lf 1008911880453062800) (lf 9298023790048298139676) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12470512453668972421186) (lf 120952655151116) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130791) (lf 891813885987192844) (lf 16712130791) (lf 16712130791)) (lf 3416479)) (node (node (lf 8929061900174174208146) (lf 113254932774952) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332555702301) (lf 122609640030250) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153060609606975708) (lf 990873289130475540) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 100066497495094))))))
set_option maxRecDepth 524288 in
private def p26377 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ca7e2c181091206a27e1c09d03a93f06318854f0bdd142e7de81ca8a0f142c28384629f7f0e9c1e441cb80f6072a7decf3f0ced3c6678c88d31182096c4614fbb8c3a184c2e04fb98c6617ba332c2d1099e19947dbc07f03953ed6067803704263d8c7d9cf5901e51a3e392868e9f63148c28f862c8d231b4c3484faf88ae11642f04fad88a2114c2f04f1b89263c6a7d5c6230c3e18740d2824f02be076a7d4c4f7056a02740e94fa78efa1dfc3ac4fa58c6e0b127d1c41f0c7e10d27d0c46f099a01ec7c081c91e7e1a7a7cfc531019a03cc0fa86bf0d153e767c686450c593e6e216842b06093e662d785b70c593e5e03f81c88d7f1ddc35f4f9581ce0e3a119c2b304653c461578f109f27047c08d833a9edf0abc31f8f6f1f061b5435cc7890d7104be20f8435025e3e463948f8f8efe1a527c6c5d30ba2118a0d5c18103553c6e0c08f1a9f1711cc2da84be9f13051405c4f8782260f4a7c2c4f70a353e0e27b819303a93dee2eb838b07d13dd620f81731e2210d47b9c6dd0e5f1cc43974f6f856609647884f5f8b9e045c1404f358572177427e862c9d4f109c20c843c9cbb10a415c85df0c591de601e82da8e9b151c07381fc8d1b11ac0c6466d8902011c17846618366197e0c5865980ce170e35083b18ef219b2060c0c108ea3aca060c0c11a3e06fc01883b11d3e119475a84cb03161a8c32f874d0b8613ac1a38d848b87030468f81bf0062119475a818b0d4a198434684771d6e17a47588391073a3a9c6ed80cf042603ca2dfc5c30c2a16fa1d8c3b108a219641678e951c830d4c19e46e38c8e17fa32cc3b10182347c2328451037e0cf40c5869f0cb21b8c7af8353061a3a52383cf790d451abe09480fe8d5706fc0c543b18182347c6c2802d1c82007423b8eb708ca113c75a81bf099a062c34f86a30cb2197c39a874d075e3ac41c88ea705a614bc226847b1d2a0c447aa43af8bd20d2427540c188ee3adc22a8453089e309c060801d004601e43838447089614bc2988ea71cba3ad47208d85006a3dbc34f86590d561abc0e58f7304f2386410081b5045606840238e95062a0c0c1d883af04991c1e75a80c11e6a11dc75b84651d3e361401a87071c323dcc35786590d3e3dbc7c082091cb93dce0608e41099a01e400e8455089e07240e681aa8e0f03046c280351c82133400e8465089e11f40da818b0d3e196439a844d059e3a5418a8f54818311dc75b846508aa11447b98f7b00763ad401480c11bb600dc7c18f851c3211f47ba869f0d4a196433087350e0e0b44265844c9f0b11dc75b8f7308aa3dec01d80291f0603046ed80371d6a1194228844f035639040e684cd031e1a7c35286590cc21abc0e4807f0e0f1c1c74f4f838a5e14c475380e71cb93dfe2f485568e0f1c1c19f40c188ee3adc7b98f7b08aa00ec01480dd1cba14c42328eb501823dfc0c440c19ee611542278c27185206d470c81ab03ae03027c0c035031d3dfe35286610ece155c2f4839d1d613df626584e69ef7115410982091bb6397401c80dd00513dde26684e69ee73dcc01a8d849ee73dcc7bb4f798eda1d327bbc04b1c323dd623281b503153dce00f803f009a3a5475a869f0cb21cd435786ab0096386423d82cf08ee3adc232845508a606d40d0822b1c82133422685311cba080413c81cb00f63612060c455007200a406c80c100d93dc63a584e69ebf0d2c1a98e9508f6010c17747078e0e1d9c7af85570bd23ac27b7c4751d66119422a8453089e309c6148f630316063c6ed81bf036a080c01e80dd1a3e38640ff81fd0096090c0d58285005202ac0b3813901fd3db62c6810d04953dae06180709ed314441b74f5586a60c0279aceb500f23d546ed8d85068e3ad426582d108ee3adc232839d072e3ac475385e9079a3d3c79a832e9eab361475a84cb00f23d52376c6ed0eee1a7a7b3c5450bbe07fa7b2c0cf01e93d8e2388213031d3d862c6810d076d3d7e1e583d51d4e3d76169852f019e0e127adc0f51eb31a947abc7550d193d56237803505a20d1c7aa8eb70426063c34f86a30cb2197c37687350cf61d34196832f0126024427584e706960fec05985111d620e441b7831906223a9c7598e950a5e11ec2264f5585a20e541cd8ea71d620f340968345065e024c7a9c6ed0eee19da276c5ab0b6218b204ac12d0692025203bc5d507d101d603b801500e913a6244823d00a606b2220c4ed088213a27a8c0d901fd3d3e265834309d53d36231850f0a7a18b206cc0db01b2059a7a5c6bf0eee1d927a4c31106a60b6c228833c9e8f10b4286835a9e2f060c10f8f168dd31c943744f458c22146c3c387890ead3d0e3bb86ec9e8319643714f3f8eee1aba79ec2c904ed3cee3308706800f001c000874388f60bba32dc65b0e851b0633086c08dcb196c3724f398dde1db43824665865a199435a4f3789d63cd637687770e953cce18882da9e6318cc28d4f2f88ea3cb618c82da8de7149426046658cca1bca795c7770d551ac63b686b09e5302f4793c72d0d0b1d7c3424f25820e042c0144f23821204140144f21885202a40538029071a0fa41f384d306793c7e2ea811f07d13c7604e80ba9e37015c0d642c7855e0b1a78ccf191e36095c46b4f1b91f63c66130825311bd3c5e06e854103f93c5608d811f067d3c4e0188037006a32d2788c1730589) (q (ReplayFast.packedGroup 6 0x5a4319808d20991316262844f098d3e260b486870d2e3e22824c08d02d24124793cf270171421e1c383b683f3421c09081f8a11b01040d050878e9a421c0fd508b82da41222f8c5cb0be126b684589ad08062bba845c40107fa266a844c1ff1ece151c1f450878a8a0fa2842c11901f204fa841c1ed1ebd420606e81f8a0ff04341dc50218c6a4082119c57b046541f600f80fe8cd319a437f469588021a5283dc3871ec141e633186b4a0ef19247fb47298e2e1ca283ac2c720e704cc838c6970db941be04f80b8a09b1384826411b8232046c014506d8a4e3a9a121c1670486076a37cc7170df141ae329843ca0d3128c0308fcca0cf13ac832c6810ea5418e19190618dee0d3a82fc5850c594176191905b89f60d3a82cc5430c59074e27d81d2a0af12b482ac65b0d413c5678a835aa0a71b743978436a0a30134037504f82fa19963248664a09b027427b8f1c9fcb3f9405c504b813a02e2824c401208f18d421a50458e5a1d7434287270d72027427b8f850ee606e405d50438222173414150418c6e40fe163903d8be240ee3b386d6a073024c256865b0cf140de0b98f869f8718fc7e18fdea04f19048135035828a40aa819c5cf06460f4a818c0a306a1408e0b59022a05f0e1c1f6500189ea4002816c09f06a20c3428d502b858e401405c502989ee409e80490259ff61462807c4e10c66100c08985cb064617c480783d2a04710047c350219f8610d27c4cf890265407e24481aaa03b18dc163501b823e0faa80cc4f5069d405e03080baa02b124c181501382260fec808c5cb07a5403e3698782a01b3dec805c70709d5147609285df07d5145e28e86050a2d40260b590078c820b1a802c6870db9400e32182c69f0f190c7c35001813e0d3a7ffc75d0a353e460998f9108693ff62ea83ea9ff71b7c3b14ff982f610f27fbc17b0cc93fd6075813e9fe705e421e4ff18322093a7f7c419027d3fb62518feb89ea146a7f4c4351fcf1cbc3b04fe58dee1a0a7f1c1e300e93f8606180749fbb13ec0ea4fcd81761a2428d4fc78b960f427e1c5f10ece1ca27d2cfdf1e4e02ea7cbcf7f05893e1e1638f7f8dba1cbc21a4f758d6e1a6a7b1c6630d313ca67948fde9e43052c39d4f1d81721464344c6890ec51e462e587308f1f027c05d478d81ce151c0ff478b8bde11b42f84789814a3c823c3c30d1f8d04be0b6812e8cc300c4330477f805e03ca04ac03301291df62368f7e875f11b41d74777855e3dd2332c4271fb901fe03f86648ee70ad47e1476d9faa3f323afc2af1f491d0e2678f968e6310847c34725859e1d0a38cc0371ec5074e15a81d286630b4419846e182de3c7221ac41f08690bae16782ea85e30b3c1784235856608d20eac2b503a90cb6168832c84ff0ac413f42c5855e0b12161c2af05850b0615782c087070b4c1c142ed859e0bb2177c2cf05dd0bce16782f286ff0b4c1bf438185a60e021e9c42107a50d3e212834e8cd31b8433446df8dc21b7a35ec6e10d791a26370868882971cc40a546978e621a5a37ec7310df91b4e39887188d0f1cc434340138da6004a354c6d30d511a0636986808ceb1b4c33a46638e4a198a390c7250e411c5639287148cff1c9433f47098e4a1c22024c75f00911d763af875c8df71d7c37d470d8ee61c323b3c77f0ef91c5e3bf87168d9b1dfc36647398f121ce2333c7890ccd1bde3c486f68d971e2436546c58f121b123aac7550ecd1c7e3aa871e8e271d5438946c98eaa1b2238ec76d0e391bbe3b686ee8cf71db433d469d8eee1a7232bc7770cad1c063bb87008c231e34308473f8f22184239ec78b0c211cee3c786108e731e1c308444d8e76113239bc73908991cd639b844c8d3b1cd4226469b8e7e113234cc73d0899052e34d814a8cd31a740a546678d32052a024c6690091004e33380128cc7198c009465d8cba004a32bc65700251a560b6841f086a1ca43bf8695022204c43be85cd0bde1c9c3c486cb04160a06158828085070ac414143d188420f421d5c42307550eb621183ac869b10941a64351884a0d42195c2d106550cbe168832e86530b44194438585a60e12218c41f086110ce0b9843280ef10a403b4fcb83023f2a7efc1711f453c463218f109f6f133c7db4f958a8e3e527bdc46f1f013a9e0bc8ea69ecf060c7b34f5f85623d7a336c2cf0cd93c7e2148f7a882b105478f41db857a076a1adc42d06b50f9621483e484930aec124424d85760932127c2bb049d0a3615c828c835b06040d641a9830206a20d7c181035d07e60c181f883fb060c0fe41a78302069a1ddc42b07750ee621583b8876f10ac1db42478576091a125c2bb049508060c1820083f7060c0fd41ff830607fa1d9c42b07650ed621583b4887b109c21e43ed88520fb21f4c42907d10f9e21483e687d710a41f54f6188563d823a6c1830e993db615d8f6c89d3060427446ad8ee61ab2363c7730d8d3d2e7a581f4860b1a3c3b440ad80ae124c18240ab815a02ac0144433883e190c2194fdd882e10f27edc16b022204c221bc41f086d3f6627f84fd08c53f5e39587718ee61dc27eacfd51132096c44a4fd584ba099446b4fd3809600e40364fd18c2a18742ff4fcf899a01ec22681c90e7e1ade36986b69f9b237c454825911f53f2e02581ac9f931244246862c9f8f11ec0218747895a01a43a386738e4a) (ReplayFast.packedGroup 6 0xb640158019002a11bc1e78d4f09d60b8c7bd44eb8d3e1a8c7a18f7919550b8e03e834708de033c1068d27040e345c10184cb16ae2d6c169913f1aae131c28884e70e961d447a186570e2a0cb41a584eb09860c042c78d3305c63efa275c489090e33c40238d32898f13042638459090607fc1438f98879f0d1c265846f00fa2d545ac82d30cee1a0433f8f430ea61a9c196832f09ce13ac89f83cd079e144431984f51f72355c260877b08f21ce42998698a2b707fc13c915aa2bb121c180515ba1de34127adcf5b1ef54566380868aa2af0c0c66a47098e121b0a8aad10f06fd44fe235818f0316081c10681b51a2e349c6788237227e11640d651538aa2454627084a6a29f41540c54cab89960d1c196914d1956139a8a6c07d068e0242196c07d09960cb28a5c21503fe09e48778ccea29311ec186804305dd451e1868ed6a28b08dc0d6514388fa42328a0c47b061a12b289fc203041a07f411b8d26a27744ec175513d8e4a44ee8878380865b0d1c1965139846e07f289bc70b0d2203ca7d9cfb31ef50eee2c683baa26b11442278353060244ce00e833c9e6f01f426583471e6e0cb2898c643086944be0668fb2a25b11c4298818d225707d435f869e8ccf199c36a512982d641d2893c0d70a720e123bac6df0ee944963aa874ea2471b7c16251218c7a0b1278ec4e11e39447e26683aea23b0f3419747078e0e139a884c30d2211446e2cf84aca23311ec255510b8d6a19fc8784f6f81463dba7dbc2bb056e09d27bac0cf01e5133e2678f751f6d02260448656a1b3159c2dd49c3a1b2270a884c04300d142fe01b81bb217d434622e856c9eb341542544c3389b61a72612c07b012130861a58724981b0c345fac04317d300c488441c580861a9c3398068830b06140e282bd0576113c0d44ba1a0aa12aa524c91111cf24641df8914860b115c19e41c5830a2fa40b082b90c360aec31482bd056e3d6416d830721a20c641dc81a703523da401f801f08b211e42e082010eda2fd46068c21185a2ccc6138305184a442c29c81c4860b0e5c1ca8ba1186603341058bef060a1dfa0e2c2cf05e21bac3738f3b038a2e841cb8a491849071615c82bd005e033400988e7038a22da88bc3a7019e14bc1c14bef88d2082c5f7511585e2111c1c1511385e244461c1910f9e761b9a82bc46b20ae1a32886c93507e224ea885cc21074e30927b4c61b057618a415b8f68a21301a4883c3b10d42062a7b4c27504de159c2dc4f5985760af400a81a699570d2c0598f6897df14c487d4beb8cc61a9a5f4c2bb057a124c02b81ae97c32f845f48c970b3232225f4c59f0b3632aa5f0cc27185a165c6194bcf85760af47e24b95806e08347ac4b2b897a16e20c2cb2b172a06145f48b6388ea0c643bc418588d62d8c352875516562e540c2820307422fbc5f08bcf21f52d8e5b1818504063dec5f551058a4a0daa87fc07d0d4e19fc0494bdb88f60baa5e9c07d01252cae5ed8b2b030a080c01b8fb2965700dc0c28203031e1c64232846b17de2fa487f8b2b006e061410182bb056e44142358be9219206ec5e985b504e944160c28203031d440e01d831b05b543ee2cb8554979f14c487d8bce97b7033c0668bdb179e440615c82bb01ce151c10050ff863243f601d82daa1f70ae415d85290a5e08040738bdaa1f343b4048473f857a0adc86d46bd8d7a1cfa87bc30501e543d607983050aa943ce2a081faa1e301ec04950ef899a072a876c67b0d45288e2988a22a1d7165c4694f5981e63d6434650e98b1e09ca873c30d08f6439602182f0a1ab00dc0798f590319434e30d86290b812f962438302979714e4524c0d70705291e46788cd07e62352511c1c70319061615c82bb030a2f3c0fd874d210215045ed8b951f6a2fba0c2d0d30c360aec31482b7030a2fbc1048a491386435c5e982650b7a234a0e3c5550eaa1a920c2c2bb056e435415d90d3057a288c15c8a47030a2d8c5f58bcb006a3dec0e381c50d4e1a8c33f8f7921ca0d241cd8be4a1cb0ae415b84eb0126178c09482aa830b434c15d8895030a2302871c03b1e5d434e15d82b704de434a870c4710a62437e2aa876b0d52063a86ec2bd056e030c86dc52503d1434e86982b717a6436644982591185435e15d82b704dd434e8698bcf05760adc86ac20504de2f4a869c2b9057607ec8408541172a084c5f750d185760af402581a6a19f13dc28c50cd8562173439c46c58d8a1b52865c641205705bc81550598a8a4162864c037030d431e30a83b8a18b15d41e085a0a187127c28b505b8146416a226cf3b0899430601881bb08e2083c85fc069217b170c0c650bb824a177c1f450b98c8a158c2de50b78c9a16f285ac419216719347f950b1a00a0b12857c111215b1734140457b8b16093a11ac171086d040e2bd810304691b3e36386cea1571aa434d50a987e62ba2853c4f50a3142968528ebf0b363c3a852c5970b3e3b0a84fc93b120e0f0449440e581ca427a851c3c31119288624f8a209fd712847f543bb821a0eea447c3f3111d42862e59020a13f240c84ec3bf121503961e183bd1259038607280e102cd426e1df8886a1330c6c01d8072a12f0e1c1d95095a12a0ff42008884a12b246c1ff888ea1270ae408e8166a123250c1f989348467040c11940d982720362847c6cd0dad400e0b99002a09b))) (q (q (ReplayFast.packedGroup 6 0x30645928c7906f60f34631909103fe116422e834100f200747cd8c07189643c41738b64a123327c0b1842708520a540cb50359fea2f0c64f84270852058c07e81969feb055464f84270852058c0cb815d1fe932362138429148d2c9621584291f29058e0b18b250c4218642ff829f1863158c13b439991160e644444b2582c6188430c82230bfd2336214893507ea0a9c446439987e222120b1c163073240d46574399993e109c30c862702c616ec6578c31119a23841cc893a91c30fcc1f8891a919b10a430c862702c616ec6578c31126a0e662cd8c8c82c7327c2138429073223340b1856b032f065c46dc8db1262100449b48db87ea0fec49e4163873223346188c9f02c6189c21482a7043a0a6c12588e111b623d412d856712692386213842911c223dc46e825b0ace24ea470c3f311fa238412d85672121233664f82a1084e10a446788cd07e623542b188d3077e32321ccc2a11862058c2158627085a08341028bc318323c5c6468399049a02b463c83a718950a86213842b08522c9461889271252447464f83f507e6221c497913f0ac615ac150892ca27f186421586270b7624b415382a18542232c13088f2a23b2c9461886190856189c1cd8caf0b7632342cd892c83a7028c0e95075885610a456e83f315c940fe1a2812d132540d631086190a9217fa80ac16d1fff33dc21a4fb9819e14bc7b14f8f8cf619ba7b3c64109ea05bc7afcb230589340e31f8fdf19ef3f9c28d4b658cf619725aac64105852c962158427125210a44938251164a24ac0f288f30c861ddc1f88910964b10ac21389290c7e10b448e84f504a2146c3b186df1e220b244794b239ffe1b6a447c1730c86172c1f9875f0e6f40ec2f7406ba20e01aa366c3c10786283a358c30d18860bfc17e8579802a113c16d4573809600e42a1c0c300d9148e11b826e89f3078c13b44cf84260632263cb6d015a2d9220dc64908363fca1bbc403011a05a4319903520e90b8e31b85cb207d0b861058f5e833f015c80a41979112223c44541018c961702024c2e31f6a012206ac047033d012606a82e308e214bc16b803b007a00ac00a80490a66063c34f86a50e021d541c18555074a33641d3859719aa2f9466e404985c611c4297803b007a00ac0248cd3041e063c3528755032e1552024c017007a00ec02480d505c611c429782d705b200ac00d8019002a04040c5869f1e7e1c041c183a519b20e9c66a830308b2148a080cb29164a0b842318545228a040466642e188e214bc169845905c20cfc66b821508f211640ff8279099e333a170c52f07960e1438586b70a4503561718471009214bc16b82d9007600f40158019002e0054169800f01ae033c06a8cd105c219dc34f874b031e062c101820f19a60ddc19e833f1ece337c263845908f2452c3588737099a333a263cb29164a131c66e81b5228a3332263c4c1098614047cc437788e2063c1078cd30406062c66b8cdf16522c942658347229a0ebc273809302d2144409884c71f1e337416486d70946402454142e1802e00f401d8049019e035c668800f05c611c429782d70032005416983771e7e3d0c38084f9041e334c66f914b08b2150c2b9833f19ae132c1a3832d065e1a741a5837b060233541d982e1155915ce29782d7007600f400a83cb06fe0e941818cd5074e336227cc52f08e200ac01e803b019e063c35287550aaa13e40cb8cd289f3006401e803b019e035c6688f3f09f2148e8a58cde89f300ec01e852f08e200ac0c786a50eaa155416b82d908b2163c2918cd8832f166c66c404985c614bc16b82d9007600f401580190992115c22e804901ae033c6688471032e1a7c3528f3f0eaa336427c85550b1e148e2cb84c319b913e610181ff04f2072c667419788e22ca4592845d08ae063c101820f03fe07f46698287046e33340c58101836a337426184c10a3e3e62024c2e300921174264852f05ae00ec01e802b00320054169810119ae11c403e84f90d3e063c1018533041e07fc0fe8cd304f208dc6678ccd0396062c26786b5032e198a27cc45709920b4c380869d0cae0e0c1d282e922ad04067da82e2814301f41a2911c809302840f58019005600f401d82d905ae148c264852f05a611c4024818f019e035434f86a5164e2c8c66f8ccf1e7e1a743aa8fa10396155c2aa84f90b9a18c42b9873d0d9a0a02050c03b007a012406b80cf19a101262388015003200ac01e803b05b20b5c291852f031e1a943aa85550aae18c426482d30d3e1a743808457070a0e0c21083a50b960c0c5aa804919ee0e9c67e40498af201ec7d08657056a13e408080a1033a0ba4024861096ab340c698807b05d2195a291c5230a6708241098cd08a47080c22e852f05a607fc0fe82790572134c26884570992084c238820f1652337c6678cd321de08dc3588ccd0e6e11f42758cdc85c70b5c16c803b007a00ac00c8017002a33845ad8b5705c634fc6ac85330d3e3dec89f8203040e08346ab8d171a4e131c291845709a2134c275452396ae2d6c19e833f0a023d9c7cc84c308b212140ff85231cb914ce01d803d19c2033c6ac82e31a7e006400b8f3f0e0214cc10182071a2e2d5419f83cb070a14a48ad4b5588ba456a299c03b005600f467080cf1f663562171c03b05c63562275cf9909850f3e225838485c700ec01e8ce105ae) (ReplayFast.packedGroup 6 0x1abc59681bf092e09441648619084e10ac3138429114a228c4508899077e22a42dc85490ac6223c45546af863615560618427085a0db2263c68f1ee9072e24b847908fa11ec0e58b2d18962ebc23e847b03962cb42aa847917ae081c10688cd11ce2cf20e5c1bf08fa11ec0e588cd0aaa125c103820911c22b8a0e5c6af08f611f430c84270c4e10a424b81cb167a17043b4859f17e624641cd910d1f01072e357847b08fa1864313849703962fcc2dc85971151072e2a0847d08f62c945cd81cb019e00bc2aa8203089211e4215842d125a02b47cd8b61007e19ac263865700f62f32496cbd7046e07f400f9144839711ec23e849715c6072c470c3a117e5072e24b803103962b8c357843f088e165c0c586a50eaa15cc5d048cd885610b44964769841e155623d847d0aaa2f8a361c1bf0319155623d847d0d862fcc2cb8b530c4e125c30c85b90aaa2b8c1ce87688aab11ec23e86c317e6165c5a98627092e18642dc855507221da62148935084e24ec7c088cd11c1155623d847d0d862fcc2cb843f088e15543b4868f1736033c5e848e780964512361c47b08fa1b0c1ca8b9a8d871b0c23e847b165a0c3c21f8497006206fc0c686a70d1e19cc034800b15f91b0e473847b08fa111c23c8497180e2f5c7e5804b228a08ac60780d703ea1b0c3478afd95fa2f4601b80f291cf11f423d849711ce2ebe01c84c697430e747c048e788fa11ec2158429085a239c06780cd17363e54496cc0f015a2f42473c47b08fa2f8c59e8627092e18642e0859f084e24ec215892d085224d421f844711ce0fc47c0839b098e2fcc01990f721f52e6e215842d17be02b461e4b61885610b417e8f9b060e00fc0344b2d885610b459c80ad16592d4e2a4847b08fa186431384970b7243ac5f14b3d885610b461180ad17a9131e215842d098d2cbe0da81bf16592c1e33a86ea9197233c1df88ca95fb0e84571c03916c12b160b88f288ea3135c25346af88fa11ec5f145738bd215421bec52f0aa900e61be81630ae61abc5e381cb00722f0c63e41cb885610b423e847b212100e601c846b085210b40e584c9067100e603d803508d610a421686770d3e062c78b86ab036a080c5a98bed00723f4c059808f02520cec10fc02301fd072e1698f3f0d3a072c29c852f04f2306c10f8cb28d5f0df40b186af15c600d42358427085210b419d8339003a115c3a8851103ce07841b681ab060e2e5c0da8ac48ea3109c216837106d602cc06181df060e06ac5948b970cc3010433046af8ae60df401a816308d610a42168bc306760ce400b802308a21d4457e8f7b0d56080c35783a1073a440c5a6911f16b52bf62668427085a1a9c351867f1ef2309481a84e68ea3133401a846b06920e841ce9103194a3e0463a8b4d0a5e0b4c85586aa8d5f1d4433f86af21e115ce1be8b9b02c611ac214842d17860cec19c8bff003a132422b82d31f362fdc23d85730d3e1a7429783a1181515ce01a846b03161aac0da8b2f0ae62f32562cba103151ade06e80fe86fb1adc1ce837c8d5711ac355443382e6190c1628f7308650df635b8baf06fa058c30c862707362f245dd85b90b2e0e4457e83a717691d1e2cb891886fb2ebc35b816317561d1c5e3842d085602b45cb8c07165201040dc802d07222ed403e82d115c6119c265837d0d3e062a1bec65706fa1a723a3c1630c32189c2148bbb07362f242dc859712691ade0aa815d0d6e1d1c5df8baf027e2b12571c42b085a11f423d8b97015a2eaa562c3451792058c30c84270c4e2eec2dc8597160e266e4cd83f515dd1d1e35b8747158a2b8c1a28c62960f10a45744ae38e8e1adc5628345072e058c571859718e20f34214891295c7109c2148c9b19020f34573842b08520efc56e4ac582c631ac5718ac50b2e316a571c6190c4e16e2562c16318b60e5c62b8ae3158a0c3c1848b3d180e30da562c42708562b4484e8ac495c7109c2158429062230dc1d38b07161a0fc457146698cd20d3a8a5c6fd069d44fe1bd82e70cad44760da84ac97c710ac2168be3015a310a889c04b00e542465f680ad189d2fce215842d17e602b46294ff581ba07fa3a3c6b702c6317c6528ff50e8d40d6059851106e11d1e0b18ca508d21864313839718ea16e464385970e8e0c3c1848b4d180e311a3a3cf81085610b457e83a7188e02b46038be7169a01040dc874695fb10ac214842d160e2bf41918ae29feb3e040008005005a2d341cb8c0718ea321c623852f074e0c248894f81885610b423e847b1e9f2f9c0568c468d6f05540ae83a1177e2ebc09f86b7178d3c5e2358f80995f0f3489346b78d6e0e545da46b789960f3405086f50de23d0c35b8f3b0e96449c5cf8477173615040b184670c32189c8778f4f04f2178c10e81fb0ada0aac13585c0843f150406e821f03fd32a611b8f16993f011c24082ee98f33f5c2d34c638c32189c2dc8918989701347cd4c1989960d0c1e68328980f10ac2168c0694cf29a44b283f514cd301e026831505fd2f0e2158429085a0cec19c8023171311741c747cf8cfa3d5c07742a18a8207fa0b1c163073a0e6c1c88bc3195e3ed463c4163993e109c2148163032e05540ae813f0742327c65782a10bd232a2150cff51786327c213842902c6065c5c49035191a32bc09482a1085a24dc3e78925127a0fc407c8209006a)) (q (ReplayFast.packedGroup 6 0x35528ecc1bf036a33ba8ebd1cf200d47560b9816d1295474e25284a3127d47463bb8898a39f3fec8d84ceb99d606d46a851cd836635b28e5c1bb036638828e4c0471ec532de65b81b5198d35167da8d44a38f00c403285c3031d33b62358f0e99cb387467281bd036233b2672cce51a4538760dd81bf036638728e2c48d035533960da8ce49c1f40cc7074ce39a0206d467151c38a5e155a8dec1b32379169625085a49fff128c5914bf780822fda70ccd1f03663862508c63f1ffd1b363668a10a38322941e188a8a37f12942518af29c1b06fc0d98e0ca37b01048ddc46f0cb300c432c818c9ad3010c0208d68a35b11bc0c65067899a01ec8338090a30b46b48c251b98c7e33da591c641164640228dbc111225121fe43f888ca30b461447b45a58c7a169416251b5a2c6127c67b51b3893e146a571c1730f8d237657188dc96a7044c1fa8b52a363190428c4fe79fce145a7b9c1730c8610dc7b990028a2b190428a91af9ff6401a8d6d18502d6222a8d5d087083946a626883550671469e20885fe9f2305c47c84eeb9b460d1c7754117a21a045a8a5d14b0db93e4604683ff1f2116963ba85a487771e341dd51a5808e06828d1c40b179546860a7843ca33f027c04e8a3a9f2f190c7cb4c798c7615d41df8c78a33b10342ff519b906220d41308844a2af011c8ab51998f1a3d8286bc16b21ad465e6c7830d1b3d21fe440825b10fd16a601a85a89bfb37f41038e88a32b19041625193882223d28c8c3f5151d24ae49f8939077e24aa80ec4e1203940862709020a31f15040fe4aa58c7618f45524dd18412374286bc63d21ad46360189028a31700b40178d5e8cbf00c432f5189806219640c3518789c22a528c2c17302da22028c1cc6b01c9427e24582fc8a1f113c28740e581ca427a8c0ced31dfe0c346a4450f88a2143a8bfc16b20e645da8bec4d10679458600a801701610eb62ba82df22c20eb28bdc1ed0465284650d83bd14213c0e2cc8f02a2f3081c747438b88260e2a595c6170c4a2caa8bbc16b058945d622c845d0a1d1c5e21281170b9e1c5a8b9d0cd0da904261258249021206aa3bdc77b049d45c60ab80768ef7055c146473da19a17343bd85ee8e2f1c5c39e4bd18a122f421c5c38b18ad180e1db83b302160c022d4c46f031516962d486030b490e261c483b29eff05cc32183fd1efe097c3af4f9782e63e5a8b7c1171f0f1be47c3427f8b9a09fa5b2cb65012545b6086824ea2d7185c31285b8a2d308246895167829a0fa28b2c17517d910ce20084329f2f0ffc7cb476f8ece1dba8b1c63f086d45860a38350a17b42f4031515f94b2403c52e406b806201aa8adc0e302cd34ee6aa8d3b068e331a8abc48105e5451601886ab061a010c32c5143821a0932037c01f00dd035624080d4a27f36b41048db8a17f038c85f512d82d61d7a886c7170dad1bb601a8c2521da062a299c53319c2081c68b432f8dda0cba34ac6350d29441e02981aca1f71e34127504b8c76412a87bc125051943ae02b81aaa1af0b143ba85a6a0d7187c30b906aa17f0a140ff50ab802e007403950a1868e0d3a848c1732121427606e81fca123190c83fd0531e2141ae20b85fea0bb1664784504b878631e663c8436a06b1dc43ad5033819a2642816c01f04011e260ac878897ef00c45fb4f5b806a3d6a7d9c0351f6515ce2368572a0530824896501d87e642827e9c64120513e7e1058f9e82670fd409946c388d61b0a7e5c0350315238601b88e0919b082c4664225844a435a7c3c0a320b9045e08b90329f0705bc8254f8182e23e1a7a5c2b51f053ca60dc91429a0705ac80e441588521052659c07b18e313340e443d587aa0cfa635c58d20fd318e24184850c59316e209838718af047c1f44c4b894a127c3f74c3d80aa0bfa61bc157029e04fa611c48b060101460288166983709a40d44c0f981e08241038de6981f37141098e6c9817302c74882131b9d302e10482071c092ffe0c281b5036230b25fbc1b3220e018a5f9d05903fd2fb621680a902cd1f163e2846297c705ac0b7882a97bf163c5244bd782e624ea5eac4f5013e1b7436d86870dfa1d7481680ba97a3141423147778c861dda5e6c09f09ea0d425e5c17d20d52ebe28883729743185c30f85fe973719142dc4b958ace16fa5b0c4f51a0504ce089813296a705b4098413382da04ca571c25b1275264629881f487331da4167815502ba10a42168497072a0e645be8c71007200cc075839b027e321c096899315c6316c19d8079192a0d240498995132244fc33b4ae3879a0d144ca4399872a0e64571839b18e92b8e3b483a7092e072c3b48309073211dc215815502ba0e6c1d08ae3027e2d845a9888696c310ac4884b53970200cc0468b5322062d325a9c04305e22c1c03243998ed2109c215815502ba10a41f78399074e0e8409f8993125a2b7c1fc8b02925b10ac214892c9327109c2158429132626841f889a287330fbc1ca815502ba125c5bb803901d604fc096842708520e6259ec3f312352bf63808382926b0e9c5e5492d87fe0fd456e48e78a8215b2470c20d03190f3e1118f3c81430f341e780a0889b11341c148cd819a14c47a58bee8dd31ba4353488f8592148a3b4c497175e1da45f146ab80621aaa3b4c6af165a0c3c44787691679223e0df846b041a2e5400590be8ed3) (ReplayFast.packedGroup 6 0x1cea022c09106921cf431b87e6801b25244ed800d069227540b5875f0c6e1cda006c035030e1a7c79f8cb3039e133423786a31ef21afc79586a90dda3ddc0b4863301a2068400680450a6a1a6a068c44708fe07d439d80d1029504ae01a81870d3e3cfc65984cd08de1a8c7bc86a7223e14c4095869d033a066c23e847f0cc603344a48035030e1a8c7bc865d0bce43343498fdb13a919762378a7d16461392095c035030e1a8c7bc911f0d3e1a9c33f86bf00222644118812b0cba1fcc2f390cd0d263f6c3f3465d8fc6023c3eb85e7219a05bc36a875e82571f443f387f302560b042f391728a6b14d4790455582de21021b9c07b0cad0c7e215842d0626499218ecb81006a0dcc5a6831d24e20c7c1b9855516990c761b98b4d085210b418e8c5f06721144881431d86e62d3418e846b21c6058a18ecb8100fa0dcc5a6803503162c9418e865d19492c9687180388cbb2c9410990d4863b1a9c6038c47059e49cc5928663008e0e6418e8be686e72e0432e8ca508e249bc1b98c5f182e00d40c5869f085210b419c8bc3067613242288c75002e0b4c16d869d0632072c0b14c17806a49c423a8429085a0cec00b8f2c86e719746528471170200d41b9927103662f9c5dfc48908ea0c64379437380fa0b4460b8035084e10b40c5869f0d4e195c3398b25177e00e423a8c2b01660dca615c067060e1de232ec65d182f10ac216804100863d3a32ecb810cba305c62f83471945305e01a8429085a0ce45e1833b1946115c2288c75002e01e400e846f1f360b4c60b8c470dd60b6c18c8c8702c630161d390e68cbb2e04602807b072a31d4169865d164a49ca32ec035084e10b4331865d0d4e19ec35580910166058c1b9c52506320dca60bc6a90026062c59280d7036606ec5df8c1717ce32a4615527387422efa592c0cf019a2c92938c163036a0e64652926f24e2084c86f8597190d49c601c8b80a4df14c42978b25982e2c9463a526d8a5e0e12090c12101d1415623581bf0d5641548a0526b8b020eca934c5250b81499e2b2855d08c5499624382fc9477103403b4123824628ea897c49f191543262eb846306660faa493d0c9006e44ba3c2c4210846249a29fc53d0a7e315a163c7850dbe0b1a931c7750b4528ee090802887db077c51d4337870e0e2484b83b50c3a16240ab8f2508c60cdc1f6503da07a0b12838d071058949860ac83ec8baf175c2ed8462a4bf2c2c0f38870a4bb443c176525b8d5216a2928c1df21d5101e924812d0de21c7c203471ba4a20dfa007c00f011d0ca6194871b08090c56325922880e71934914404d809a0c5403947218d4e1c84203505180760c548285257a4ae1a7a924c425084249227b8c4cb1ee10dfe297842108460dfa202c421083e101292cd2450e161aa438c52578a5e1084211870106fd10162f48404a4ab3cec92252538846107c1e3924524a31c04387524fa21e4912926c7130dcd0ca6212842109960ca25edc42508462f6a925c713078d23860de88e0a49301f41955247825a101a922c4210846033c1c0524386561c6e7a1871aa483010c176523f8a7207d291ec02d00cd48ee37586a90d55444e0519112a4730aec2c1862ca46f190490c405780ae48da25cc4b90966118a91bc493060148d60308830a46716241dc52318a660c2c60750df88e2437a917c16910711dbe3b78fc08a7714f429d862ca02f05bc80b4fdd81f203ec0554c2981463f72613cc29184e059a916c4fb03261dca83fc64102e641fa915c57f0afa118a858c16f216148a62c085b8a44f12f40805225a29a3d4c19650b1a16202ea911c4b7244508d631f8234a44712ec7c652218c8a17fa2d0c639046a1cac39687710eba168490fc60d0a35156e2ad8b9aa43b06140da8c88a43716041dc521989ee0274834521785fa427c90ac48f0c590eb61e083aca427193421e5211893e2742907c18103b548360b791d6a40b05bc16350c5893e13dc90290c4a36718e48d9511389f6416c88981d48d7b109415a84fb0d7a07521d6c4f50c72127c28d875b0ec21c341d6520ba16202e21d6c6fd0759482627a91d6a40f12847b35205a06a146a2d2c2650b49480e2698338a403184c30e85bca33346647b651b58c7246d287dc10d18d63d8487590faa3ff158c5cd50538c7a05cc78883c320a547f625c84b31f19074e0e9905b22271bf435d43998732058a812c641204a0b0a18ec31d01ef00ec88940f181ee001407851fb836601045f5cbeb030d405631f90148a270c8c27a863309c20fdc2e585130ec21b4c37e83d323f305141a751f79e0e0c3476c51b98946145a552c63915490e262c28388a06313ec81846c380621b0a1c5c5d70715450e2c69142a1d7124c8754669884a19a2121c2bd0485308e8dc916286b30d6461151f5837a06c471651f3913a246413288ee95d306d4710499b93362ba28f8c7cb0f8e0efc3e24483890611d426051ef838647b635686d8a3d70bd463551e982ae0fa28e0d1c11135479e132893a9c5f05ac8e74ceb99d606fc0d98e2e891b12340d44fe98c7e3fa428c51e591520efc45051cfa39e46528f1c9e30eee27da8f0c46b061a010c32c4e1f8432093a677ce1f037606c46774e1f9a4a06cc70f51df9a9606d467451dd819a3eca67ecfa119f9476e4f28777140947666808fa1198d38ce8ec8e330366)))) (q (q (q (ReplayFast.packedGroup 6 0x8b61168391055908b61888e64844f14bc23d846d074e165c1c187030e02196c3b2915281130f5411683910242005c109871901121a7c3528755044e3ed42264227859e11ec18484491cf102261ea822d07220b3c090801704261c6434f86a50d421c043aa865b044e1134067852f011211241748382889b3cbc73e422788da0b3c23d8449044e39e2224c46d0a5e30cc8e143d5845a0e441cd81211d0e39fc1dd8d17063642aa116c121002e0d241ea8e8d08ee0e5416d822d1d021cec73d43d5869211b41ea822d08ea3a24109871908f61a9435087550cb63a0418482278b2e089a1eac349008613ac7404121868e0d24090845707aa11241c883951ce63a34740844d1cd2010c275c30b08da1c92224c12108ae0d1c2248e6f09d63994226c311089a3d22275c3d508920d2473d8e79073639fc09083471cde134c2688c111826114422b804306161cf403590c11cfa13ac72d473d889239e41ea830b063201ac73e444987aa112439e804306923a041cd80891d0d1cf60908349068e11247da845108ae132418882db002a0c041a98e7088930f54090845108ae0d1c1a484490e760b6c00a83bb09920c041a98e73073639da1ddc0cf05a600cc021830b07751cee06782d300660c1c18884c900860eee1d383bb088e0bc437586910cea004c077808700c91326734839b1cd9112606784488777033c0198043074e0e0c1dd870a889b00547aa43d586920484228822d07220e6c2648347220634346858d171a1e0b4c067804908da14bc16d8f490632342468983a708f61132116d1031a2104861a48121045a440c1ea8d11072234321eac22d07aa0e4473c83471cde0cf41a98e650616010c19f840b073639fc236806b1cfa084c18c91c7016614941ba43d586920d1c1168e731cf60cf41ca83d506a611b47408e690616010c392c2130e32471c353808d0d1e03c2116c121068e0d24067822d1ce60cfc19e910307960d2c1a98d111cd23a04254c04306160e9c254422d819e04841a3839b0e4a0c1c39d910306320c4468b8d0f1a16344c684852f067a11ec1d3834b045a0e0a39dc725060e0e6c0358fb506323a42392c39b02420b6c0248725068e3ed473b8e411cd91c960678347008602240218e771d0e0cfc19e83a706160f2c1a584a9a4ba0e02090c3470692115423b847505b20b540908029007e12a473b8e9107aa0cfc19e91351cfe0f2c1a58e6d1d0e033c18483a7227912a616c8455024200a401f82d508ea0d1c1a484a90e321a7c7a08725072239cc7448e810e520cf41848c208e4b0b5423a8e6f1cfa0cf489a834b1cca39e418487248e5339cc89a8e6889530b6422a8121005200fc044c0cf05a600cc10987191eb6022434f412185aa11d423b8465089e00cc1a38349095204847388e6f1cea17ce73b852f0b2e084c86f4121803e031c075833f067a0f2c090834b020e0c0c2f98e7f1d0e3a44736830908f60e9c89d422d845a1c0a2f9c2130e321a7c35286a10e021d5432d926d1cfa39e47328597061211ec11344a987220e3419f8e728893084c7d943d59cee0f5474643bb8d2219d4077808d00c90ab61888e6880d7119c01986ab037e1a9c035868f0ce60234034800b01dd08b637282ea844f45442ac4225a00a02da0c4c54f0be5061e1dd8f6c82cb06fc8a2400d96f208946488c0100f6062401a81870d4e19fc04780b30d42196c237800d030a05840b2815302b60aec15e82b703d214442928c8908fa12a42c782711e32309a112cc0100f6062401a81870d4e19fc04780b3057a0adc86d921c830f3244006818502c205940a9815b05760adc0c385a9192e06c490e8c270b6a09c20c4cc9116f211bc3118189001a0adc15c81290556186c2ff82271906178c0b0816502a6056c15d8349025a40345db9081044a30520c3c1871ef5089e2668c00831304a45bc800d056e0ae415585fd192e324423685e3006a061c0c786a50eaa0e448e18c6c830f003415c82bb0e5100360068c152202061c10e821b0745061e0068c1502c2059430d815302b60aec31482b70736085439d400d830a054c0ad816102ca00341108c27036208b41138c9708e2080c0c4869f0d7e264406b839718d900365bc8bb7019a00dc1018b1d030a0ab415d82b7054a0a8c39e803b168a06cc0c3869f1e7e3cac6488c0100f63e8487791fb03a21124006822d21191cf66488c0104062de47bd869f1e563cfc15182a503d62c740c282ad05760adc03d8fa121de07447978c89243a11f40068251045a08a48d28c3f08ee3cca39dcc270b7a1db2112c205044a309a394c21304122edc8408c148d3710ac82f4693a0b208020a0c6331e3902f629780cf21e902de05b81410179198e31c86d90db61dc43ae921f0b4d15362a684dd0bd5197631b811307f644a22f3c09f21950f4e21a872907a514d67f38fde88ff09ac13ec5830b8109ee31f8cf70469092e22b845d03fe0422118c7bf005108be25081c283eb035c91f41f188d606220d0c035031e43b4047419d84ca23e20cdc45708a212fa0ccc45b08aa12fa0a5cf611e3504ae63590eb2285041615d810522b603462c1824a808b11d424383130985003601a81870d4e1a7c79f8cb304f609f40e7812b001a07c4118822f0332198c3e8846f006a061c3518f790d4e19fc3f98045011a05a47bb814b0c66) (ReplayFast.packedGroup 6 0x1f2440347a18f4a1ea43d083bf1ee5201e1288117100e0b0436e86870f2606cc370481b852a03fa3e4c1e70f9201b412882c9100e0b0436d875d022e305424b84a30f7a01b412882c9100e0b0436e86fd0186206a411c0770555206e0138021004a060400d87971c660d84118811706920d1c3bb905b10351fae7b98823104a2d5425086628fbf045c0468f8280db045c0c9806d0fea1f7c3cc8cd104be1fec14e81e5053e1f4c3f5880299a301b408b81930fbe1e640c08cd11c3a338c3e9811703260604623808d0ffd33de0da8dde99c7045c3cc809d053a0aa43fd8c171009334608b81930a4a1e6408b81cd03d2200c14e829f0fa61fae402904d0ffd1f7e03681170326078c3fd87f504be06043f581e30ff6079c401864105861b6c3ae811709ee1f7a0ccc1810fd501b60c18181170201b40f381990fd7030c672406d8306060400d802100da339422a8b810fd532de0c08ca99c1a338a648c2c904dd312e2c08100988f359c0da8d88976f056c5db45f3830606042f94c3184ca32423c8c3f70f21305627b8c1495c717548d34a7d82de48da470c09f202d20a623588e08aab05cc2aa455b8afa156a044c311011102ae0e681170155209e13090d6904306fc8f0481f82de1a0c34286b90db61dcc30282c4903b160c8ff48198ad630c2408c4f723ad1cc61fa8730901f0824870480d8dba0b023cac637240a340c3ca480b83a21ce2403cae30f711ec60f3845508b60da426041178f62077c08b47eb88b6149425f47e98942146a3f2c181059233923f0c4610306115422f818108b608cc3f0826923e11f860c181810466118422a845f08b62e048f847dd8ac616fa08bc1170f6232a43ee83708fbf125c28d47dd83c21ec23edc09f21611f560b98fe88e6b05bc32087348f5705bc8ca47a79896128c413479f8ace09ba3cdc26509422f5208bc7b10f7e078408b479783020d3e53e8cb6822f07740ef8ca908aa060400d811705520a8c3e490b503320d3c16d831b04ee33921a7c7eb0f2e1f943f487a2822f117c012833d022e1e9c40e880f0fbe027c0b7808d017240ac34186050c6e1bdc414834f19a20c8c410411788be009419e811719a21e6c3cf87ab0f2a1e7427a84e1204d1e6e3cd87db0fc21f5427087a382de48223cdc08d02d21e6c27a809f0bce0504408479b903e0ddc4054117822e0a5c3cd87dd011a05a4406881f10321974405479b8f3e1eac3d1900f0f29045e403879f0f461e543ce879b07f2311c08b9006900f1f740468169101a2064405880707f219048db480d89ea027c2f380b9101a418c34147dd8fb61f743ea84f5013e0c8c0b7914b200d3346324840d0baa0f941ca85fe995302bc286920e994b13d48d849d587de2752651c3ff206d317e3298ea6824b049462f4c978c7a42c2648c4a1190532260bc8fee990f158c30e92231735320e0b987f189ea2f523f7c47d08d644723f4c7e90fde13843f84c75807601c239bc6370e6e0b0a636c4010eed317e0c185df0519311e0b581690f3930fe5f182c097ab19047af473597aa465238bc6451fed17262c1824c8b8f17242e38734886318ec218437b856218e427a871685cb0b941bd8f62986718e486246c19b7608246e041f78d8207da615c6fd0da60c8c8fc9010984f0dac1ba8c2181520d6a60bc63721613056320851a98270fbc81b479186461e42608c5830b7904c60b581130261301e2e586370bdd30062c190b697cf423c8574bb782ba18b25c0c58304912de6018846f0e0e062a5a6c1b31c592d1624091a4964b0fc48b74b1d82e23c9c21a4ac58c72027c27a84a11f9929f60df91cc93b7081c74646f9a0321be439849d58ca23fca4a4c3c323691fce0468ac48fcf02bc7a344bd897a0c523f1c4e11fd11d463a88a048faf099447e47d184c242423a8c94f0866282a39ecdfb0412372a39dc58321711ca622890d08e4b041c26446178c4a185c2e04703a0ba3c1223fc64f08fd1b9630a83b68d9f479445245f38b06093a275c22101fd024603e809084b727a412d89d8899316041db444d82da0fd421a4449a4ce48a2119c58d22d907b688590ee829707b484186cf046502b60a580ac86db4554873430583b607a2174c36d03ce0daa156d24b0dcd08b60408357067507161ec920282431494262406b869208b415682e9069201ac11682ad060a04846e784751b960c2c0e281b31b5a0f5624486f2860b0ba46e790e319a10ba63bc839d08ea3a22156c12100d60d2417482ad073a0c2474042e988ce37341cd83911ba6372c6e48309044d0ab623383a1073a0e5c7468e81044e39ea116c319060e04840358349045a373c6e68dcb08ce0ab46e482270736374a156c06b06920e446e6422d86320c1c090834907420e747468e891d0211b411383971cf5071601a81c50b51089e1d3847b059e165c297822700160bc43738f410dca1d543a087350ea21542090c06b068e0d240908311045904860908089045b37141ce8e68824339cc1ce8dc6811344d41a982db002a005c182830080d70d1c0908017011201ac11682db08ea39ac89a8e74845b0c641888e6a80d70224116830706360c440358d08845b0d241a38121002e0224116803301d60b6c23b82e9226a13247338c0f05590ba601985f31ce10ab62cb852f21bd08b611682db0e520e4473291351cdd)) (q (ReplayFast.packedGroup 6 0x1e74379467d8f4200e421384290f2a1bcc14f879713361e843cc86b30f4a19f23cac7a10f3200e4214829d05521e4c83a8c8d0f2a1e961df87d08f4300e421389148f3b158c2ff4799854a0a8c3794797a32225da3cad0a915ed1e4e54783f3152d1da659e89128de700e421384290de62bc457383fb132d1bce379899d07e62652379c3f508022baa359c039084e10a4533468384263202315c62b179208245cf462b8426081c60f41558082010c3b44039885a10a401c833902a905761888c42820f010c08340398c56188401c84d482ab05545c6834518cd05561a4834316e100e62288457085210b45e1833b002e007416d8f9b060e055401c834916da2e4c5bb846d0632058c1138b7c80730fbc5c68319007203ac1d1415587de05540ae83a1027e1a0c64a8bc718fa2e3462783a7025a264a341c3ef02ba055409f842708560d245b68b7d16ee0e9c494867d925a264a302c1bd037634ea2f9c2131ba117c61fe87768bd743ac6354107874e033c1e3870f1e821c0488a40f381e6041c1da41d58db61d7431984f72046433c0ea851a8b270ff481b45858426370a2b9c5810b79150e355869f0d423cac32d8f290456150a2abc5cb07f61cda230c3fb08c10ad61c383b483ab137427b817103ee027431f841f056a1b7436a872f0d0e1ae411a8435017602e47d481d50bca00b418781b900f611f439c85932071024e80080931799150e87484ac8a7300843d740559f0e1e42028c05500a113ae25d84b708c512fe0468f88896318cc2a782610bda40ec5aa44af81721814830868289170e1c843841122e111860898fc7221a44b222fc11302da0f4a22dc1711f4903ce1d98c6b0b0a07f2000c001001603ca220c289055510fe1fb84f5185509c631984e10be108c6205843d029e421a049c0bb0172010c016807d00d23e3c04941f787fa1f8a0f6c4b1087e12ba0cac02f00d104962459214812b097c7cb407187ee13d427086330b9630ac3c185ea80db232c46940278bd21102012c0950bd219f434087550ea6155c22583ae804301c4010822b004a088c6484025804208ac03882c904ea00841158071004a0a8c648402580e201b40c180270302006c0128125032a13ac6d641958b1e06520ccd11f224a15ca0cac0270302006c407803509d6356a092c07100da009c0c0801b09d636e2012c02100e201b40ca82a5052600942c7807105921ee43db87cd0f5a340c36a86cb024a42ba0cac22b1921049601b880e804b117c0c181811c2a35c48ee8e3680430664012806d030235bc01a81831c2601c42c780210036203c71b85b50a8638ca012c181030601c40368199032a009c00d80251aca04946ad80ff055204f46b581ed1ae217a410487f683db01c4010801b0b6a150c3cb412580da06040c18d65033201c40ca82070f6500960cc807100da065464885f3059209c40128231024a0e6c61b41258302060c1198461004e158c1558279024a0e3c0f68dad1b5636cc87780d70a7207dc35941ed806a060c0c0820700d638240f6812d07363842118c3a1004b01b40c180270302006c22f845b01fe0aa409e87cd004a17a41048e10804b009c01080250302006c71883490461117e0c181810426081c70a445b8306060489f4271833201c403687b3032b080c3d2819483331f2c03882c900da06641388203032b08841118795032a1bca0ccc071059201b408b81cd03060604119819903d2144422f82030546088411187950de612fc22d8793011a1eb2379c183030235946ad86f31ae11e560c181811c2636dc71b86f3819a1bcc38c4793830606042378f7b0d3e1a8c35f8f791eee38247078daa8de714c489544bf80e20b243e4445f9e7a01c222dc7a10f3906660f3807105920944036811704ee1ee425f863d05861b5435c8c2906ca1f0a0cac46f006a1fd47bd82a505460a6414986a70d4620143e987fb0ff219fc7bc8d030daa1b2c82181950166079c61284e11005065608b81cd0f3207a404685111eed01c622a818100360b6c18d831919c901b6036829300da01c415287cc80e301c40f2807103ce01b408b8193054606543d287fb0fa61e643ca86dd0d0e1f7c3ff41958f721f2c036807103ce0a8c3ca86d5030606040ca82330f5a18dc3658117056a118422a845f08b61f143db84230aea17344059042832b045c0c987b480e301c40368117039a0a640f48195022e064c0cc825104ea0da425fc7e10fd61ee20ccc7a50f69065608b81cd00da0a640f482a3054a064c22a845b032a12fc3d887a510021fec40290230fa5065608b81cd00da0a640cc81e880e301c4379806d022e064c0e681830042060422d82a3053207a40618ce51c6632dc3cb8221044601ec78987930ff620241198269060606523c9c117196e07440c08ce5044608840c9879304d2008422d81810306045c0c98cb703a21e4c1198303032a205440b87d909422c8a0caccb7099a045c0ca87a703661ea23c9c7fd0fa63ffc40140718de601b40c0807119ca1f9415181e704a21ee45f182c10dba1a1c08b87930f7a018437046f388aa116c37947a98306344c6ab8cdd1a5e11bc29880cd059e47223d2c183030209a45c040718042006c0f3807080db1e9403682c90f521f2608b81cd03d20d9c22a801b05b51ea63d2845500360da416d47a580da0b243dc806d0592) (ReplayFast.packedGroup 6 0x2eee47f83bd12211a6e34d8398976b47f42554baf850e07ea5d5c08306752e9602981aa973f0a1c10a862c972f097c13288d2969b477c0df8b4c97271ae46144b8d8c7a0b0a5c4c185036206140d98b3296fb3acc0df8d1e96ef06ec0d88ce896e306440d484ed830a13b22bdcc3d0af52db661b80fb165915ee875857b05f917ae2f5823296b706fc0d98e28902b13fc40a4b4991da09944854b2d82ae0214791495587e20ffc4aa46bd87fa2cb2051c6310aea028c35e4b439a4206fc75c468d9eb21a3259ec76912292ce631e91b6965f28541fc8956965b100c4ab4b019602097c13188fa96032c044694b2b807601323fec5890ff92ca60de81b11c692c0613288c28ea31d444f24afd8572059a578c56324412bae01890bc91cf08744734a8f8482043a533d1e711ed296e4f18f7313ed275e4e389e304a6275a4cbc64b0b7218a44cb4a4588ee0b6a4ceca1d1ee627ba4cdca051ee627924cbc64b0b720c5430e862a932b224c44c82611151264e6a68f0510423b5a2bcc1a90af2069a4bbc581021d256e580905b148924b654190911561240e1e188fa8f1322943c488a09197161c12745d989aa118a275c5dd0bb213aa2d3c6390b4d223e2439232902f187440b4825844615b240bc4d50b0d177e2ef90f6902b13f49338b2a9017367c2cc8da29013014c0d345fb82ea04fa2fbc5f70bf5201e4f1909113ed1fd63fa8de0900b19143134803847e0e62400c17f04ea08f40b340f38e9a03ca074c0e900511a6e34d858908c51ffe20089648ffb0bdc24a47fba32e330a381d0a50e051fe66c58d810686361a2fdc5fb0731162e6c285971b11161e2c5858708c51fde26983988feb081c73147eb92c6298c530915f14b51f962d685b307311f7e18783091979036606c8139026a1f7a3f1cd55061234c23f0c4951f191f7e08781668fb30d6c1b847d39e7232ba0d7c4ed035d142e2858c24823b05d408e813e8fa33e342ff47cd872a0ed2091c12307d11f162eb83e48d17033c7ba83a715fa1a2a3e1c0cf1eb512162da84c304ee09d42428e1e899f11c401b84ce8f6f1edc6ec83911bb91ede1ce83971d511ed623784711c0d1ebe79283b4812300d404847ad8a5e071a3d4d24d0789180e2c086028397499c0e5432f89960cba3c4c3bd11350b468f782c482c7175c1f540f589960b44236852f02c5009e23685e9004e44942ac40a1819e04b401980a10d1603d239ec07d02b91ac639e8213040e3a1a357c4130f11176e19985db24c20d6a206c649081a10f2349c0ab03b5014e029804f02cd151e0f1827481cf039c2a391388417082c81946919e4a03ec61b4683867a0cec26983e88cb3059c08d842680a316042e0401380260142092c013024918ee0098692820b004c082462d80262fca29dc0130a7518ae00992168c4f004c91c46218026318a30cc0131f6116f6009905881b3004c06c45378026424a070c01301c1090e009824289db004c7e444ab80263e6222fc0131f3910b600984ec8857004c79a442980263d32213c0131ea10e66009862c82cf004c0b3431d82d641c47ed41cba45616f20c9c1932225004e357801282c71a747b8415d9ef600d487c4155860e048201cc45908a61302009c03902aa0c745a481cb0026109c216815d0632058c1b881bf0d8611ac288831f8d42196c88c41cb82aa2d2400980b302ba0c64410816282ab0c745a48427085a14dc0098427085a072c0aa81bf0d8611ac32c86a10166196c5d784aa863b2d24215842d060e0c74358816280730e6401c431d860e18aa01cc45f0a921864238801300720c741ce839116522d0c01b852f019e10a41c183a716722cb418f81630396165c31090568853004c01c831d084e10a438587010d221d947b291c30252178c20e46198c32109c2158627060e039431585b888bf00e418e839b16b50e6631d8427073210ac22f86ce8b870b2413a43998632170c30c8627073216e231dc5c300261864313862b0f5216e42b388c48c57109c21691048b87109c2168307061e14de882816288bf06fc18c81628733004c0b183990b861b0a009c7ad00261edc18f87b51756084c62940138f6a00e418e8013073a1a0a009c7c30f8a00e418e801306160e7431540138f8a1f0c009845f0a6d18ae3da8b5b04262ca229bc7b500720c740b18c0516b6084c1ce8b2888bf1f0c1d383190856240a009c7ad0dce1c4c79d86eb0d221f0c1d382cf0f8a1ed401c8427085610b431587af17922d6c067802f01de010c185801307060e04494891d1f7e0c9c29b863b08bd1ebe3d78203042611c459487cd111e2e5a3e6c0310dd61aa43e4c1b303151f0e3e187ad17751f1687187b68f871ed41098c9a8f6f18643da86270b721ebc1018f3c8b87170c3db47b9a29e12b23dbc031008206cc03447af8f5e1ed461a82130f5a2e923dac03907360c723d9c841107a0efc42247b1802a41f23d7c039063a1eb41cd820d041e2f223d6c039073a0c72050cf430e0202823d4c427085603923d3c1e700e91e962b385bc8f43226c12f88ec851b0a34155479d891213021a0cb8906811e662da81208f2f0fcc4aa47958b6a0f3a336c3a70cd91bce01a90de8d0710a4215862b1f2a1a0c5da46b380460e3a33ec49f0946256a310c191165d00e631082a9085200e43b487a08c4319f41f786210c32))) (q (q (ReplayFast.packedGroup 6 0xffc50e4cd79b6206cc66b4e27837606f46a841cba456170425b81ca973f0eec75440698ce6002c034461f8c26187a17bc58905ed0e36209838c80a3193402845438372150a172c2d305c92db60af8b6c890b11cc242461f8c3e2e7a381c2510e052c560ab815f1c4d087e03d90f11f7a072207cc017043d00a607d80f900512a9e58a9091154d24de1f889369cf3185473c47f387fe1fca123c249048e3d6630a91a09ea336446d2905519893ae675e8eb10b2e3ae25adc03b1a6a2d6c02442f785ee0eca7a7c1d7049d3d363f381e893b7276c700448d891a220a63ac04b18e91f663ec8374809f3c6c3f3804e9e9342fc09f4f478cfa100c50f4f35862231aa799d1f71a9d1f6618887d8939b403c4e64285850a0aaa037c01900dd3cbe48a83c31231110615582b908810b2e16586549e5b00c40314127824e06aa220c16708820e622bdc2330af50efe45c83bf117926ae4a2808d137522de4d58403162d0efe1df88b69e5305946c84c4f80a608f46274f27893e145c81a85a6910f0f04443483d878220f2775c23904763bac5db81669e4b111c3794e359aae06cc71a4cf1837e06d46784ccd836a3332246c88b077a221a027d0eb034e1234027835a9337266c35e899c965f22745248b4c92ab25545974f2186de3fe41b54f1d89ee4092713c0851e4934d669a81b31c4d3bae0b3828b1ba1320664081aa944302bc0f44a1f9442287a73ece7d23291a6e30a869a9da7128428b4ea189423e12744c11f07cd148e10b85228d371874312869a9d03023405b4a25a09a28920a0c4f5028139f67fd85169cf3187431286290d35038e07181fc9ceb099444648d7929602344264125824a007400f88d69857166c2cf8da885fb0bf417f8b3988ae44ca505ca0b1059225e59c88968dc715ac37140b1803e02c46154e7393de424450e4b2d82be2cb246fc89d118e098c48c438d871a315a12ec1691081095e12b88df04b91e5e20087969ce323b447b83bd11e539be497893d077e250a734c90f206222ca731c8a1078222a2730c1e121d5280e0468878929f28144f2894f14060fd43bb470788de1c1c0c74e5b9a4e084c6694a0b906a099442248e391c623c24efc9c913be253c50586951409095e12b825c9497177c20e49fb9496278c4e3826113f535965bc8eb4938709646b289c28d1714bc3454e41889e1de2093c01f024d38de1cd8bca93eb27f480789f49c6313b45d24c3d80ae30f2525cb97150e098c5254e19997606fc6c44b7796ee38622c3c587049930f68a182fd187a123c12640af8a1a02ba3d2c5830f492df65be8895837a2252716cf05228e3532057c0af03b5049e00e812700a538a62c382489c3f04247e24e1d921212844854e1198d6384246bc1270025156675f81bf1a49154e2ac84430aa5162e2c58d8c912b06ec6a542579152095c44a48c19d86084c1048de1213a398a12cc8d7118609644604c6389ee318a709c053203d092e80f801f0495384678d91072435383e7b08f1b07660ed424891069c1b160c080412b8c96189a085c12b034e43ac0d4810b2465382624384c09ba330ac0ff4903920623da46fc26311bd37368ca82c5154a2c526e5c0c3063601d2360c6c1040e084c71e4dc99d02081c6fa4dad8b6614ec6d64ce3a176338a6e3ca8709422a12181cc37049d049609283029b8b37e41038e849b773d9c48747e197421f826dbc4e111f936ce2388f0e9b5b17843f24dab84720a140b341259f5e049209dc8f3077e23ea09bc13b026e059a6d1c5d707d1205e312881684bb234c12e88929b0307fc8ba862c9857037c6154d7189fe12526b7cec10412398213ec64d04f935ae13b826f0c9a359e2c185b892cb25a44b7896712da144c4b24d65912a094c44c45bb8c52186c2dd4c9b823e35924ccc9991935359620985fa9ab7377c1038e608f7311ac3dc4cd199a2231a57ec4d106712ac64e29091139d297e52f9091149524b6558892c81c7038c06f8afd03f5342e4698d0b138e12845304d0b894a4842576caed237e281c24f8a0899d3134419f48df84aa237a671cc570555235e12f825511ad334612f88ee8fef45d429d44d189a21fda3f7c7ef08d6453a3d0c7a1118926565808994996f20141374ab197762ac212ec25d118132be1ff898e933312944cc8aa6993726644f54c958c164102646c15106b50676453819d127d307e22b845109812d265dd8914935f187430985b892b3307c44e467d8cfa26bc252895895db27c455a84a115652a4e5a4889a9333128c24f89ec886726645498aed08662bd2640cfaf09d921ae250886a844f0c24113427187ee09c25d7c6411fd915162a28bae8bb714142ed44ed832213b263ec0c31699089e23482268fab13d43ea4c678c723faa2a6c6390a99318e1ff9014831318c40c44c538b1a43ea627c0b102cd176629c85d88e1323dc467825f114907d6893870903e9299e53388a498870ce419d8457164b00740d548e384ca248a3e5ceeb1e111f1e47a88e311ee22bc59288f08f7b1f2c3e383c30f79237646e88f6986b281484889e49857038c0b34c25a29a41947be4c1f91de096446c4bf3868e3a825e4caef21222a525e3c16b0c6e40f2528c6310a9e168a527c3dd08391e465278a4d14ae1e445284bc39dfe3b4c0b28d488bb33f642ec473d868e1cf2481c90311d9) (ReplayFast.packedGroup 6 0x14e0f380b300a62a9c5e18ceb14fe29241df892b03220d1c27091131249014e8c281e7135a425447b8dcd0dba1b6c37e875d00a6038425088b681c3079c58d89210642319c6d9405383ce29245778432804b031405f80250bd6079c1b5865504a202cc07283e11bfe279c56b841d169a0f6c1aa83d900a606ba012c3650af610bc0f380b30bd6009421c8391081603840ae834105b6113c22882b1024e0ce41a78ce71c650d0600a801719020cec1a78b5b1c650ac62278451024e0ce41a78e33169a34ec1a38ded1d923b94766810682bb3c4c0f380b314022bb43f1815d05b600546408f6d169905760f383ad150202cc227850f1f5a049c1cc8ca9069e2d342b784cd0a16243c4778af30562109427a86371e8903860f380b313fe27d43f1807909c222aa03cc1e7114d00962bd81e7016601e416d8015002e281c0128aa719d629fc11e81ab02ce115c5348c7915da0d1c0df8d38804b079c012867d16360cf422b81ab15f500960f380b315da0094070823d0356059c22b8a69154503861a78e3300f6057203cc57b0456079c059844f08ca114422a82d90f860384503807906822a8c5e18aa714fe31e4576834700d637ac4668eee9547079c551867d16372c6c1a283491de12c6e6cb83431b4d2a8e0f380b314022bb41d687e315ae17a450fcee10616355a503c1e7016627fc5038bc3154e229c44d84e11dba287c6a84a0783ce02cc7a38d128f8715ec789822b03ce02cc551807914d21f0c5538c7918fa33ac53f8aed024e01ac1e581f48f87079c3e18d750cfb19f42018b1b140e3a2a58dc4a509462c6a3e1c1e714022bb41d68dc71d0617a47028da9025a1f0a03cc0b302ce2e947918ceb069e38cc03c834902b92a8e2bd81e7016627fc5518a691af22a9c63c8d91068e34e40b28ec69b233ca46624d799e8e35d674183490686365a551c57b0456079c0598167174a3c8c596807906720f2c5518aa718fa07d40358d789ad333146d2830d1b212a8e7a38e2715460d2473380cf1c052a8e1698f131ac2331c6b48aa2804b35d472b8e59004a36fa2bdd0eb0af53be61c38196835f0e6411f81ae9dd3100c1fb89869dc7205c1274edd86160c3c76d4ecd86160c3c7644af782d6230a57ac60d20952b6e23a82da875b2b6c57a8af7075a2b92542ca8513162b2c32e8ad49d073bec7788da70142380a56bcf0515ae367a73dc3431b2939ae6d38d551dbe3bec1dd8e028fc739ac3f1473d9b321cf477147e38fc6264a735c993061e0c2c76f4e679d1e35548c68f0e9ca716045cd4df183ce23e23f0c5ff1fa21f82531ccb900d63452530ca6314c2138452c4c7d9d9a350c77c8df11cf6081c4104c3583ce02cc7bb8c7d1339182630485a2981711bc80585a896b70d1c5ad45338a6606fc6054ad78e7a3ba2518c19719d528267eb85a693ff27fc4f84a0789422b5a4b5c3550107020c4b58bb694032ad45188aed15062acc4c084f704ca30d24ffca09140e28041d689fe8cfb19f44a6898d0942262a713cef91b360d2477d4dc783ce13140598aed1b36394c77c8efd1b8e3bea2f9c5f31d26081c7034c63a26e3d725a1c1bf19bd2a9e6a98edd10423c2a534c083067927ae7138b4292d70f8c19f480383b2200a3ffc7ff12d6399a3ffca6d0ffe29a221cc439059526de5539037129626dc4f58c6313c92d5e1ed8baa96632cc44078b569437067c0ed80af213d0f8650d89e68683020c1f08340904742ec4114d0f8b3e3c0a684cd091a1d197e238865e8aa311a42a84059846e0162733c96f07fe29da684cd091ee20c2c7354d0f9e663a0c1048d0f061a399a537ca2b222629ba577caef18ce2b627bbcf051a9a059476b4c7998f236927b8d1691aad39ae77082091cd52bce57983c115c13a2e4c5840315a93426184830f1a1208246994e8384123a0a6ffc1e70166279c7ad8a1b1caa3c1c7828eff006a11bc1a48dc78bd2419a63ccf0b0e7a3bb2553c957137e27a47458a1894372a9c8488ace93cf201c4f38a1b13d228645c689ed893e198a4f3d1d52122279c4f6899918f12b3e4cc8dc6954f2b3c6ff8aa6959f12942508ace9b67416c521402588da009261ac16b17a926767b28c35133a424427089ea9a273c4c6d986a71ee2355466e8d1323ba331a7b8c68f0ce6018c02180011bc9339e0df81b50e7a339a6d9c18d235a36ca2a8c5970aa1274627089ee939b272c4e489d3139a27427b6cf711eda0c2c6ab8d4519b93dc6184830f1a52012465e43eb935e0faa7b6cee11d9e3ed46f249f593e627e44a689f513e13d1e7a389fd08062532745c4f7164537fe2518ad0951b37fc1038e8a8aab15545464f65943228142708a1c939f0fec2008a14938b271481b89ce97d7155454688f697c733ac57dc34f069238ca551c0cf17d52a5688989208ffb13fc3fe40f398d603ca3c9c79307fa2a8a546c17110691ace359833e87cf1a0c1f34a8b826a03fa53fcda5037e3312525cbe3110121fe096887e945f292c15540a3952e2a345458a7f152a28bc2e680a29363107c211842515f526b64d689b115ed3d8e58a921a953b0a741518276950317342e58a8081d3046c0744a91953a0fdc5484aa38f260fc45514db18d7a36c44ae4f5f9116426c4464f5b9b3e06fc66149b1935a26c41ff8b1892d70ff4201896a892b0e6424a85d69b63)) (q (ReplayFast.packedGroup 6 0x1af46dc467585d6438c67084750ce606cc3ce8db880cf0bac8718ce11ac6198c789806707621a842d48e068cc719cc05983748cc3198c1758d630f6a11d48718ce10ce61e742628db9216a06cc330894d011a27c2331c2eb08ea19cc3318e091bcd198e17590e319c20c2c6fd42eb85d6358a30ccac3155a138456342eb8cea338401a8e0508d60c6c70386630b521a7c35386a31e823d0c33f8f790c32379c1758e01069237ec18489f085d719d4670831b1c0a11ec33983911bf637cc18483a705d60d2c061836e8cc719d4670831b01861bb2197c34700fa16a4331832e8ddb19d46708e05036a31d46dc466389960d1c33183fb181519d67038e050cea358a364c1c10b3e1e1a33ac467005a1aac34f86a70d463d0c33f8f790cea18646f3467588ce22da339cdc11ac6381c2928e05099a19cc703869b19c214445bc831f068e19d46f346738ce61a6c0df8ce08d370c6c3d34675811237ba339c5251c09199e0df8bf48c330c440448cab1bdd16f610281ce8a873b2c6a0830d1de9148e1a38de888fb11f420183fd131111f66578ad286fb0be4935431382b2054409f4267889e06aa10dc76907fa24da108ca7503ce215a0c6c20719ad036e06d8a8a81c716f407140e181ba086c40d908081970a842df40c98c3a185427680e0816b193c1358c10815b34bc0dd8e9880c71de41d1404b8d360eca000c1e700c6382c6e58cf900020c1c35e86ed1c9900060318e0b000249447234001809600040318e0b037e0322025c04b0406010c01880010166019c33a8749015a393423591410b1e13e2056c00100c602b4705404b8002018c70580b310420322000c0b31c7e02d46de820d000239340618cf90376012c18383131c8e010c8c4404b800239340318e0b03ce1af2000ce3f016a36f4106803700c6382c23581bd10521a9c350868f0cb6012c67c800101963942025c04b00762cac7b58e47060e11ec88d8e4a81970e547ba8e48800320a400086a4816b38fc0618cf9016a392a064c0ad1c99018e06180b319f206cc018804101921a9c3398062819306cc6b985a91c9d02b60f384891f1639440ef8fc5045608dc71c80c319f211f434f86bf041602b46de40b5874239442cd820f016a06342388dbd0d4a0e5c3aa837d1c9102d600086a50319000672586c91eae1d545fe8bf90422166c3bf855301e2000406580c9037611c4575826702d218dc6b980b50cce48120c6c4710062083c0dd818c88fb11c4018818f0e3208246de8e390592148a056cd73006a0884164847d1c16148c13b8e390b1e02b47268795101e3942056c2c9044211f470582770b1e09bc11e823f1b9633e482a8e4721d6075c1cb80ad076e0c4439e447d9b9633e46b980351c9e11bc11082c90366062c34f8f2b0c32393423e86ed0a8518665fd87431c72037430f8dcb19f206cc11082c904de09dc11585830b6e189c5a286191c8e0c4c24147438442372c67c82c9006206cc3a18e4d0f2a09dc728858f08e2082451147439b9633e411082c90dda11f423585428ddb0c3c7254669890e0c4c26041cf8e8638540e781b3036a345c8718e9083a30d2c1b741cf9afa3a4c23789250d463de4353867f0d3e3d0c7a0803500d6073c68b831b21c632ac7488e77011239b43348dd303a204b48788e3c83a31d0c70a8e8d07220742334c7431c2a0e5c0e8ce871cfe0c2433641cf9c7a3074492869f1e86254c01a86a70cfe1a8c7bc8e9308de32ac73b80891cda23347488b631ba63cac3a18e1501aa0b3c020806b1e7e43bc87886ed06e6073c0e8895d022205a4064866892bb1d0c70a8f41193e0c2c743495386220c6473688cd1d2124966be85a91d251d0e3a18bbf1d211d0e6e58d17037e11ac4928e3d039a1aac34f8e931e7e13343a181c91cee00245f4830d011239b2492c9251a2e012c84c4925977e3a4446690eb1cd90c7e23581bf0d560c3418f48cd88d622de0df8c0c844b08943d547e3a28643ac0c347c397d602e23cbc63d0b451cf650d87e68d7b11d43ce467d8846108456e4663806a43fc7e5450f975604fa285c4f509ee28f222acd6704dd038e77580e283f31d3485d81f88873189c4bb4433887a19441b7439f873e2f2a200c9ed0f550c8e191900087c318cc27090a687b7473c36e86870dfa428405c4317862e45721ecc2b705761db21d6ccd1113908a6114828c86d72f9c6814355a35e30521a0c91502e623ba161c2c312ae28745078387139d0b0e161840107ea284c1c38a168587254c4ae83870f2d0ac624383171ea908c62078ff2835f102c1c38231087a18748b3415d85f20ee2093c98f1dd22602070c23f0351028e50f8309061e34ca012c2a30049014e4f08a0d137e45bc50a402583be170c14c82a505260854101825103ce02cc05f80c5004a0da41b083111e6a461402983ef083a0e441e580e10146049c0ae8993077e24ac78e84f71fd223da0aec25101c20fbc0f3815d1256138425088fd0eee2c620aec22b04a202cc7ad8c3500d608f40fa816716ae1cf2093c1271cd63c12093d18504a2079c0ae8c35077e24ac27b812682bb079c32a918504a202cc11e823f02ce293c5ab8bb715ae13bc495812797aa36da051c1e714922f242198b2f154a128433181910586028a070c1e701661b3c4ce8f7680a7079c029889d11561b3c35e899d1e01) (ReplayFast.packedGroup 6 0x3464e180d11329041612891f312b2160c91340cb8186032c0f182a304b1032e0f182a31602160c0ef815f02ea079c12880cb0cf6122440090be819702fc1518cd1052a2c042c181df02ea094408281a1019604220d0c175052a0a8c059812908b21adc0de81bb198e3554680846f00f6298c66382050341000603d807d0001057e12882a90ffa079c0ba87f70b92057c5c082a3052a1adc400c31900711fde12887f719dd1ff61288ce48fef079c0ce91f309c21f5c4a147ef82de482a17fc01305fd1fa6009915c8fcb0e642ea86688a5718f4931852a8f9f081c49340a19d763ab46c58ea31bc21fd405047b5910e220a3d3ce03061e37e22c2cda7061e3682104c20900ce081c0e7420984121612140c1110501151611b85448897311c0d881bd1ad90036006844a804b0034012466f801a19ba3cac00d22c9012e006804a81c700340714787801a36aa3bfc00d10051df60068ba4892b003424a4125801a04923b5c00d1c611cfe0068dac8d6f00346e84671801a33a209bc00d026d134600684d08cd3003457e463b801a1fda316c00d176917de00685f68c5700344004629801a1f92009c00d0025188e006863a8c430034316453b801a14ea30dc00d0c5516ee0068bec895700343104485801a12aa22fc00d08bd10b6006842c885300342144427801a109a1ccc00d0731059e006816687b7421c1c391e887b308141068dce86e7083c03340b1801a360401180b0857b05bc27a809f07b61eaa15dd1e313fa27c41fe89f685732b3c4cc89e2856f0b3413b42539292127c57a422982d623ba0c2c8c704a623620b0cf2f11fd056e1a982fc82a711d4334406f807a1ada024c319090500360248485030a01bc0a9867107360f640068be1185a0dcc599406f82a6121402482bd02c20ae430d82bb0c5217041c8839b076e003407284170186440c037845304021cfc2dd84850c46056c15b82288e7f0e740a945bb82a61214024873f073616ea39fc153057a0584314839108320edc072800c82a719c4024848517fe0af430d8153001a10f48e04671890a0124869448580923da21b9c03103660c3c3f740cd9106428c445404980920af41b98161019a0adc0c28191090a1dac1d14373a1ba2e2402480cd057a058430d81530c521df2066c61b02a6012421e800d072a1cfc1cb910103ce437423a82bd030a058426284c11e26163c4478b3103661e22024d0dd08ea0af40c281610c520e741cd839105b600341db801517ca012458f8b5d171e2dcc5b480cd0a5e120418586708093437439f839d057a0e6c1c88475001a0b6c00a862902c20edc5f280490efe061402080b303660dcc5d3830b0cda2c1c91e4373830a437415e873f07360e4423a82db009206cc1ce800d002a18a40b083b717ca1dfc16980411e2602cc0678f2d0cd60ec41b986a1099e30223bfc185176230e463f81b3061611c4034c21300d101260248b3e8efb003421e83b70f11033606680cf16ce44045b94671874e19c215ec629062205841dc800d06320c6c0c282bd056e1dfc86983d9185a2ccc0dc86cf06d21df23bfc3191ed11df61b381e8891f123c525476b85760884648467b979e384a338d11121c912262448e1e8cdf18842e0465999ee36ba304c64122ed003e6a98f0b061e3c02004c00f00ca002400587cf011d003e338866f1eae19ec00780ee8c0323fc0308838804b079c26280248b2b3edc0124553962a0ee4919861d0bb114b60678c628a5705ac89044e590d221ac428444b847a20221f8c6390fd10e06300860883f33f445cd412388f60c2425640d980b20d2406c812307363b6a091c0890cc1036602c86610692048c0fc80d901120e7476d41f9869219847da80891db60e44767412381123b8206cc0891bc901665c2866101120e046b0803d074236a41f882030412083c6bd8d890306037407982e7073a0e5c225845d08a6440c06c8f1f03f2048c0ab815900b1036606e8183045a0cfc00e80ff0272036411c865888970374173909d217e3fd41f4822d01fe04e46d543f18112364c6cf83f1074236a4237839d072e36946cd85e90a5e470c3b2876b0e021aa41c18005031d0fc61d383971b350e0601b86610112364c23783811b52084c38c869f0d4a1a8c7a087551ef2187c6cd83911b4a367c2f4877d0aa6112c223852d0a56165427280891b262e0c5c38f4509ea0bbc6e58cc685df010c18582ee87030e6c23b83951b4a389c8818d9f019e0e9c663810707e20ffc1c0915901dd198633083470e861dfc1ce8d608eff1dfc1cd8da88eff1c6430f83911b351da610e82a080d300dc26790d500d21a9a3a1c66106860d1c6d2473da1aa002c57547258e4a3d840fe46619b2e0d24776839d1bda365c1a48eed0cc20e6c7da8ef28ddb14841ba466187223b9230fc6a7006e084c263432f88de0cba083c30b020d1626324866082bb16240ae44b5896a1ff22aac42f0aa909760b6825c85cf188c30f42e585ce0b9233ac2bb189d19ce10188c08497092c7e2466382f6102c90946618baa467225dc1451f210ace15986310aee1842247c16902d620d2180c3b7076a123c18042eb987a31aa158c565097616fa033c2eb06320bac23a82db002a438c7898d6319c2198433180671bf60c2c6f3915d05620d2c6f792251c0d019e17590e319c219d433980670082))))) (q (q (q (ReplayFast.packedGroup 6 0x10941968f430e961bd435486810c1e050c0a4860708de16a404890691ef903ce2108423134219f4046886e81af103c08f8179027d031e1768047084a1084211841f08ee031c06b83ef02be05dc0798ac915722b04409853f023e43245e8813f05f23232079c3ef186e011c18880f282ef031c61b84250842108c0bc813f023e05dc188835d1fe6431c57c4177808e10842118abf072a1b94753415f818e0fbc61b80470842108c044815f02f204fc7c9811f06ba1f3455f415f8112031c1f78c370842108c20f815f15920ad4560415f81120fbc61b804701e71f341f7804b0c1e1084211841f16062b7c4d8811f06920d7c1b0813f161621c40bb920d1535035e17680470736031c094804b177a00cc06b80f318ba0d1c65040f3808e11dc8818b4b011231141ca80f281af011c23b91031696035c62e8089188a0684375868121e2300a06bd2491ea62f4a063c04708ee012c88181fd06220c64063839b072a035c5938b371682493c0af40d781ae03cc6209253187503ce0d082ad0dce495463740d7805a011c23b84210846107c5dc8ba917822ef45d981a106da035c37384430a522e74389871f0d920f142048ba30b1e178c10c856c818f012c0fe80470736011c23b910300960c4402384250842108c20f839506522c9c5de8bb317722ea406b84a9173a031c10e876901e642ec581835d15f107f6023847722061084211839b05b60e5400c801b05e60ca45938bbd17662ee406b8b9d043a15043b481fd21763d8455f40d7884a108406b912709521c145d486ef01122eb41a29248865304b4642925318e50bce023839b08ee10942108423083e260c4c48985130e14b417c80890f890bb61d0804682bf2f6c0d08b4e8097011c02583a116bd012e023842507360e545bf8b75248a1c14377804b16de30645c5404b808e2dec23b808922062c841568b6a808f012c5c5804705da2dd41c88b7b16fe057c5b7808916d60f541568b8721c62c82176c04b05da2d7c92c804685db012c5c58047072e2dd4297839d06fe2dec5bf87010bd21d942a88b63170d068621284232481057e1a183288097012c198804707220e5c0af8bbd0d6e1c7c3a7911f1731057e0238331078e012c1c883970342057c38c869f1e8232140448c45084a108c1ea8c9d21c62d2c021830b05d9057e198815f008d068662e8bad02bf1adc0af871880970f1c1988047009631541bf870b0e0a1aa438e86b718ba0e7438c8bac80970cc420380470846107c044846d091212b4174833500962b7c1a481a1188a011c1d18c8516c6139a0d0c423083e104c208840480970ba42ed926b03420ed41d9925902ae18741f4839d17721ef402582d90f5d068661d82f317ba06042c48c7708ea06822c4c3d518dd12b604484ad0a5b425c30a81ae895b16242038331008e109421184ad1239139e1ea8c9c895b108c1b183650c3212b4273886710ea138443944e78c1e050c0a486070846139c5728ae10bd2102c8348c7324ae16a2273c08d134e13844d244ad881e05e462b86130879122621284210846107c244867d16062be41b18365160a21bc270808d16120aa44d04489884a108448f842101121114244836306ca12b41ce83b502ae244c41f8c89011a2222256c60f0842050c0a4860718e60dfc499883f120a1c2c834925a89130d24489446d8dd61b9c3548f3b0e3e0dfc35b8c730e320e745d944458842107c4984405961e268c270808d24bd0f1e0238331084a0cb43788f430e961c4c37a86a90d020d1c265846d0c1e050c0a486070846107c1e3839d0e3202447bd85a91e6e139c5dc854f20d20f121e3c347084a0cb4378871f080a3cec1bf8c73084a0cb437a86a90e320e5c5de42f3884a108c8ab407d80fa109421082f286630cc464942f3868a490c1794331808e0cc462683c716a20f548718ca687ab108c20f830907a90f1e1988c4d055b1094211841f0616010c15682ec86630224632833116562d42198c07d080e011c212842106620cac3788f3b0e3e0dfc63d83970b922f12198c331061e329c23a802d008e10841a2877919422f141c882130a5a31ea198c07d008e10942108423083e0f1c2328475194e165c0df83c50e1e1c4c7a187450662111425643c78846107c2448c7b072e2f141e387110e3a172617983911941122692987791789101e203804706220c6418d8c4d194e324c5a8859720a9101e18380470846107c1888319063619ec20384890b2e0f1438787111e821c745ed86b70b911226212842318922d3c02182ed0dce1c4c24446b786921012203c42508461adc37386e9080e3122374c423083e165c5ed83c50e3630ea35bc423083e3cec389837f078a165c63b467b9882322c5a3923b17b517261c88c448913322c211841f078d101e1768043169d0f562cb87a917b50bce210841f068a491a102c421083e2cec5a58345080d068673c909682bf1aa4391404799622e4402384250846057c656831908ea06846288043040a1a7c7a082ed06163262102c0470b5206cc1ea8bf08343057c656818b8a4a054a0afc047084a1aac34f8f411e8645241968c51011231a2023cb5901862d645c8803508de438c18d8cad02be31a40448c51008e31d45f8404788f6109421181b5008e062c37482f282bf438c656831b1722109419686f50d5231d42d481b517e1) (q (ReplayFast.packedGroup 6 0x31a01dc0f7007505967608309074e11ec178803f213103be75b80411d8203560df8087861e226a03ec3911d5d010603383911d5e3b0c06782d321c6349c6c68475006e11bc292879d1c42010403e8bf70d3e1a9c32b868f010e03ba063cea501123a72033cde100ce35746ef80c70736089a033c0c707de0c6423a90e3073614946ae879d006a334c3db80671bb60db46d784711f961a7c35386a31e823d0c33f8f791bc232ac6eb80891baa0c2c33640c79aba0dcc6ee8de1018e0cbc6eb80891baa035428885251bbe372c18f8cd281ab37846ae8ddd06e6031c1978dd7011237542d4869f1e8203546ef8dcb19a605948a480b303a103566f08d5d1bba0dcc063832f1bae02246ea82cf0b521a7c7958f4108de11d43ce8adb21c636bc00c8cd301aa12045a281f303a60bbc6ed41f384563cfc26690ef0d3a09e40f985290402370a063c0c70a4a0db2063cddf1b96031a1b6c47506d90dce6f0831b19a611bc18383190622377c3338dd486db1e746d781b31fc2334a113c067044e376a03ec46f00f9089e11384970a9216fc3a34227868e0d246eb8ddd072202246ec82271ba90cce73081528497092c214433181be396a196c7d7115506d65ef91eb02c1013655b8aaf08c2260201dc39b00762ca4196403b99ca00ec026844b006a0e741c883310cb206d47da8e16866347d40d881bd041e38946da868b1c5506d60da8391073a3aac7da8658865b2ba4760406988d206fc034432983ce120a180c58316e10be623d8d2c85e714841cc42ed8fbe364c1858cc684e70794137424d8216339210cc919078224420fdc39d074217fa0cdc83d1089060e75a8eb106923612050c7f901420d2415940df841a0dca03bc21d0ac601dc27c81fa80ef09342b185690a82087485f85fd0bf217d40c181fb072a079c7fc81e300ee08647b082a9052e077c0ff8995003e037c0fe858703363394367889d12aa3ac2126c0c303f5086610e829721e507ee10c8541043a0a5c0fd824d02aa0914139829f144108662a0821d052e07ec0ff824d02aa11dc01190bf0bfa1e340c18218849b17f423b8541043a0a5c0ff827303062f442b1850703f6007c06f8371179609dc12642b5868a0d2469e424d8c4a471412642b39a423a5c75481071bb90ab67568e9b1a4a041c6f0429b911a2204130887c84e7150410e829703fe07ec3c68477217e17f40c18fd902aa006416d802303060d7c10cc683102d081625584c083fb13b40d541af848a12440d6801f0c45045e0e681170a0d06862c0845e827704ec47b4047808e0aca0bbc0472199057e023861082b7011c39c41558bf217d41cc41498f262a42079c793152223f2063c1bf19a5024611b8b7080fb00c43e44051835e18540a4404b87663d641da40478122011c23b80c7060e0e84025841f072a43f41cd805100fa03cc0aa80e51ec2056c64e8bc1185e04b410688dd019a0a6c467415b808e0e841878309164e2cdc044820482ab031c18380471c6e0e8423b90fd01e6012c048807d00a20e6c1ca815502b63d840af830f16962c9c43f8b3482bf32745e0887f185d055602383a107360e547f980d7186e18541db878481e7012c063809100fa01440238477060e0b6c00b839b21fa0e541d080f302be106c7f980d7186e185411183b70e52055433e833f0e86329a0afc307008e38dc23b839b21fa0e541d0815b1ec2011c111827282b70c1c2118155169e32745e0830b207e31240ad8c6082ab0c1c1878309164e2cdc0ad820480fb011c23b8307073643f41d08bb9168e3214645807d061a31640448c4081e701440238477018e0c1c1ca809100961084211841f01e62c345818adf02aa268c046887103ce2c2c072912e82ab0e2c20a882481e7011c23b80c7060e0b6c00d801507360e54210841f01e6187473c893107d20f940ab8333060103ce0238477018e0c1c16d801b002e0e6c1ca8421083e0edc1d9815712620fa41f382f90bad01460238477018e0c1c16d801b002e0e6c1ca80910742012c210841f00a2079c0aa85ad01e605dc264815f186e2b9c4d4808d10ed05de211841f12510556023847705b6006c1cd8395084a108c7dd81010b0248ac0aa8363123905562108423083e2c0c4d8833307c9014606383070122012c028804708ee031c18385630aba159c16d801b002e0e6c87e839501220e840258421083e16b40798155099230dc0af872516262b9c5888a73032e1384546415f8992055c1ed85d706fa0f9a0aac423083e2b7c5878b0b02be1384653830f16a103ce023856707360e5471b9213216605ec0a6814f076e208c0794051808e11dc2ae82db00360e6c1ca8fbb02aa115c0bb8051242642cc0bd864d1e42053486480f282ef115c22287c50666180c4d84155808e11dc2b1856705b6006c1cd83950842107c933922b0cde19343278ce3126102460238477018e0c1c211841f0122438c1ca8adb0736005c00d81550ace16d42d885ab0aba158c33884d12176499c25c833d0f3a0df40bb8b0f1616283c67784e115bd05de0238e3721660aaa0aac155018d057e642834919250246871804708ee031c18383a10096108420f815f073614943ce8091175a2cec62e8bd9069204b40d987210b5102461a3809082bf011c1d0815f073632820afcbc500fa31920a4c61307b5050e25584c28123) (ReplayFast.packedGroup 6 0x1340b7878f05b31a1436d82c085671494128827d12b1068610d82e72129041e1b388ff11c20d8c48740f580ea01346914045820e35fa015c89d0342079c015836700e900ae0d0804906ce0d8c672802b05b6113c232845108ee07940f081ab003a0cf402281e70a2204ac02691f31a36348c6928d191a4e3df423d80f50ea6347435483970e32019a015c04903420d9c67283630ca2079c288812b002a005c015803d05b207940f081fd0356115c22c833d009a47cc68d80671a4a132c3838203039e17d42b641a1913a0794024812b23e600b45248161063607841264045825601140f38e6120a20caa095c049172a01240e9812b04fa0da41ae8367063616fc1d08311072a0e6c21790b3179622140c2802d00ce0acc09681a0825704ac0f1804903a616fc1d0831b172a0e6c3ee83ad00ce22744f58e19025a221464d8b3c825701240e9831b1f7614e4186864b025607845b8832b99ca2272186c3710a7201240e9831106362e542df839507361f741d084771f760c341d68067113a27ac70c812d110a315c59e430d8fba193c14e81cb110a176c46d89eb1139074e02485bf08ee0e542b390fd05b6158c1cd801700360c340e9864f0b8216045a48b7d053a0a3c4ef41d38b7e158c2a48fbb065618541d6802d169213241ed869103a50cae30b8fbb0b82189c2c08185169200b2186c5bf08ee0b6c00c839b0ac6159c7dd90b504fa38dc909918f029a0a320c2c18511dd001e8f98c0112b100162bf84b31ae1000e18683a11b9600d400180311995000e0188dcb061a0d2c0248035198e001466183971982000c65e87df000e443c195400386960d4c65f839d199233141a18002865714bc1d383828007332c65f8cc5198214bc0028003079a0e1479c832a862f45ac282850924cd0c366e58f12860b140c27f8501164a45f2095c81502550bc6072802c85cf175c62d42c78c6e0b1c60342cf8d9e00b2124c7ad099d01a618780688183145c3448e80805b00b468f80c1220500b601680491d65089e0968066805b3ad424b805b1b0a00b41248e9f068e089c74a831116fa27c2124ceb31a3e02244668e94844f3acc4668d1e805b012475a8227049214447598eb708d2347c1868e9501123a7c6c2802d068e132c61280611ac9089e1138d851a3e3acc1868e9501123a7c183839b1d620d1402642499d6a3acc2df8d851a3e0c3474a80891d3e0c1c1a38aec844f361468f802d01660124759830d0d563a5435380890cfe3a7c8a68eb484130e840334205826a04e40b341f3811a05bc04f84af2055012e188804a83a7063444241a191de245c41c85e7121d012e1ca839b00950636477891b0aae244a0a9c8ef12361184489405188160142026c60111390126292804d063211d40d081530c9a012471b920104090126026831908ea06840a9864d05b6006c0248c1f0f3a48ac85b839b24263fe40a8830482a70684026831908ea0b6c00d8019002e005424b837505d20ca40a98c1f0f3a3084915833f03a607cc0ef81e304120e6c1ca842d0b62159c84b90bb07c606348448e29021d08263bc8375193608044cd89b68403191457141f3892e11d418c804d0342054c3ce82db0036307c915801705d20dd41948c21067e074c87e8b7683a71de41ba8c9b212e42e45a481e3230a39c40ef81d3206e22e41aa893883a71234201847d03a324bc1de893c83430c64262418b8f6a2232026c3190242062c2db85af0b6a068418c847505b643f43bc84970a4a1e740248c1f0982013424240f1a46a224a026c5c508f2006400a82c905ce03c4026829304d23ebc84b810f031a28841b7418d818a02fc331816705d225ac613404d8592094400b82ab0bbe0cfc613804d031a077c1b28ff912ca27341f78af703a21fac03e81d314f22f1c52a41d3a3721d843b186d30dbe18243c841d194d629341aa8a26831b3d341b7404d981e1ac491885f3059e0132078cea7052a0dd464d8fae809b1b0415585df067e03c40e8804d131e2b3456a8a89156e044c0b5864106aa2f548bf8a3709ea02340ef80af10c50136078818d15062acc557804d0e6e14bc44284dd02d619741aa8fce831b13845428347031a01aa0e8c9f913fa27c44a689e309c22f1a0d0c31908ea0b6c00d801503a2121c1ac8be50342130a0e8c3190f320c6423a82db0036005c0e981210c8a12140e88ae30ba60cfa0e9c319065241ac37641d18c5a309c38b8665191a0dba0e7c21301be00da0cacaff1852290a0b2c6611e15049e1cc82870c4103de7688efb061a351a078c0f1024e0fec1fc8ab681e32abc7748acc81df32dc13b40d5841e16f2068c1ff01a1031e70d8ebb237a348203fc817049101f646884e111a9010645588a709c22272009c3d707ba0ecc00983168077165c0914037806e372c69340379d6e00dc75e80670076080c6c6812d01e23d5c3528f7b1d8500ee03380371d7a0104760807f1b1a04b401d807d039e08243e788c523960c2c1998e9c80ff00dc1d1407d8f1a1d3413c82951c8a220c1858e9d011230f4752834b068a01fa020c0d500770c641888ec1119a3a7201bc037060e0c6418d83111d82349c0338eb71d3a010c0df81950cd63d04602807c806f019c0208ec301de349c1c88eaf0076363488180c11d8211ac01b85a90d3e1a9c3518f411e8619fc7bc81651956))) (q (q (ReplayFast.packedGroup 6 0x4545b2407f828a0a0c01a821e809740ac05b8145013602640188283215a07240f79078808f0a6414788e501d6246c0038915118e1a5414e8884800f041404b88ff008e094403f80070ca605f414c81dd051e227407688c704aa0d7446c80b10b0611fc25b8108800f03ac48d80f5110a23bc68186d70ece012c0238251020a245c3198007075a15242f785cd0526239203fc09706d223fa025c09711fe01fc1b4804b107101fe1f78bcb23e6011a025c0eb123603d4442809711fe0fbc5e588ef1a061b7437e83fb1226011c1288105122e1efc32682b106ba484c0e5890f029a115c800832102c5011e07a8885012e23fc075891b008e163c1b48839009601fc10180b512260fec04540b580fe011c2b380eb123603d4442804b11de340c36e86fd012e23fc1b48839020a245c205921306ba05344878f672002125c19083ea811703ac48d88ef1a061b5c3b386dd0d2e041448b86331226054c0c685cb0cba04c43c5808b017901fe07a80eb00960aac48d888511de340c36e86fd012e23fc02383691072041448b807f121e3d9c8008497064204ac6b58549073614740c6407f812e0d7447f404b808e025c47f8369107204141ae80eb1236245c07a8885121e13d404f8299118e2f2c1f7817d0c9a1efc14788e50b9a102c48986f9064201fc46c814b21062444368804b0eba01cc24b8f3080ff0a3c2c1826b016a11fc15881dd096e092c058807e808f246407a8885012e23fc075891b020a245c3e0836906ba20e4917890f09ea027c09988ef17960fbc20589130b96044c37c8327064a22745628c6700be1d843ac875d0da61bf43b3804707a20d442a688d905ba31ac488837905c904ce04f84f50c660abc68187db1ece38bc3cd87ef0dba1b5424d849909ae022c37e8351221219ac1d8869d0b8e15c40ad40f5812e23fc0828917113a317c47790b506d20d7448c91f31072481c48740ed8532237a04bc0f501da47cc076809701ea19341d687a512b103b604b80ed107203d4477816f020a245c3d586dd0d0e00b409988b30dc20c3c1aa413381d6246c41c8105122e1cd4487816f060e18cc44e804d09460b440c880ae812f03d41288133216a221407688ef01d6246c41c8105122e09440b783070c66227402684a314fa42c41688b231166025c0c884ef03b504ce0768839020a245c07a88ef0f561b6c3ae86dd0d2e1b643b880eb123618cc3e08919093e10048d985170432183427984f109ba01442d18a511226152c2f488c70d3204cc0a9865d0262022c26341338546221207ac65301ea3a9c44240f581da20e49178105122e03ac48d863303ba227490c88b281db03b40f188ee81db041448b8365121e13d415f80ed110a42d448c91b30ec61b7c8f98b8c81db0abc15f8105122e0d9448784f501d6246c31982291a062c8c36a8497093e246432686631ff2244c1f785cb058e056c2a4856f0b7103ae14f88ef020a245c44e80eb123247cc25080ed0a9215ac07a82a9122a0d044428c310b4a14ac4878577036a2362076c2a5020a245c44e80eb12320a7c47780ed11fe03d448a8c31121e0d8407a8915053e03ac4778105122e47cc15488850c121b743978641107242447c0844d14920fbc4898fd1091503d607688ff053e03ac8f98105122e227448c84a111de0da441c835d1b7503b614f8105122e03ac8f9827705522214114889d123212841838253098a245483b80f481d70a7c152864501d6158c2b98911052e239439d818481d7158c14f82a5075a2274082891701da23fc25188ef0c820aa414b8b55110a239436d875d01d613bc28d40eb81da23fc14f88ef020a245c44e83ad16aa1b6c3ae8baf121e1b54365822904de160c46384a30c8a190431385f70b8a1754140891303d603ac1fa891506ca1994026814f1fe20b42075c31d01d60b844ed40ed81da0a5c47240ed8552158c3df8c8704022bc448983ef054a03b414f88ee81db231c4428133122a05b408289171f02402436a86cb01da420c46c41338c8a1efc2b18417190e17fa076c0ed05522212076c2a5118e400c36e86970e7609443698583020a245c3df856323fe321c1008497090a244c64184ef0b9e04cc3988b530a2a03b4912418591b223bc0828917118e06148bd86c516a904160f281a1020a0aca0d0c8ef020e24548488107122a0acc0d08a4911de3c4436e86fd0f7e0d7c48781e1116639a482d82dd06420e2416b82d50aa50686083891511de0acc3df864b0342158c6438c130bfd06863df82b3020e24544778f110dba1cbc0d088151222192c37e86d90d8e149417383ef212a086c17b89af1ace0e3480d88d905ae0c84081835f0322243c349905b11650bde3df82b3102a192c083891511de3c4436a86b90dba1bf429281e7107215941af890f03c222cc734889d245a30a482d82dd11b20644190881709290b9e36e872f11de041c48a864303ce20e40b7843483430acc4778107122a190c29281e7107205bc3df84bd05ce068421a42e78b0212f43258c870ab615847ec839883431efc10d8565070e0bdc0d042b383ce01340f38839020e245447f88ef0c8614943df802b04a2414c84887770fb624645dd890f0c9648a42c08565072a47fc1be81a0820f079c41c88ef02de0acc48c889d23e6448436e8687020d0ace0f38363121e0d9c15988ef1072) (ReplayFast.packedGroup 6 0x1c944e18e5f0f9e019a01cc0c3009202cc0168b7d0072074c2df805107360e846a48eff1bea11ac106873c8073030c0248b7d113a030c0248b7d005a01440f181e7114e012406180b31526265405682031a963bfc1cd839d1e0e37dc238873c804b102c05b40138026078c01c802512b247cc13e801306d2078c4ac81e700ad0096024802480af015426240258072032c009836903c60d9406181e700ae00945be8109033a014461e80ad1dfe0e6c1ce8391014e37dc7da8ef4815b127c25188a880af00e4065801303be05ec1b481e306ca030c0f380250eda30f46358e63033a238c0de8605036206ec3328d55015a0c8427082df22262902012c0130c9a009201cc12503ce001c02b88a70186004c0658049038e348c24f80391151071e187830b01b23afa02bc0c30026032c024836906ca071c187830b00ae3a620e3cd230612346402bc05719c90496009802c8197001c0f383690072131401c801302f60da40f181e71526226c3328909008e24342708ebe80ab012413e40398c9a004c0248025856616fa009c1df02f60da40f18365004a015409280cb090a004c1378c5318d615ec14587e8802705ec012921303ce0da4092803900aa16041b280cb090a004c60f866505261782092c02502f6484c02a81e300e60e4c7b0879e80ab05ec0129213072205ec01292130c9a163c0ef836903c60d9406181e701661c5c85a8663009202dc092839b1ad616e410180c9000e071c02a822d09c22432116c369018638cc44d41c7814e02d41168543169a2b5c29781c6845b1bcc29780f70cc20d1c1848ec4824b009433190b50e2e19340bd836906ca186c17f8289024902de0e28b57067646a41168167003a008c05b40559576262c5658a3500aa2b52012c1e304ee0884111802485670e6c7fc402586d2078c061802504ed0ac62708096855f088413b41f184423cf20e3c469038e07c2141c03d0442036c16483a1173626bc146428180f641e465942619d360eec756411384c2248a088c111022509fe20180968423294c108881114550956848875f232a2c5a0b6c16d1c3101f603e800684a713841fe85348497353467e8cc2845301448f1421f897e203210cc7970eea44820adc8e9127a24c41fb815a80db01b401641438c8e11cc10c85f50285086629c91fd0859080621f8761214d07be1ff8b1c8227023408941558446055415541d183a224320eaca570eee29da0e5c2cd02fd004635f89910a62004434e41c9883a28c20dac77712ad05660ac8f14835f220473a8878834305ac1fa9130831b03c40c2c5bf115105f62378cec82db06f40dd8cc682c71f4c60c415b8b9a1cda0a9c403097d01e613284a10f360b14306926280a3052c154814b053a014445583fd114901464558051029601e444c8153216a22a415188a709c220b4449816f0962182c8e74153a16a03f6151899480f327540a54051915601440a583fd03ce28647b282a3053a1c244f48f1d02a50146455814b07de0fdc45190b511520da40f1817503ce014408f88a10082226c2ba83c100f2265407e813e80f33c9c03c414b90f204cc20188aa826704cc0a588a482a7077c4df414ba0ee0fbc5e583ef10f20fe40a581531146014445088991136034c454804b078215d441382a51125054e44c816b1146014444d882d11420234206814d06c63ff444f8321013e0b7c7f2834c82970da44168367209e0234453889906ba179c44f413387fe21e2098cd03221a404a08ac63509764122089c40320e644b2084c76d04ea00b2082c1bf1a7d03ee0df8cd881eb077451340f1a14a1c0c01640ed8bba1352075c615035d039e31c8ea0801b055c006408389a2020a069c5630401032e1b48328817b01dc47340b788720e6205ac2ed0ff502c6268896a814f028c799405980b2369a052ca031059025e64a91d68117044c7c8407f87fa4082025c8a71152127c44d4047a3a63872014c0f11189001e003891501d600a484a8047206e23ba014c007008e0d044778915020a245c075891b0c661efc014804b02ea01fc1f7821b023e400c09f86d70db603ec07e87670eba1abc4638ca502ce243c8eb85170c1613dc24b85ed096222cc2a48919015e16fc11e8c9080ff01fc025c007008e23bc48a88391f02001c08288390052011c4778915122e03ac48d863307de086c08f9003241a3dcc3d186d70db60754305890f0ece1d7445985ed0a2e02bc2a48597092e24642df89af07d20a8c07388c7072e17ca014c04711de0abc0038341122a041448b80eb123618cc3df804b121e13d40148839013e022c10d85e520063dcc36e86d50d0e1bf40ad878f179a0ea4488804d179a0b7416b82d5066d022e0038047068223bc48a8105122e1ddc508845b03822272014c007008e23bc48a87bf0116056405280a7206e0fbc01485fa811705d408280070096243c0758917008e23bc48a87bf03be22cc44e8f6f0196236478887770dba0fbc10d86fd023e416c0b3832116d9012e075804711de001c48a87bf0096022c1f7821b023e3dcc3ca85fb01f60d845a48691066a2c52045c04b00ff011c4778007122a227406587768097001c082883901d6246c48b84d70252011c1a088ef122a18cc3e090031f021b7436a81d50bca1a1c365829511ca227415188c7009601fc05d805f00ba087c13f828301a6)) (q (ReplayFast.packedGroup 6 0x944003801303ce010c4a089390be237c2021c001009216fc8b589af007e0944003801309c223f449e877707de425410d8c57072e326a01fc1e3007d00e61a38d388043078c00a804901863cd413a80b6803713d427b83ec8017000402480c30036163c0058b7d03c606c2005c015000201240618311060e02cc0058d4b1e0e3b54021865e80170054000804901860c4400d803908de163c0f3800b1a56353c23d8599005a008445381e304ea09dc44e8cc30456165426c8fcb042e1a7c0088a628017030c02480150622000400d80390b1e0c1c059803100ae46f441091bb1db2388c0058599005a078c13a889d1b1e08ac11b902900d5015e00a83110002006c2c78021005a16644668ed88073163c05980f11326008610184f88037005418880490186006c7828d4d20aa3b5a00dc049000200e44d7916b03c6008401680130186079c00d8b4d114e00fc7b2909113a2279201fc2a501dd006e0ef8039018a02fc00a800100920d84010802d018600340b3801b042a306c11084571e2629a400387cb101e01ac6bb401b8002012400a81df005a03245cd80c5001a06440f1831106c2004c06180b304de08dc00d8283145e1ac40848bc2803702fc0628167026e3e4c08f8205003500e60f180010092008401680c3036100860618251112a0612000c00105520e8402482a50bfa01dc0f18013230a077c061856309f2265401680670042093444e81330f9e397a010c0130186079c3678a49125604ec1df816d13d60d2440840018072163c1d080c303be078c0098001230a031405f801506220d8402482d707360e542b382ab2176065c7a8803f04a216b42d9826f0f0e19a402b802119d62cb40c8844109de001c0f183610026079c059806511fa37c427081f7151a0842032d03705821b7436a86db0dfa1ae43ae819523620d1c270895a80af078c009918503ce227445388ab1132049404b403f83c6012406181e7025627ac45388ab0562226201cc1df0002078c23b8549002a0c441b083070092004c06181e7016619541ca83cf0c7615b4101839b007e00e47b08e0f049a1db444e8db1018d00fe0598bc3005a2df40a591f28073078c00991850186079c495813b0d9e190403c89ad13d500060f18477002a0d8400981e7000219540ef82a30c7615b2000c129018a078c1d0801506220d8418380490026030c1cd8395193615742b39085023a30dc2878f4903be000409580d10ff2060c050803913d6474201cc10906921fd2000c58f03c6152412885ad0b6609bc1278191190200fc000801b8026030c0598bc30212371400d83491cf5006e0f1801303ce0d0400d8149152d006e12a8f730daa2b645c98a388003078c00980c3000203cc00380130436056a000cf1301663d44000808f0cee19e438083b100ca34b468889351a850056024801305d202a401c81e302f6015c2d6839b072a11dc1d085670ac616cc16d80150032006c18b80c501c6032c09f811d186e326c05881df04de320477140cb80260ba418b85b30152031407186290ac616b40f180cb021a0df422485dd02a904360f182510026030c087823d026a2d345588dc91b621d42065c1e300260ba405480c501c613242dd80b106b6067c127826e80af05d4065817b0072078c061805704de160c02489af22d603bc1288013023204d4635810d1ec246ac77c925119d504d60098b4902ae074208cc0c502ea032c01c81e3009205ec4d7916b0186015c077826f04a2004c17480a903ce07245a48e7103a217c408c823d047238cc1a7834909c233ac53a839d0a65046600982e9015200e40f1805704de01240bd916b018a07240ba80210b7614dc08c8135026e0e8a08cc11f02320e3c3c6845d08a6232c9288158839304340e94175819600e40f1805704de004c17480a90f1204340e4817503a714dc0ef8c52839308b4065c03903c601240bd89af22d6015c07782510026079c06588a71562072402881251e123c04109839d1bf1032e01c81e3009205ec4d7916b0186015c077826f04a2004c17480a9169a08f411b80c50b7649440658a5f0d6200f409a84268197030c0f38d0900fa38b202bc039018605ec02482690196074c02b8b4c83a700e406181e7114e01240bd80cb054a004c101858f03c6094440381c900a204940078f051a9a3c241ce849d0f4e09241c88ef68393281483f89e481970a9401c81e304a2004c0658b4903a20a8c0abc0131ce217c40f39185091a074c20180971271032e13e817b007209a406180490026160415180cb243613248d58f1b1df233aa065c2a304fa05ec01c8269009226bc061801305d2055c0e483911df2032a0e4d26b1c1e0d4c81781c884fb0a8c116c03904a2078c00980c302f601243c48e53057616041d281e7114e26bc13e828907660e44116428982ae0ba41a9902f115610744a7819709c2003a13ec581074a13248d5822d8586003c09291da83a7004c0f384e118da24e20bdc03903c60124061817b036309dc157859482f700e40f1822304ed049645384e11eca1ddc4f741098ffe326c52340cb99d6015e0ef85788073030c02480130072015c8e080e5016f077c12640578072030c024801305d2078c0e985bf0c2e3eec1cd839508ee0e842b3855d0ac60b6c00a801700ae33940ef92510356308422b8ce3067d015e3c480511ec2) (ReplayFast.packedGroup 6 0x128415a860d0c161dbc2d142b58c62146c3ad87590ee21d9c16641639a6e330c1a38d4c807316146cc8d771b2a058c6ce400f801e331465f83431991003e15a8039001d0596330805902ca0d1477842ff811a050217cc1e715e10bde7dc83aa85a30ffc04682d11f2109ee250827b22c618345044141813e0502178c2f7060e0bc408442f78ac6191420b8fd1009216e2179c60d17a90bc615285250ac6191422a85be809701840cb4047808e012a175c9ab030903ee1fc80fa818705a4061403f89a200fa173c16f11d903ae31280ea801b053c00640539b963562017c05100a50026017800885cb149c17942e382b6018445542e189c223e216fce63113506960d281a085bb162c615880a85b33ae46878f0d0b363bfa097c12f05a3051458e42cd87023f02163c53d0bba05f2161c2f91aa10aee27082711f4e3b4a159c1d903410abe66d86671bc5097612790370582467c36e868704b90a9e3308d551dbe0c2c088c6611e0903164f88159129a271c0b4829305320a944ee89e3022227f2000c001018903a629c80e8853714e46d140a580020292014c0010051072e00081ca833700040cd428b8a721f82144c001091d0a1600084e485070004300427d800210ca12ec0010f85095629c87d0849f00045f5424980021552123c00104b908b600087d8844f000433a421b8002235a10bc0011415084600087b283fb14e427541e9800218aa0f3c539190d078e0008c3e83bf14e493341d38a720cda0e8c5391fb9046e29c811a839f14e425c41c98002466a0d8c00122c1068600081e882ff00040bf41978002210a0cac00110610616000884a830700044264181800220ca0bec53908c505ee000885282eb00044364173800220ea0b0c00110b1056e000884682b300044274157800221720a5c00110a90526000882c82870004417413f8002210209bc001108904d60008848826700044154131800220d2095c00110bd04960008370823f0004430411d800220fa08cc00110b502a610980a8821f012467240e58ff20d245f940cd842a1512048c2150a8a024205bc64b02023eec0f0830080eb40b40d3404d809a0794476404d819a241c0868363057e0004083848f00ea094444182c10dba1a1c07280b70099039674080e4821b000441b4107819a041a03ac0cd00ea041e836890680eb033403a890681cb1e3c55540d18cc23afa05bc0c3120101d61b18075057e163c5498001091e448436e8687005a0bac0f0818b106e034405b808d009901d603a8001020e0394432410780ea033408380e515a1041e08390b51215041e0b780cd057e041c5498ad106c60b64086410780ea0396325926880eb0afc2c18a930b1a185400082f100ea242c486802d1d4e123c0c591210dba20dc0a9810680eb0afc2c18a930b061634178841b00ea189430e8615005a062c44d84170dc63f440a1807703c2091c4f581fd02da1ec411340cd885e0474848811f023203942c6810f023e046415480cc823f043c08f85251039047e08782bf023e0494066c1730c86047416286dd0e5e42443bb810f085e0394066848b03420ffc5574125854e09da08fc11d212210bc2c680e4823b0afc1288a9302331494706410f921a10bc15f810f152617c40b09090821f0afc3258583021e09443d0852521b1043e48687770be20fcc557890d0be210bc15f907b125904364c68ab501862af205bc0b701710426000837481f705ac32e8131068e0b8a079c00106dd03be0f285210a4e038e4ca89c31f76189a068c63d192e1f6c04e8a328197125c128859f020222a2063c47701790316426903710a9030e046906e817f023414d40b7813a027c51940b388d61a32054c471049102860e78066811f11c40be4079a2860854119406d81f637da032c167040a0a141274057932a01b2021c0d312f500fe0588a6880431664454401ba30e2aa200ac1f7000d004e270800680172d0c7014001807e0084021800b0002005418883610092004c0f3805718d629244958e6f03c604ec03282510be2006a032c1e3002603c40ef850b17ae473c0fb8a6680af030c0f182750eda15640c6403f809200540008043004216fc0f1825106c2030c01f8e33032216fc12881df019216e431780571be2019428c87570d7223c461488ae80cb37c427a88f080af019402b800680cb004c0328079239e05cc49e407989ea13dc51f406583ce250202bc01303ce17c449c801b8026006c812403f8026227444c80510eee2292010c001009200842df916b135e00fa010c0571152008402b88a90086002c00a83610026079c524892b0552078c8c2813b00ca473c0ef850a80cb238c53381af07fe1f5202bc0430016000400a83110092004c0f3858f214a1c0c2a38c6b0d9e24ac250863903c6145c09d8277054e1d8c8c291228087005418883610026079c02b804300ca3cd445488a7113a0b5c16a805100f2023c3f68a0d13b20cdc2bb8a1506f60a5c4f0408f913a01440f1876d23a101e60f3804080cb010c02b800b00261b3a02bc01506220124061800700ae01949358079069e0d241c88cea80f30054188805700ca49ac1b081811c22115c16b838706723d8a032c02100af001c005801506c2004c0f380431256138473782a903c6461409d8f5f194624ec49084f50f35010e0f18001009216fc8b589af007e)))) (q (q (q (ReplayFast.packedGroup 6 0x136c27187370e32004434f40739bfa048c6e440578002140400e864b0c4e14941a9800509a6077c4d7403f824602fc76d402f805e34bc6aa8cdd069202fc1cd83911a8a029a017c30919aa34c41a4812307360e440538fb51a51008e187830b01b2040200ec00106ae0d4c29281e506c60d7c7f0827504ee01348c1801d11522d3411f852701620a8c0f4401d83ca0d8c128801d00464244012c13100c22262011c8a500c204fa00ec1e506c609441af8fe11a96129445290911131005e102817e80031494003801d002e00bc0f28dcb03c2008c15282a30642149c1b3817f00022f8c0068183019200fc1828226803b1494003801700460a9415181e50642015c0e283ef002e079401182a3051200bc6e581e1054a0944101832106ce0b9420e80c905aa0b5c1a78e3319522d3404481d3004a00747d04025851223c43bb899f043e05d200ec25120b6064c37f86f70dbe1c9c16088fd0276411c1348a7a802f00bc1748651002e170c00e843b0049007601780230446149417480170b8601cc17e81e103060c8412881e50546001c6e58be300a202ec6b482eb0436078c36e86fd20b601ec4a840178a4a00bc01182a303c2001c17486511b960854026857b002e08cc0408be30179005e06484d1067a005c00e826705b502f602880a51ad1020601781e105d207145ab843b05ca0904040816708a206c416d407b80a212fc0bd402f805e149403d80bd0636339205ec525005e01ec1b381e100460a9415181e500560c840c8818306363cd40b68b7d016e0efc108813b1cde444c0468593133d01ee01182a505460794015802f0642015e1b3800180a20004077895713d207cc506402f83ca3f842928023064200ac044802f032201ec2c78057009a07841518293054a042c08a80d7017a12940d341158b1e085c0d7832d00c2023420188971131042e0158033042e06bc04680b480af015c017407b805e00ac7f08525004602dc45481e1054605b45be824d0af2062c026808d033500be0158fe10a4a339402882e900460a8c017839b0b7e22a405282dc805f09f40a6802f0b7e0b64454402f948a0e5400b8682804714940178fe1004600ac085807b022a013203dc023021600bc7f0802b03c215e4672805100f504560e380bc805f00bc02d80230076042e292810a81df40dc4a5811513dd00be292802301de00ba02bc1e1030500be29280570c3a1854011803306ce00bc0f081e50056022401680d7024e33946218183048a177c1558ae302b207ec1ca82cd04c2019a093c0510296086c04681b481af14446bf831f1b11015e01781e50a4e0b94334803f038a0f7c411402f8a4a3e4c011869b00ae00ac672802f01de014434d807b806601ec05d402f8d363394015805106ce07940f08295000203bc016869b006633940158051138a00bc91385bf1132160c879839b074209741668a8c805f1b3c01784b508260e1c16a829a80af008c02b81e11cc20a540c1818701ae0d9c08580b7059d042e01180ee81af078406b82e880af008c190805706ce078406bc1791f26310c3be8e4101ad015e015869b032202dc5be81e503c20aa408580571cde0efc09d8f7f1529008e0f2827704de192c2c1866909a20cf400b8023024e03fc1c581cf0742359a0d4c899115622740288736824f079413b864b04de160c268833d004619a417381a90c4e1f9472e8127038a0c0c15541a983ca09dc325826f0b06134427f81df0a3e06a2040c33d14d200740118081151e059a182c08102cd0b9e0f281e101920b9c268864b04ed0b9e0f0833d003a06ac23c901f001a060c11b808114d2059c62185df0796032473081e5060a064412883211b963cf42c7864b0fca13b415581c507be05e409c82e9060e0b9c53788c30eee0c5e46a83fd000d0b9e288800703323d446fe8a8d00d6119c25387410e921c0435491270d56350a0ccc05105ce0d240058199037e45e2173c059037e298c1038cb480db3714028834900da081c6bb41a983ca09dc137864b1acd00be028802f0eee1f1a0d3c2eb22262544046817a830706a459c81a682b307145ab852702fe1daa0a5c1830eee052a05dc32102b2079417391e313c607841b189b913e6416c37f86df0581026e04d80ba861b192c1348b7086030c3c00742799abe148c6fc420987de03943fc83451d45071e01d830f005906661038a6282470c3c1848d2c8227232408988f0821f18a439441018616022476f40eb8736059205fcd5106163bfa05ecd2300f7071c0164075817e072201dcdcb006734940918cbb19ea01ec01981cd017a31c2019ccf50246082409180491a4600ec0878cbb01d643bc13c80751e2e1a9c351867f1ef200ca075c123197602f635a8f3f0cfe1d2c019c0330736348203ac4770092081c68380bd0a8201d4075810108fe0682091ccf5007601246728d270246019c38c86a31ef21a7c380833119763e8488f81cd1a4243ac1c88d191a3a445c01641239a4e0e741cb8d21005a347429780491976348c2cb819919e900ee65d80491a4633d423780350b521a7c35386a30d423d0c33f8f790cb600cc690839b1a4e00ec0168d1b0b2e32ac09183111a3100ce2668349075e00cc1048d268077022468c85a90d42196c2378d27007600b2019c12d006643c2166c34901ca0e84044839500ce2e7c74b42b58c62) (ReplayFast.packedGroup 6 0xea05bc0af00d5012e05680a48003000402540b380020aca058c001034902a600086bc814f0004484407d800201f2052c001114d011e000804681470004530404180020102048c0010509022600082b8810f0004116408180020b2a03dc001122d01e60008d0a80e700040ce406d80022a92035c001034101a6000819680af00044b6404f800222ea026c00114e100fe000893e806f00040ab4035800225f2018c00111a100be0008a9e8057000453c4027800223e2011c00101e500860008a6a803f0004084401d80020b8447e401780020492008c03f230100162b181f8800733c471a4001800600141018251003e0d9c00e800105460312000c01d000a005c00f83670a4a0d8c6e5858f000e080c00880010a22159c4cb80a3054e0bb401a8f25016500760028003002e14946e580070ace26bc00e81e10619007e00280170ace007c00b8525000a07840018dcb000e26bc186801c803f005c00f852106be149400282a503c2000c136824f0c96001c1288001004216e445588990ade15f42bf86370be20b540be82c51172283407686d509f605dc4f04021802e159c002401f8006001400b8dcb04da001c008852504a2007c00080050006005c13482e9009e372c00e8006803f1e24114801f0629005e002800303ca078413a8017042a17aa00bc011002e1944753800303ca09d46e581e1000e149401090eb06ce062c026819b011a0bb2010c0171b96001c008801d06ce0b7a00ec52500022f8c719834f07220e741cd8661068e041469a8fb519ad005e00181e503c2001c0088251002e04ec10883bf003a064440f8f83011a2a747af401d800e000400181e51b9614940028011002e1b3c10881e1077e027409d8251054a38cc7378661037e305a00bc00303ca09d40028c6b1cc201e2002c1e503c2000c13782770b06192c00b842b0a4a359c2c78dcb00020e847898021060e0e6c0ef84790622001411b800702ca00743dc4021800609bc13b864b0a4a359c6e5804d000e007e1cd80110a4a00040104017800609dc32580110a4a09bc6b385631b96000462982ab002e007c7388b490736041c010c30101d5007e00182770c9614941378d670ac63a9c1554017800609dc325852504de359c1cd800304ee192c292826f1ace158c15580171b96152412881df09fa043c2e281a9003e06ac5f18006803f000c13b864b0a4a09bc6b385490ac60aac1b38251002e0e840ef84fd021e17140d4831100020e5474483070b1e372c00f82a1000e059401081bf05860072010c00304ee192c292826f1ace158c1d08dcb0332291a00ec0010a4a0594789851108d606fc2538a630e921aa40c78199040e0aba00bc00304ee192c292826f1ace158c1ca800108ae13fc1cd8e890e7d004600182c90022001c292800104ee09d46e581f1079e080c10a822b0222058c13c87cb0d861a7c35f820b1aee01ac742401183ca001c29280010222000c00b8fe102c606fc008825104520bc473988a50be2226200bc0070a4a0004088846b0b1e1444183831b02c600c40df914f03d900461b381e51fc2001c29280010222058c0df801100a2005a008c001000e3f840b185250222000c0df83630b1e14441ce839b04f2462c6b589970f96080c05980a908f60e44765400d80c2352a001c02b1b9600040018033009200341ce839b005a019c01b806901a1003610480e51d75000e00684970002000c32585c10c2e16fc7dd857f0a7611dc2ec40038022000c00681c100a20d9c454859d0b3e22940a484310e661b7c0f29205113100460018001009200340e0808700a200441cd80179dce36741a38f0080231f2c2df8020801b01246e5800101d61984302818c800700046e580490c0a000c31286151a76058c0f2859f115216fc2b380e2800700046e580490c0a00046e580491a76032c0b140018092000c000835f1fc20d8c00681e5002200ac0118033002e33941a9801d18961e2200ec6cd115231ac1e1825a802f0784000835f0006003473080b706c6460c2bc40118002000c1af81e506c600ac008805123c601345498b9513ad0046000835f00063f8467281e1009a15e2006c00106be00441b1801703ca003452d40118022000c1cd802d0b7e079407e401780020d7c0018fe116f90046001802b00020d7c1b18fe103ca2df452d8353014a02d2006c001000600ac1af8fe116fa01441a99180800700041af8fe106961444292801d0b1e0d4c00682030006005c05a8567011e063c053869f1e82085440786f3088e14bc0178391002238b48c08349004d0046292800106be3f8400e8353002e0d2c00680030ace023c101818f0d3e3d0410a858f014e0d8c0088581101e02d437984470a5e00bc1c881e104d215e40038be30f1100be2a18e6505de343200bc0010a4a0d8c1af8251003a00341368017100e07847f08b4d0192004200bc01d001a09b4000836304a20d7c152890d00221604738892d0be2241a008c01d0a4a003432582230b710036292801d0c9609cc006839b1acd003600e864b0a4a000428082730b0602c431385c506be0134115800703ca07841ab835306c63f8402b800d0122059c00b817f0552004403980b500da008c0174073800214941a9836306be3f840148a4714c60f2c1ef81f519820d2407b401184a201cc01488c303aa336c6a98a630586)) (q (ReplayFast.packedGroup 6 0x14344028970804b006c47b400d804e006c44c88fb0942003447b801311e22d840128006801b006c47b8007003623ec0368027113212841278013004a3e8c29a9045001a22ba012c3ff07fa220415488fc801b004c0068007003623ec036802711321284127801d004a47ac17a8fd504ea1f9c154832111020ffc01c808d202a05146c3860b07a6464a012c01d004e136426f87bb0026006c47d806d11321284127813b11e608d4611804d0b4215d4395872d09e60aa40d7870d0d0a0ffc01c87f3011a01140a3809900be0bdc097400d804e006c7f089030112048444c8025025600345434025803623dc00d806d049e3f844818089024210dc611872b0c1a1dc42d38a93004a352a00dc03100360094476403589c20302018c8990036009c0188034806f01ac05980b10efe0b1c0aa4035801e001c02488ed094600746aa40319fc2006e003835d004e003c47e805b11ea003c02d803100360aec44c401b9552006c5508a990c660802018c35d216a016c0078063006a023401b811f02c200c408c4035806a25fc4bc803112f5018e00790b500c604d401a897f12f20a240a04063a16a003c1448013004e23f417f88f080b7009c02d8289001e004c47e8881011a05041ae88f080b7103c118861318ae42cc47d800f054623f444c800f003a00842a78b0104ee0e54761403180620f8202ac051000d0136124889904f623ea025c2c9007500462c78010806310fc3b040299286003c49d40138026056c014829f026100a60a4801302b6001c014813f006204cc04a82a50041004e0348007005204fc0188133048e004c80e811c8053003c0ad8029003204dc003806909c2004c08e80310266403c13881730f020d743ae90c3021900a60038013023a00c409980fb0261004e034804d02b6012c0a18031026600a40108299002500a60188133009a056c02a813f00d2012c0a181490052004e09880131fa500a60348019026e098c02d802880ab01340ad80310266015402b828f0301015e34a8299004101560188133204604c2026c04d000d012e003804b02b60136007813f006204cc069829f02620a940e48f96809700c40998069000e138420181dd02620a2404b403180d200c414e824f0552056c09f82950302173403f80068063317c018800f02b60a8c0108069026242d409b8013096100c6007815b00d217340c08291000e138415190b5039204c43059024805b029400384bf09c21e0c0c4402b81861a2463340298a9e0ad2010c031000e00b4025802b0042230c1ae8029032a413402681dd145101360ca802d011a00a40b48140805b012c015802111862f2c20586531d4e0d7400c88d3005218c40ca888512ce25a427084f500e2172c19185130b2e1bec2c88c8f02bd00ae02580211186468c01589c9005600a401088c3032a012c0ee89b318be41344a3402b8096003c01480211186006446981950942048401580a314b229741fb8f0b0832258c0ee8a248057065402580211186006409088d3094200a40308fe1005a355427080f48053012c01088c30ca63a9c025800f12de06540b4804b0042230c00c88d3001e00ac0ee89d3145a027407387610d0e02e40468a6c8043012c00788d5004200a40ca887d06ee001a010c029032a012c007802b00ae340c36e8153004100a6014804b06ba012c00788d500aa01d40268a6509c2018a03ac05511a618dc0948029060e06540b7809f006213d43d192050f36138436e86870dfa024a02ac04b21660fbc03a8031032a05bc15f809700aa13841d64075832a05bc02682b114c9018e0ca804d02de0afc46981131cfa12844e54055832a0af40034029912600c40ca804b001e05bc0148079172e01f473e4029832a012c00780550f561b6c3ae8029044a001c046807500c625ba03ad0b50095018e0ca837709c246e44b1405584a2012c15f805504b1016e1f78bca80970654025806b053e235402d804b1159016e14e8063013a00c427b88cf0c7e251c02d86bb0ec21dcc7a583f10a3606e40db896111a609ac01d4063919e05c4018863f21164114449405b8062233c397805b1fbd012e0ee804a80b70a7c3ff404b80b60fbc4678075009604a41fa87ff01a60bc417c8a5c809701d402d83ef00c60bc4025407580c60aa446188cf132a21f47cb800680c7233c18b805b919e07747c088c280970aa417c8962808b017404d4039811a07ba016c01f001e073403e806b1fc600a409080791aa9006600c8e37009216fa00cc26d192209ac02a4011894a012a007c0630ad6158c8278995000e018c2b1904f0ad609dc031800f082e10bc02d802d00660e84188839500ce0ab416680451b05003e05b829f00c615a42af85630ad6105c324841b148a0e5487e843d0032053414b81ff1476001c144800f13f623b4441810d120a0fe410f400f872a0124011834b00220d4c075800f038e0c3c03a8038802302d400880750692071c75f40b7882e2f2c40c8063882e018c024800480c7105c324843d02a2053c05d835d0bfe17442e9829f054a0a5c5d08fd115c6106c05b8f3d00c602f41dc82fb233206b205ec19f06b60cfc35980f90745018e227815d0926018c359835a8177105c32485ff0ba2174c14f82a515c6008c19c81e700920c4416a828b04aa3cf40588f190176039400340bb81e219cc469405b80b6) (ReplayFast.packedGroup 5 0x45ac15b40038052009413782370092372c0168003002500b6014802504de08dc0108049042600b40094029804a0084024801d007a01ac01481d901ba02ac07080ff01b604e412140399b963414667861f19f500d66e581bd037634047d08d54804b08541018049053201ac0e680250076004c017cdcb02da06fc75f8fa11c85009614c800d05460a94149821d042a01240f585bf00260994012402d9b9600bc0df8ccc8053372c672801280330f646ad4015838647b40f14013802a004c452800d00aa40da009c013002b077400a4013801a003c009816f11560294020800700a2025a00ac29f014a00a4452802d003213dc00a88aa8053001c0098653001e006405288ab209a3a9c43c4019803200a2015c4e102d609fa00cc06b053e22fc003806b0056013c00c88b9005a00d2015c02b117900d60fb860b00fd00ae003801300d6013c250802b1172094c14f88be805700d401388b100560d7445a402b809e004c035802b053a21ea01ac06b00620084131804a80630a64035402f9b6a06cc66e402d82e2004a014c06b005226fc0168c5f128900b601489bf005a003400c818502d204a400789c1014a26ec1758141137a00041ae89b8805b06140528029137e003c4e08377137500a6035829f13820a744a28057051e26d2012c8fb111a250c1b588ea80233d3c1024001802600940168011060e04840138001015a0a64014800d001e0b8c01880fd005d00c600780411d7d00a60068027000202b40078251002605bc0208e7c8023004414c802c80230044012800d060e10bc0238013005200fc0b78007006a138444680fd1cf900460168203060e3f8409080111aaa00c403581cd23b100c61838fe100620b240194031805a00c4012402f805e06ba018c013001e0a6400680fd065a01cc0d78265005f0ddc44e402d805a0c1c7f080311e7a00ca016c031004200940078001004e02b4454802d001a004c171816f0a9e00ba016c021004a194c01388a9001e004c1718bcb1d4e0fbc0168878806300841838fe1004a003c0908251132a095c0ee8047051e1f8c0188001004e0b8c45488911142153c6194031841e08346ab839f19b900be1798218804f0184009400180020292012c307003d007606f80a080370c647838f051bee01ac0e68d9f1caa084c7d0400d801a0094003801302e200bc1fe8027003a006a017c00d11f9006e0fb860b1f850036009800d0552009400d803101a600ba018c0430c7e0b44003401b801a0aa4012801b1132461415282970042009c178863f006225d40458006806318fc17c81e707de001c7ef8727208a1b2c37b8323011625cc4af89792106))) (q (q (ReplayFast.packedGroup 4 0x9bc24b806b001a0944001802f001e0aac01181910efe00540fe8027050600ae053890d0056220a011c0af0ef607f4011402f8b6e16bc10182c904de01ac0e5801709d2075c059877f0882079c05440058406007c164806b000600f41d081f104de0e7406d89af22d6160c002828d03a2004411e81da803f01241018013005e11dc164826f079e158c2d985ad006e007c1cd90b2803f004c1648203005e11dc13783cf0ac616cc2d6803700d6000c00f803b002f02bc00b403b872a11dc16481d7016602c40d1823d0a7605f416b84d1023602140744037859201ac00182ab006e1dec7d582c68067372c01940359c7639641058dbe806732a47198cb3069d00be0018dcb0a6500b66e5816d006a00bc01940299b9606f40df8032804f009c00940258006372c0298d5519be34545f78d4c803b000c6e58ccb196a32e45f78cc28033000c02480188013000c06a8d6e8007009400180090092031c23f828f21e50026001802500420b2400e829d00dd000e001854108ee01ac08b81cd001a00946e583a11e260e540108049018e0e6c014801302da097c4f5803b00ce04b40df802700123afc7218eab00ba0b4c0678280805301dc31480cd050e076c18982aa800700a4012804900d609bc11d8239046e000c01e80dd073a02ac3498ba100ca) (ReplayFast.packedGroup 3 0x6164806b039a00140008013004208846e58f130446023c0c7869f1e7e170c11586a50eaa1afc00581bf003a003c01283911f4200e2005cdcb1e26000c02c80351966002c7478f9f1e1d000600982c900d6073400280210442372c7898223011e063c34f8f3f0066170c11f800105460a240ec81d70322094400681e30db21ab4152801500222ad4141822f014d005604081e90106021a008c6dd0d0e0d744878011037e1e3c0484011801a1fc403d400f9b9606fc00e802519660d2467f40058406000c164806b003e00140f8826f0b5e16dc007813d00223fcc11e8016801f001400f801303e216dc2d782030592)) (q (ReplayFast.packedGroup 2 0xc40e6802d00250006024800500420a8c164806b002607341108dcb1e26088c047818f0d3e3cfc01981910d4a1d5435387150d7e094400681e30db21ab415280010006001c013802b004e06fc2c78033032200340f186d90d8e002c00d81030791000e0018dcb004a092c0e1801d1f4234146798bef199d) (ReplayFast.packedGroup 0 0x1240098001000600a400483a10031000e02480010042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26377 : (runProg 6 (evenMask 217) (s26377,get4 s26377 0) p26377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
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
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h18 h76 h84 h86 h88 h94 h98 h102 h104 h106 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s26377 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4454,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1287,(R (R Z5279 u84 84) u102 102),Z1287,Z1287⟩,⟨Z2364,(R (R Z6330 u85 85) u108 108),Z2364,Z2364⟩,⟨(R u63 Z3232 63),Z7169,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4910 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1470 u30 30),(R Z5675 u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2610 49),Z6672,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3380,(R Z7623 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z5013 u12 12) u76 76),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1814 u97 97),Z5834,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u127 Z2840 127),(R Z6790 u85 85),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3697,(R (R Z7844 u108 108) u118 118),Z3697,Z3697⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5148 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2105 u42 42),(R Z6088 u70 70),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3050 127),(R Z6974 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4698,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u94 Z1326 94),(R Z5312 u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6458,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3255 127),Z7342,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z4931 u12 12) u76 76) u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u94 Z1542 94),Z5745,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2665,(R Z6695 u118 118),Z2665,Z2665⟩,⟨Z3489,Z7663,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5032 u12 12) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1871,(R Z5955 u70 70),Z1871,Z1871⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6825,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3747⟩,⟨⟨(R Z941 u17 17),Z5178,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u106 (R u98 Z2182 98) 106),Z6122,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨Z3092,(R (R (R Z7029 u70 70) u108 108) u118 118),Z3092,Z3092⟩,Z4026⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4747 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1377,Z5498,Z1377,Z1377⟩,⟨(R u49 Z2510 49),(R Z6583 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3273 63),(R (R Z7429 u85 85) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4966 u12 12) u76 76),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5775,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R Z2696 u84 84),(R Z6725 u70 70),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3559,Z7686,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5055 u12 12) u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1923 u97 97),Z6007,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2947 113),(R Z6869 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3793⟩,⟨⟨Z990,(R Z5221 u84 84),Z990,Z990⟩,⟨Z2250,Z6159,Z2250,Z2250⟩,⟨(R Z3122 u108 108),(R Z7081 u85 85),(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R (R (R Z4087 u12 12) u76 76) u102 102)⟩⟩,⟨⟨⟨Z160,Z4858,Z160,Z160⟩,⟨Z1407,Z5548,Z1407,Z1407⟩,⟨(R u113 Z2538 113),Z6619,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,Z7575,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4990 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1771,(R Z5804 u102 102),Z1771,Z1771⟩,⟨Z2767,Z6747,Z2767,Z2767⟩,⟨Z3620,Z7795,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z752 79),Z5102,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2063 104),(R Z6032 u70 70),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3002,(R Z6898 u70 70),Z3002,Z3002⟩,Z3831⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z5254 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2339,(R Z6274 u108 108),Z2339,Z2339⟩,⟨Z3175,(R Z7116 u118 118),Z3175,Z3175⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4514,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u18 Z1297 18),(R (R Z5283 u84 84) u102 102),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R Z2371 u42 42),(R Z6346 u85 85),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3237 63),(R Z7294 u85 85),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z256,(R (R Z4916 u12 12) u76 76),Z256,Z256⟩,⟨(R u94 Z1483 94),Z5716,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2624 113),(R Z6678 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3399,Z7627,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5018 u12 12) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1826,Z5856,Z1826,Z1826⟩,⟨(R u127 Z2849 127),Z6809,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3704,(R (R Z7848 u108 108) u118 118),Z3704,Z3704⟩⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u22 22),Z5153,(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨(R u106 Z2112 106),(R Z6092 u70 70),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3061 127),(R Z6979 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3881⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4726,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1338 u82 82),Z5423,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6476 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3259 127),Z7374,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4935 u12 12) u76 76) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5752,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2669,(R Z6704 u118 118),Z2669,Z2669⟩,⟨Z3496,Z7674,Z3496,Z3496⟩⟩,⟨⟨Z671,(R (R Z5043 u12 12) u76 76),Z671,Z671⟩,⟨Z1892,Z5960,Z1892,Z1892⟩,⟨Z2912,Z6850,Z2912,Z2912⟩,Z3759⟩,⟨⟨(R Z965 u84 84),Z5183,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2197,Z6135,Z2197,Z2197⟩,⟨Z3097,(R Z7035 u70 70),Z3097,Z3097⟩,Z4042⟩⟩,⟨⟨⟨Z113,Z4757,Z113,Z113⟩,⟨Z1389,Z5510,Z1389,Z1389⟩,⟨(R u49 Z2516 49),Z6591,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3293 127),(R Z7462 u85 85),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4971 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5779,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2700,(R (R Z6729 u70 70) u118 118),Z2700,Z2700⟩,⟨Z3585,Z7773,Z3585,Z3585⟩⟩,⟨⟨(R u15 Z739 15),(R Z5060 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1944,(R Z6012 u108 108),Z1944,Z1944⟩,⟨Z2965,(R Z6874 u108 108),Z2965,Z2965⟩,Z3800⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R (R Z5226 u84 84) u102 102),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R (R Z2266 u12 12) u42 42),Z6168,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u63 Z3126 63),Z7101,(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R (R Z4110 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4873 u102 102),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1424,(R Z5555 u102 102),Z1424,Z1424⟩,⟨(R u49 Z2543 49),Z6627,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3345,Z7601,Z3345,Z3345⟩⟩,⟨⟨Z455,(R (R Z4998 u12 12) u76 76),Z455,Z455⟩,⟨Z1785,(R Z5809 u102 102),Z1785,Z1785⟩,⟨(R Z2777 u22 22),(R Z6774 u108 108),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3649,(R Z7809 u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z760 15),Z5110,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2074 104),(R Z6066 u70 70),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u106 Z3008 106),(R Z6923 u70 70),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3848⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z5264 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2344,Z6282,Z2344,Z2344⟩,⟨Z3194,(R Z7147 u108 108),Z3194,Z3194⟩,(R (R Z4218 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4550,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1304,(R Z5301 u84 84),Z1304,Z1304⟩,⟨(R u106 Z2380 106),Z6426,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3247 63),Z7328,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4922 u12 12) u76 76) u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u94 Z1529 94),(R Z5721 u102 102),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2635 113),(R (R Z6682 u108 108) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3420,Z7631,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5023 u12 12) u76 76) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u104 (R u98 Z1845 98) 104),Z5863,(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,⟨Z2859,Z6814,Z2859,Z2859⟩,Z3727⟩,⟨⟨Z917,(R Z5157 u102 102),Z917,Z917⟩,⟨(R u106 (R u98 Z2167 98) 106),(R Z6099 u70 70),(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨Z3073,(R Z7005 u70 70),Z3073,Z3073⟩,Z3886⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4737 u12 12) u76 76),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1356,(R Z5464 u102 102),Z1356,Z1356⟩,⟨(R Z2475 u40 40),Z6484,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3265 63),Z7394,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z349,(R (R Z4956 u12 12) u76 76),Z349,Z349⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5757 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2673,(R Z6711 u118 118),Z2673,Z2673⟩,⟨Z3521,(R Z7678 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z5047 u12 12) u76 76),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1897,Z5978,Z1897,Z1897⟩,⟨(R u49 Z2921 49),(R Z6854 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3763⟩,⟨⟨(R u18 Z972 18),Z5192,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2230,Z6146,Z2230,Z2230⟩,⟨Z3108,Z7060,Z3108,Z3108⟩,(R (R Z4062 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4775 u84 84) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1394,Z5537,Z1394,Z1394⟩,⟨(R u113 Z2526 113),Z6599,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3298 127),(R Z7467 u85 85),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4976 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5784,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),Z6735,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3594,(R Z7785 u118 118),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z744 79),(R Z5065 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2002 u40 40),(R Z6023 u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2986 u42 42),Z6878,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3816⟩,⟨⟨Z1142,(R Z5232 u84 84),Z1142,Z1142⟩,⟨Z2318,Z6244,Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R Z7105 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4890,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1442 u84 84),Z5563,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6656 u108 108),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3355,(R Z7607 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R (R Z5004 u12 12) u76 76),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1789,(R Z5813 u102 102),Z1789,Z1789⟩,⟨(R u63 Z2808 63),Z6778,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3666,(R Z7815 u118 118),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z767 15),Z5116,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6072 u70 70),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u63 Z3019 63),(R Z6931 u70 70),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3860⟩,⟨⟨Z1247,(R (R Z5268 u84 84) u102 102),Z1247,Z1247⟩,⟨Z2350,Z6291,Z2350,Z2350⟩,⟨(R Z3201 u30 30),Z7159,(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R Z4250 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4630,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1318,(R Z5307 u84 84),Z1318,Z1318⟩,⟨(R u106 Z2387 106),Z6440,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3251 127),(R Z7338 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R (R Z4926 u12 12) u76 76) u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5730,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨Z2652,(R Z6687 u108 108),Z2652,Z2652⟩,⟨Z3460,Z7657,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5027 u12 12) u76 76) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u104 (R u98 Z1856 98) 104),Z5871,(R u104 (R u98 Z1856 98) 104),(R u104 (R u98 Z1856 98) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6820,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3739⟩,⟨⟨Z934,(R Z5162 u102 102),Z934,Z934⟩,⟨(R u106 Z2172 106),(R Z6111 u85 85),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3086,(R (R Z7022 u70 70) u108 108),Z3086,Z3086⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4742 u12 12) u76 76) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1370,(R Z5477 u102 102),Z1370,Z1370⟩,⟨(R u104 Z2494 104),Z6578,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3269 63),(R Z7415 u85 85),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4962 u12 12) u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5764,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2684,(R Z6718 u70 70),Z2684,Z2684⟩,⟨Z3536,Z7682,Z3536,Z3536⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z5051 u12 12) u76 76),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R Z1918 u97 97) u102 102),Z5996,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u49 Z2932 49),Z6859,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3769⟩,⟨⟨Z980,(R Z5212 u84 84),Z980,Z980⟩,⟨(R Z2240 u108 108),(R Z6151 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3118 u108 108),Z7067,(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R (R Z4078 u12 12) u76 76)⟩⟩,⟨⟨⟨Z139,Z4851,Z139,Z139⟩,⟨Z1399,(R Z5542 u102 102),Z1399,Z1399⟩,⟨(R u113 Z2531 113),(R Z6611 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R Z7487 u85 85),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4982 u12 12) u76 76) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u106 (R u98 Z1758 98) 106),(R Z5792 u102 102),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨Z2756,(R Z6743 u108 108),Z2756,Z2756⟩,⟨Z3616,(R Z7790 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z748 79),(R Z5070 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2009 104),Z6027,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2991 u42 42),(R Z6883 u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3827⟩,⟨⟨(R u88 Z1162 88),(R Z5243 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2329,Z6263,Z2329,Z2329⟩,⟨(R u127 Z3163 127),Z7112,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4150⟩⟩,⟨⟨⟨Z194,(R (R (R Z4904 u12 12) u76 76) u84 84),Z194,Z194⟩,⟨Z1447,Z5585,Z1447,Z1447⟩,⟨Z2594,Z6664,Z2594,Z2594⟩,⟨Z3373,(R Z7618 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z5009 u12 12) u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1808,Z5823,Z1808,Z1808⟩,⟨(R u63 Z2824 63),(R Z6785 u85 85),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3682,Z7837,Z3682,Z3682⟩⟩,⟨⟨(R u79 Z788 79),Z5140,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2095,(R (R Z6082 u70 70) u108 108),Z2095,Z2095⟩,⟨(R u63 Z3035 63),(R Z6967 u70 70),(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z3868⟩,⟨⟨Z1282,(R Z5274 u84 84),Z1282,Z1282⟩,⟨Z2357,(R Z6317 u85 85),Z2357,Z2357⟩,⟨(R u94 Z3216 94),(R (R Z7165 u108 108) u118 118),(R u94 Z3216 94),(R u94 Z3216 94)⟩,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4458,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1288,(R (R Z5280 u84 84) u102 102),Z1288,Z1288⟩,⟨Z2368,(R Z6335 u85 85),Z2368,Z2368⟩,⟨(R u63 Z3233 63),(R Z7170 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4911 u12 12) u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1471 u30 30),(R Z5708 u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2621 113),(R Z6674 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3392,(R Z7624 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5015 u12 12) u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1815 u97 97),Z5853,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u127 Z2841 127),(R (R Z6791 u85 85) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3699,(R Z7845 u108 108),Z3699,Z3699⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5149,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2107 u42 42),(R Z6089 u70 70),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3051 127),(R Z6976 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4710,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 Z1327 94),Z5418,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6460,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3256 127),(R Z7365 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4932 u12 12) u76 76) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 (R u86 Z1543 86) 94),Z5746,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨Z2666,(R Z6696 u118 118),Z2666,Z2666⟩,⟨Z3491,(R Z7665 u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5034 u12 12) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1873,Z5957,Z1873,Z1873⟩,⟨(R u88 Z2903 88),Z6826,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3749⟩,⟨⟨Z960,Z5179,Z960,Z960⟩,⟨(R (R u106 Z2185 106) u108 108),Z6123,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3093,(R (R Z7030 u70 70) u108 108),Z3093,Z3093⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4748 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1381,Z5503,Z1381,Z1381⟩,⟨(R u49 Z2511 49),(R Z6584 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3274 63),(R Z7431 u85 85),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4968 u12 12) u76 76),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5776,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R Z2697 u84 84),(R (R Z6726 u70 70) u108 108),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3560,(R Z7687 u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5056 u12 12) u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1932,Z6008,Z1932,Z1932⟩,⟨(R u113 Z2953 113),Z6870,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3794⟩,⟨⟨(R Z995 u24 24),(R Z5222 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2259,Z6160,Z2259,Z2259⟩,⟨(R Z3123 u108 108),Z7095,(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R (R Z4090 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4860,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1409,Z5550,Z1409,Z1409⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6620,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3325,(R Z7576 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4991 u12 12) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1772,(R Z5805 u102 102),Z1772,Z1772⟩,⟨Z2770,(R Z6764 u85 85),Z2770,Z2770⟩,⟨Z3642,(R Z7803 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z753 79),Z5105,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2064 104),(R Z6038 u70 70),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u106 Z3003 106),(R Z6900 u70 70),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3832⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R Z5258 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2341,(R Z6276 u108 108),Z2341,Z2341⟩,⟨Z3177,Z7141,Z3177,Z3177⟩,Z4187⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4522,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1298,(R (R Z5284 u84 84) u102 102),Z1298,Z1298⟩,⟨(R u106 Z2375 106),(R Z6348 u85 85),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3238 63),(R Z7299 u85 85),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z258,(R (R Z4917 u12 12) u76 76),Z258,Z258⟩,⟨Z1492,(R Z5717 u102 102),Z1492,Z1492⟩,⟨(R u113 Z2632 113),(R Z6679 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3412,(R Z7628 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5019 u12 12) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1827,Z5857,Z1827,Z1827⟩,⟨(R u127 Z2850 127),Z6810,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3706,(R Z7849 u118 118),Z3706,Z3706⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z5154,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R u106 Z2115 106),(R (R Z6095 u70 70) u118 118),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3062 127),(R (R Z6980 u70 70) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3882⟩⟩,⟨⟨⟨Z35,(R (R Z4733 u12 12) u76 76),Z35,Z35⟩,⟨Z1341,Z5427,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6480,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3260 127),Z7385,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4936 u12 12) u76 76) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 Z1549 94),(R Z5753 u102 102),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2670,Z6706,Z2670,Z2670⟩,⟨Z3498,Z7675,Z3498,Z3498⟩⟩,⟨⟨Z682,(R (R Z5044 u12 12) u76 76),Z682,Z682⟩,⟨Z1893,Z5966,Z1893,Z1893⟩,⟨(R u49 Z2914 49),(R Z6851 u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3760⟩,⟨⟨(R Z966 u84 84),Z5187,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2212,Z6136,Z2212,Z2212⟩,⟨Z3099,(R Z7053 u85 85),Z3099,Z3099⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4769 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1390,Z5532,Z1390,Z1390⟩,⟨(R u49 Z2518 49),Z6592,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),(R (R Z7463 u85 85) u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4973 u12 12) u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1645 94),Z5780,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2706 49),(R Z6730 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,(R Z7782 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z741 15),(R Z5062 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1977,Z6015,Z1977,Z1977⟩,⟨Z2966,(R Z6875 u108 108),Z2966,Z2966⟩,Z3810⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R Z5227 u84 84),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2295,(R Z6234 u85 85),Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R Z7102 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4114 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4874 u102 102),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1427,(R Z5556 u102 102),Z1427,Z1427⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6628,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3351,Z7602,Z3351,Z3351⟩⟩,⟨⟨Z459,(R (R Z5000 u12 12) u76 76),Z459,Z459⟩,⟨Z1786,(R Z5810 u102 102),Z1786,Z1786⟩,⟨(R Z2778 u22 22),Z6775,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3651,(R Z7811 u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z761 15),Z5111,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z6067 u70 70),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u106 Z3010 106),(R Z6928 u70 70),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3849⟩,⟨⟨Z1235,(R Z5265 u84 84),Z1235,Z1235⟩,⟨Z2345,(R Z6286 u118 118),Z2345,Z2345⟩,⟨Z3198,Z7148,Z3198,Z3198⟩,(R Z4222 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4574,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u18 Z1308 18),(R Z5302 u84 84),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u106 Z2381 106),Z6428,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3248 127),(R Z7330 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z272 u22 22),(R (R (R Z4923 u12 12) u76 76) u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z5722 u102 102),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u113 Z2636 113),(R (R Z6683 u108 108) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,(R Z7632 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5024 u12 12) u76 76) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u98 Z1847 98),Z5865,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2880 u40 40),Z6815,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3729⟩,⟨⟨Z922,(R Z5159 u102 102),Z922,Z922⟩,⟨(R u106 Z2168 106),(R Z6100 u70 70),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3079,(R Z7006 u70 70),Z3079,Z3079⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4739 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1364,Z5465,Z1364,Z1364⟩,⟨Z2477,Z6490,Z2477,Z2477⟩,⟨(R u63 Z3266 63),(R Z7395 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z353,(R (R (R Z4957 u12 12) u76 76) u102 102),Z353,Z353⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5758 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2678,(R Z6712 u118 118),Z2678,Z2678⟩,⟨Z3522,(R Z7679 u108 108),Z3522,Z3522⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z5048 u12 12) u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1911,Z5982,Z1911,Z1911⟩,⟨(R u49 Z2926 49),Z6855,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3764⟩,⟨⟨(R u18 Z973 18),(R Z5208 u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z2236 u108 108),Z6147,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3110,Z7062,Z3110,Z3110⟩,(R (R Z4066 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4776 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1395,Z5538,Z1395,Z1395⟩,⟨(R u113 Z2527 113),Z6600,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3300 127),(R Z7476 u85 85),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4977 u12 12) u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5785,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),Z6736,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,(R Z7787 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z745 79),(R Z5067 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z2004 104),(R Z6024 u118 118),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2988 u42 42),(R Z6879 u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3817⟩,⟨⟨(R Z1153 u24 24),(R Z5234 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2319,Z6246,Z2319,Z2319⟩,⟨(R u127 Z3152 127),Z7106,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4138⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4891,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1443 u76 76),Z5577,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2569 113),Z6659,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3357,Z7608,Z3357,Z3357⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R Z5006 u12 12) u76 76),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1791,(R Z5814 u102 102),Z1791,Z1791⟩,⟨(R u63 Z2811 63),(R Z6780 u85 85),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3668,Z7816,Z3668,Z3668⟩⟩,⟨⟨(R u15 Z768 15),Z5127,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2081 104),(R Z6078 u70 70),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u63 Z3023 63),(R (R Z6938 u70 70) u85 85),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3861⟩,⟨⟨Z1248,(R Z5269 u84 84),Z1248,Z1248⟩,⟨Z2351,Z6292,Z2351,Z2351⟩,⟨(R Z3203 u30 30),Z7162,(R Z3203 u30 30),(R Z3203 u30 30)⟩,(R Z4251 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4634,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u94 Z1320 94),(R Z5308 u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2390,(R Z6444 u118 118),Z2390,Z2390⟩,⟨(R u127 Z3252 127),Z7339,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z4927 u12 12) u76 76) u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u94 Z1538 94),Z5739,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2658,(R Z6688 u108 108),Z2658,Z2658⟩,⟨Z3465,(R Z7658 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5028 u12 12) u76 76) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u104 (R u98 Z1857 98) 104),Z5872,(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6821,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3742⟩,⟨⟨Z935,(R Z5163 u102 102),Z935,Z935⟩,⟨(R u106 (R u98 Z2179 98) 106),(R Z6112 u85 85),(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨Z3087,(R Z7024 u70 70),Z3087,Z3087⟩,Z4002⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4743 u12 12) u76 76),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1371,Z5484,Z1371,Z1371⟩,⟨(R u104 Z2495 104),Z6579,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3270 63),(R Z7420 u85 85),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4963 u12 12) u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5765,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2687,(R Z6719 u70 70),Z2687,Z2687⟩,⟨Z3542,(R Z7683 u118 118),Z3542,Z3542⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z5052 u12 12) u76 76),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R Z1919 u97 97) u102 102),Z5999,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u113 Z2940 113),Z6860,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3771⟩,⟨⟨(R u18 Z984 18),(R (R Z5213 u84 84) u102 102),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2241,(R Z6152 u108 108),Z2241,Z2241⟩,⟨Z3119,(R Z7069 u85 85),Z3119,Z3119⟩,(R (R Z4079 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z4854,Z141,Z141⟩,⟨Z1401,Z5543,Z1401,Z1401⟩,⟨(R u113 Z2533 113),(R Z6612 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,Z7572,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4986 u12 12) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z5795 u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2761,Z6744,Z2761,Z2761⟩,⟨Z3617,Z7791,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z749 79),(R Z5071 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2029,Z6028,Z2029,Z2029⟩,⟨Z2992,(R Z6885 u70 70),Z2992,Z2992⟩,Z3828⟩,⟨⟨(R Z1181 u85 85),(R Z5246 u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2330,Z6270,Z2330,Z2330⟩,⟨(R u127 Z3164 127),(R Z7113 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4158⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4906 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1464,Z5604,Z1464,Z1464⟩,⟨(R u49 Z2597 49),(R Z6667 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3375,Z7619,Z3375,Z3375⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z5010 u12 12) u76 76),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1809,Z5824,Z1809,Z1809⟩,⟨(R u63 Z2826 63),(R Z6787 u85 85),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3684,(R Z7840 u118 118),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z793 79),Z5143,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2096,(R (R Z6083 u70 70) u108 108),Z2096,Z2096⟩,⟨(R u63 Z3037 63),(R Z6968 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3873⟩,⟨⟨Z1283,(R Z5275 u84 84),Z1283,Z1283⟩,⟨Z2358,(R Z6318 u85 85),Z2358,Z2358⟩,⟨(R u94 Z3219 94),(R Z7166 u108 108),(R u94 Z3219 94),(R u94 Z3219 94)⟩,Z4426⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4466,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u18 Z1290 18),(R (R Z5281 u84 84) u102 102),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R Z2369 u42 42),(R Z6336 u85 85),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3234 63),Z7171,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R (R Z4912 u12 12) u76 76) u102 102),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u94 Z1479 94),Z5714,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2622 113),(R Z6675 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3395,(R (R Z7625 u108 108) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5016 u12 12) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1817 u97 97),Z5854,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u127 Z2846 127),(R Z6792 u85 85),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3701,(R (R Z7846 u108 108) u118 118),Z3701,Z3701⟩⟩,⟨⟨(R u18 Z879 18),Z5151,(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R Z2108 u42 42),(R Z6090 u70 70),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3056 127),(R (R Z6977 u70 70) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4714,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1330,Z5421,Z1330,Z1330⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6470,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),Z7367,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4933 u12 12) u76 76) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5747,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨Z2667,Z6700,Z2667,Z2667⟩,⟨Z3493,Z7666,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5035 u12 12) u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1885,Z5958,Z1885,Z1885⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6827 u118 118),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3756⟩,⟨⟨Z961,Z5180,Z961,Z961⟩,⟨Z2189,Z6124,Z2189,Z2189⟩,⟨Z3095,(R Z7031 u70 70),Z3095,Z3095⟩,Z4034⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4749 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1382,Z5505,Z1382,Z1382⟩,⟨(R u49 Z2514 49),Z6587,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3291 127),(R Z7433 u85 85),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4969 u12 12) u76 76),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1629 u30 30),Z5777,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2698 u84 84),(R Z6727 u70 70),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3572,Z7770,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z732 15),(R Z5058 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1933,(R Z6010 u108 108),Z1933,Z1933⟩,⟨(R u113 Z2956 113),Z6871,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3797⟩,⟨⟨Z1037,(R Z5224 u84 84),Z1037,Z1037⟩,⟨(R Z2263 u42 42),(R Z6163 u118 118),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3124,Z7098,Z3124,Z3124⟩,(R (R Z4098 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4866,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1412,(R Z5551 u102 102),Z1412,Z1412⟩,⟨Z2541,(R Z6623 u118 118),Z2541,Z2541⟩,⟨Z3326,Z7599,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4993 u12 12) u76 76) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1782,(R Z5806 u102 102),Z1782,Z1782⟩,⟨(R Z2775 u22 22),Z6767,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3644,Z7805,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z754 79),(R Z5106 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2065 104),(R Z6040 u70 70),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u106 Z3005 106),(R Z6919 u70 70),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3842⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5259 u84 84) u102 102),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2342,Z6278,Z2342,Z2342⟩,⟨Z3185,Z7142,Z3185,Z3185⟩,(R Z4210 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4534,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u18 Z1302 18),(R Z5288 u84 84),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2377,Z6402,Z2377,Z2377⟩,⟨(R u63 Z3241 63),(R Z7304 u85 85),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z262,(R (R Z4919 u12 12) u76 76),Z262,Z262⟩,⟨(R Z1499 u85 85),(R Z5719 u102 102),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u113 Z2633 113),(R Z6680 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3417,Z7629,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5020 u12 12) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1828,Z5858,Z1828,Z1828⟩,⟨(R u127 Z2852 127),Z6812,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3719,Z7850,Z3719,Z3719⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z5155,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R u106 Z2116 106),(R (R Z6096 u70 70) u118 118),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3063 127),(R Z6981 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4734 u12 12) u76 76) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1343,Z5430,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6482,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),(R Z7389 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4952 u12 12) u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1553,(R Z5755 u102 102),Z1553,Z1553⟩,⟨Z2671,Z6707,Z2671,Z2671⟩,⟨Z3510,(R Z7676 u118 118),Z3510,Z3510⟩⟩,⟨⟨Z689,(R (R Z5045 u12 12) u76 76),Z689,Z689⟩,⟨Z1894,Z5968,Z1894,Z1894⟩,⟨(R u49 Z2917 49),Z6852,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3761⟩,⟨⟨(R Z967 u84 84),Z5188,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2214,Z6139,Z2214,Z2214⟩,⟨Z3101,Z7055,Z3101,Z3101⟩,(R (R Z4050 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4773 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1392,(R Z5533 u102 102),Z1392,Z1392⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6595 u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3296 127),(R Z7465 u85 85),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4974 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u88 Z1649 88),Z5782,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2707 49),Z6732,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3591,Z7783,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z742 79),(R Z5063 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1999 u40 40),Z6016,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2976,(R (R Z6876 u108 108) u118 118),Z2976,Z2976⟩,Z3813⟩,⟨⟨Z1129,(R Z5230 u84 84),Z1129,Z1129⟩,⟨Z2300,(R Z6236 u85 85),Z2300,Z2300⟩,⟨(R u63 Z3128 63),Z7103,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4118 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4879,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1433,(R Z5558 u102 102),Z1433,Z1433⟩,⟨(R u49 Z2546 49),(R Z6654 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,Z7604,Z3352,Z3352⟩⟩,⟨⟨Z476,(R (R Z5002 u12 12) u76 76),Z476,Z476⟩,⟨Z1787,(R Z5811 u102 102),Z1787,Z1787⟩,⟨(R Z2779 u22 22),Z6776,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3661,Z7812,Z3661,Z3661⟩⟩,⟨⟨(R u15 Z762 15),Z5112,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z6068 u70 70),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3013,(R Z6929 u70 70),Z3013,Z3013⟩,Z3854⟩,⟨⟨Z1236,(R Z5266 u84 84),Z1236,Z1236⟩,⟨Z2347,(R Z6288 u118 118),Z2347,Z2347⟩,⟨(R Z3199 u30 30),Z7149,(R Z3199 u30 30),(R Z3199 u30 30)⟩,(R Z4238 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4578,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u94 Z1315 94),(R Z5303 u84 84),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2384,(R Z6430 u108 108),Z2384,Z2384⟩,⟨(R u127 Z3249 127),Z7331,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z273 u22 22),(R (R (R Z4924 u12 12) u76 76) u84 84),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5723 u102 102),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2645,(R (R Z6684 u108 108) u118 118),Z2645,Z2645⟩,⟨Z3452,(R Z7655 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z632 15),(R (R (R Z5025 u12 12) u76 76) u102 102),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u98 Z1848 98),Z5869,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2881 u24 24),(R Z6816 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3730⟩,⟨⟨Z924,(R Z5160 u102 102),Z924,Z924⟩,⟨(R u106 (R u98 Z2170 98) 106),Z6106,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z3083,(R (R Z7011 u70 70) u108 108),Z3083,Z3083⟩,Z3978⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z4740 u12 12) u76 76),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1366,Z5470,Z1366,Z1366⟩,⟨(R Z2478 u40 40),Z6492,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3267 63),Z7396,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z354,(R (R Z4958 u12 12) u76 76),Z354,Z354⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5759 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2679,(R Z6713 u70 70),Z2679,Z2679⟩,⟨Z3524,(R (R Z7680 u108 108) u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z5049 u12 12) u76 76),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1912,Z5983,Z1912,Z1912⟩,⟨(R u49 Z2927 49),Z6857,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3765⟩,⟨⟨(R u18 Z974 18),(R Z5210 u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z2237 u108 108),Z6148,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3112,Z7065,Z3112,Z3112⟩,(R (R Z4070 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4780 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1396,Z5539,Z1396,Z1396⟩,⟨(R u113 Z2529 113),Z6607,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3316,(R (R Z7480 u85 85) u108 108),Z3316,Z3316⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4978 u12 12) u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5787,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6739,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3614,(R Z7788 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z746 79),(R Z5068 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2006 104),Z6025,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2989 u42 42),(R Z6881 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3823⟩,⟨⟨(R Z1154 u24 24),(R Z5236 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2326,Z6248,Z2326,Z2326⟩,⟨(R u127 Z3153 127),Z7109,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4146⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4893,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5581,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 (R u98 Z2570 98) 113),Z6660,(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,⟨Z3359,Z7609,Z3359,Z3359⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z5007 u12 12) u76 76),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1796,(R Z5815 u102 102),Z1796,Z1796⟩,⟨(R u63 Z2814 63),(R Z6781 u85 85),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3670,(R Z7834 u108 108),Z3670,Z3670⟩⟩,⟨⟨(R u79 Z786 79),Z5138,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z6079 u70 70),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u63 Z3024 63),(R (R Z6943 u70 70) u85 85),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3864⟩,⟨⟨(R Z1259 u17 17),(R Z5272 u84 84),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2352,(R Z6302 u85 85),Z2352,Z2352⟩,⟨(R u94 Z3210 94),(R Z7163 u108 108),(R u94 Z3210 94),(R u94 Z3210 94)⟩,Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4638,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u94 Z1321 94),(R Z5309 u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R Z2398 u102 102),Z6445,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3253 127),Z7340,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R (R Z4928 u12 12) u76 76) u84 84) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5743,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2659,Z6691,Z2659,Z2659⟩,⟨Z3467,Z7659,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5030 u12 12) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u98 Z1860 98),(R Z5935 u108 108),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6823,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3745⟩,⟨⟨Z936,(R Z5164 u102 102),Z936,Z936⟩,⟨(R u106 (R u98 Z2180 98) 106),Z6119,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨Z3089,(R (R Z7027 u70 70) u108 108),Z3089,Z3089⟩,Z4006⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4745 u12 12) u76 76),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1375,Z5486,Z1375,Z1375⟩,⟨(R Z2503 u108 108),Z6580,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3271 63),(R Z7422 u85 85),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4964 u12 12) u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5766,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2690,(R Z6722 u70 70),Z2690,Z2690⟩,⟨Z3543,Z7684,Z3543,Z3543⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z5053 u12 12) u76 76),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6000,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u113 Z2943 113),(R Z6861 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3773⟩,⟨⟨(R u18 Z985 18),(R Z5214 u84 84),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2247,Z6155,Z2247,Z2247⟩,⟨(R Z3120 u108 108),(R Z7074 u85 85),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R Z4082 u12 12) u76 76)⟩⟩,⟨⟨⟨Z147,Z4856,Z147,Z147⟩,⟨Z1403,Z5546,Z1403,Z1403⟩,⟨(R u113 Z2534 113),Z6615,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3321,(R Z7573 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4987 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1765,(R Z5802 u102 102),Z1765,Z1765⟩,⟨Z2764,Z6745,Z2764,Z2764⟩,⟨Z3618,(R Z7792 u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z750 79),(R Z5072 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2061 104),(R Z6030 u70 70),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u106 Z2994 106),(R Z6889 u70 70),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3829⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R Z5248 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2331,Z6271,Z2331,Z2331⟩,⟨(R u127 Z3165 127),Z7114,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4170⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4907 u12 12) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1465,Z5607,Z1465,Z1465⟩,⟨(R u49 Z2598 49),(R Z6668 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3376,Z7620,Z3376,Z3376⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z5011 u12 12) u76 76),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1812 u97 97),Z5826,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u127 Z2834 127),(R (R Z6788 u85 85) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3686,Z7841,Z3686,Z3686⟩⟩,⟨⟨(R u79 Z794 79),Z5145,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2102,(R (R Z6084 u70 70) u108 108),Z2102,Z2102⟩,⟨(R u127 Z3045 127),(R Z6970 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3874⟩,⟨⟨Z1285,(R Z5276 u84 84),Z1285,Z1285⟩,⟨Z2362,(R Z6319 u85 85),Z2362,Z2362⟩,⟨(R u94 Z3222 94),Z7167,(R u94 Z3222 94),(R u94 Z3222 94)⟩,Z4430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4482,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u18 Z1296 18),(R (R Z5282 u84 84) u102 102),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R Z2370 u42 42),(R Z6340 u85 85),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3235 63),(R Z7172 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z249,(R (R Z4915 u12 12) u76 76),Z249,Z249⟩,⟨(R u94 Z1480 94),Z5715,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2623 113),(R Z6676 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3397,(R Z7626 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5017 u12 12) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1818,Z5855,Z1818,Z1818⟩,⟨(R u127 Z2847 127),Z6806,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3703,(R Z7847 u108 108),Z3703,Z3703⟩⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),Z5152,(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨(R u106 Z2110 106),(R Z6091 u70 70),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3057 127),(R Z6978 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4722,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 Z1333 94),(R Z5422 u102 102),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6474 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3258 127),Z7371,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4934 u12 12) u76 76) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 Z1545 94),Z5750,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2668,(R Z6703 u118 118),Z2668,Z2668⟩,⟨Z3495,(R Z7673 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z669,(R (R Z5042 u12 12) u76 76),Z669,Z669⟩,⟨Z1886,Z5959,Z1886,Z1886⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6828,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3758⟩,⟨⟨(R Z964 u84 84),Z5182,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2191,Z6134,Z2191,Z2191⟩,⟨Z3096,(R (R Z7034 u70 70) u118 118),Z3096,Z3096⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4750 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1388,Z5509,Z1388,Z1388⟩,⟨(R u49 Z2515 49),Z6588,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),(R Z7453 u85 85),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z406,(R (R (R Z4970 u12 12) u76 76) u102 102),Z406,Z406⟩,⟨(R (R Z1630 u24 24) u30 30),Z5778,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2699 u84 84),(R Z6728 u70 70),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3575,Z7772,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z735 15),(R Z5059 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1934,(R Z6011 u108 108),Z1934,Z1934⟩,⟨(R u113 Z2958 113),(R Z6872 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3799⟩,⟨⟨Z1038,(R Z5225 u84 84),Z1038,Z1038⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6164 u118 118),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u63 Z3125 63),Z7099,(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R Z4106 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,(R Z4870 u102 102),Z164,Z164⟩,⟨(R Z1420 u12 12),(R Z5554 u102 102),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u49 Z2542 49),(R Z6624 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,(R Z7600 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4996 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1783,(R Z5807 u102 102),Z1783,Z1783⟩,⟨(R Z2776 u22 22),Z6771,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3647,(R Z7808 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z757 79),Z5107,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2073 104),(R Z6050 u70 70),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u106 Z3007 106),(R Z6920 u70 70),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3847⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R Z5262 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2343,Z6280,Z2343,Z2343⟩,⟨Z3188,Z7144,Z3188,Z3188⟩,(R Z4211 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4542,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u18 Z1303 18),(R Z5299 u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2378,Z6416,Z2378,Z2378⟩,⟨(R u63 Z3244 63),(R Z7306 u85 85),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4920 u12 12) u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5720 u102 102),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2634 113),(R (R Z6681 u108 108) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3418,(R Z7630 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5021 u12 12) u76 76) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1838,Z5859,Z1838,Z1838⟩,⟨Z2855,(R Z6813 u108 108),Z2855,Z2855⟩,⟨Z3725,(R Z7852 u118 118),Z3725,Z3725⟩⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z5156,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R Z2135 u97 97),(R Z6098 u70 70),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3071,(R (R Z7004 u70 70) u108 108),Z3071,Z3071⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4736 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1355,(R Z5455 u102 102),Z1355,Z1355⟩,⟨Z2454,Z6483,Z2454,Z2454⟩,⟨Z3264,Z7392,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4955 u12 12) u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5756 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2672,Z6708,Z2672,Z2672⟩,⟨Z3517,Z7677,Z3517,Z3517⟩⟩,⟨⟨Z693,(R (R Z5046 u12 12) u76 76),Z693,Z693⟩,⟨Z1896,(R Z5972 u85 85),Z1896,Z1896⟩,⟨(R u49 Z2920 49),Z6853,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3762⟩,⟨⟨Z969,Z5190,Z969,Z969⟩,⟨Z2229,Z6140,Z2229,Z2229⟩,⟨Z3106,Z7056,Z3106,Z3106⟩,(R (R (R Z4054 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4774 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1393,Z5534,Z1393,Z1393⟩,⟨(R u113 Z2525 113),(R Z6596 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),(R (R Z7466 u85 85) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4975 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5783,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2719 49),(R Z6733 u85 85),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3593,Z7784,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5064 u84 84) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2001 u40 40),Z6019,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2978,(R Z6877 u108 108),Z2978,Z2978⟩,Z3814⟩,⟨⟨Z1141,(R Z5231 u84 84),Z1141,Z1141⟩,⟨Z2312,Z6242,Z2312,Z2312⟩,⟨(R u63 Z3140 63),Z7104,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4119 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4889,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5562,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6655 u108 108),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3353,Z7606,Z3353,Z3353⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R (R (R Z5003 u12 12) u76 76) u102 102),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1788,(R Z5812 u102 102),Z1788,Z1788⟩,⟨Z2806,(R Z6777 u118 118),Z2806,Z2806⟩,⟨Z3665,Z7814,Z3665,Z3665⟩⟩,⟨⟨(R u15 Z766 15),Z5114,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z6071 u70 70),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z3018,(R (R Z6930 u70 70) u118 118),Z3018,Z3018⟩,Z3859⟩,⟨⟨Z1241,(R Z5267 u84 84),Z1241,Z1241⟩,⟨Z2348,Z6290,Z2348,Z2348⟩,⟨(R Z3200 u30 30),Z7151,(R Z3200 u30 30),(R Z3200 u30 30)⟩,(R Z4242 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4582,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1317,(R Z5306 u84 84),Z1317,Z1317⟩,⟨(R u106 Z2386 106),Z6436,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3250 127),Z7337,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z300,(R (R (R Z4925 u12 12) u76 76) u84 84),Z300,Z300⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5724 u102 102),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2647,(R Z6686 u108 108),Z2647,Z2647⟩,⟨Z3456,Z7656,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5026 u12 12) u76 76) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 Z1850 104),Z5870,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6817,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3735⟩,⟨⟨Z927,(R Z5161 u102 102),Z927,Z927⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6108,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3085,(R Z7013 u70 70),Z3085,Z3085⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4741 u12 12) u76 76),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1369,Z5472,Z1369,Z1369⟩,⟨(R Z2479 u40 40),Z6572,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3268 63),(R Z7397 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4960 u12 12) u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5760 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2681,(R Z6715 u70 70),Z2681,Z2681⟩,⟨Z3525,(R Z7681 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z5050 u12 12) u76 76),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1917,Z5995,Z1917,Z1917⟩,⟨(R u49 Z2929 49),(R Z6858 u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3767⟩,⟨⟨Z979,(R Z5211 u84 84),Z979,Z979⟩,⟨(R Z2238 u108 108),(R Z6150 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3115,(R Z7066 u118 118),Z3115,Z3115⟩,(R (R Z4074 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4822,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1398,Z5541,Z1398,Z1398⟩,⟨(R u113 Z2530 113),Z6608,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R (R Z7486 u85 85) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4980 u12 12) u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5788,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨Z2755,Z6740,Z2755,Z2755⟩,⟨Z3615,(R (R Z7789 u108 108) u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z747 79),(R Z5069 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2007 104),Z6026,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2990 u42 42),Z6882,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3826⟩,⟨⟨(R u88 Z1161 88),(R Z5237 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2327,Z6260,Z2327,Z2327⟩,⟨(R u127 Z3162 127),Z7110,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4147⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4894,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5583,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6663,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3372,Z7611,Z3372,Z3372⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R (R Z5008 u12 12) u76 76),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1799,(R Z5816 u102 102),Z1799,Z1799⟩,⟨(R u63 Z2815 63),(R Z6784 u85 85),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3680,(R (R Z7835 u108 108) u118 118),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z787 79),(R Z5139 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2083,(R Z6080 u70 70),Z2083,Z2083⟩,⟨(R u63 Z3025 63),(R (R Z6966 u70 70) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3866⟩,⟨⟨(R Z1261 u17 17),(R Z5273 u84 84),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2356,(R Z6316 u85 85),Z2356,Z2356⟩,⟨(R u94 Z3213 94),(R Z7164 u108 108),(R u94 Z3213 94),(R u94 Z3213 94)⟩,Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4646,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1324,(R Z5311 u84 84),Z1324,Z1324⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6448,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),(R Z7341 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4929 u12 12) u76 76) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5744,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2664,Z6692,Z2664,Z2664⟩,⟨Z3488,(R Z7662 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5031 u12 12) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 Z1863 104),(R Z5954 u70 70),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u88 Z2892 88),(R Z6824 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3746⟩,⟨⟨(R Z940 u17 17),Z5168,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u106 Z2181 106),Z6120,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3091,(R (R Z7028 u70 70) u108 108),Z3091,Z3091⟩,Z4018⟩⟩,⟨⟨⟨Z88,(R (R Z4746 u12 12) u76 76),Z88,Z88⟩,⟨Z1376,Z5487,Z1376,Z1376⟩,⟨(R u49 Z2509 49),(R Z6582 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3272 63),(R Z7426 u85 85),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4965 u12 12) u76 76),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1606,Z5774,Z1606,Z1606⟩,⟨(R Z2695 u84 84),(R Z6723 u70 70),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3553,(R Z7685 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z5054 u12 12) u76 76),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6006,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u113 Z2946 113),Z6862,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3774⟩,⟨⟨(R u18 Z986 18),(R Z5218 u84 84),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2248,Z6156,Z2248,Z2248⟩,⟨(R Z3121 u108 108),(R Z7079 u85 85),(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R (R (R Z4086 u12 12) u76 76) u102 102)⟩⟩,⟨⟨⟨Z153,Z4857,Z153,Z153⟩,⟨Z1405,Z5547,Z1405,Z1405⟩,⟨(R u113 Z2536 113),Z6616,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3322,Z7574,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4989 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1770,(R Z5803 u102 102),Z1770,Z1770⟩,⟨Z2765,(R Z6746 u118 118),Z2765,Z2765⟩,⟨Z3619,(R Z7794 u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z751 79),Z5091,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2062 104),(R Z6031 u70 70),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u106 Z2997 106),(R (R Z6896 u70 70) u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3830⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5249 u84 84) u102 102),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2338,Z6272,Z2338,Z2338⟩,⟨(R u127 Z3166 127),Z7115,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4178⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4908 u12 12) u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1469 u30 30),(R Z5654 u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2609 49),Z6670,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3378,Z7622,Z3378,Z3378⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z5012 u12 12) u76 76) u102 102),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1813 u97 97),Z5832,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u127 Z2837 127),(R Z6789 u85 85),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3688,(R Z7843 u108 108),Z3688,Z3688⟩⟩,⟨⟨(R Z810 u76 76),Z5147,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z2104 u42 42),(R Z6087 u70 70),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3049 127),(R Z6973 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3875⟩,⟨⟨Z1286,(R (R Z5277 u84 84) u102 102),Z1286,Z1286⟩,⟨Z2363,(R Z6328 u85 85),Z2363,Z2363⟩,⟨(R Z3224 u118 118),(R Z7168 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩,(R Z4434 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26377 ok26377)
