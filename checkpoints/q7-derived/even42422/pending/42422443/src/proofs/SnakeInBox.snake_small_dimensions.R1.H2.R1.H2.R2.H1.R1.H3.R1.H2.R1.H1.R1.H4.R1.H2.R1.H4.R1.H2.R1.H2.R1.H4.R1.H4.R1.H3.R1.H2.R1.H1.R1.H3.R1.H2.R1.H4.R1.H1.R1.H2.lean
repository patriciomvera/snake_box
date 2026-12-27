import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s17047 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 95663954657326) (lf 90119) (lf 90119)) (node (lf 8633913990596238000266) (lf 8560226080294565445652) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1990887) (lf 13087506460)) (node (node (lf 9597722763) (lf 8322416736) (lf 9597722763) (lf 9597722763)) (node (lf 8120639543) (lf 1098987168514752548) (lf 8120639543) (lf 8120639543)) (lf 130307833233580) (lf 116561319755860)) (node (node (lf 954848892909928580) (lf 945830694041813000) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12101532530700077023240) (lf 107756703383600) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 3326217) (lf 756690506821730332)) (node (node (lf 2214830105) (lf 8560235083095773691916) (lf 2214830105) (lf 2214830105)) (node (lf 16443416773) (lf 8707908145663846449220) (lf 16443416773) (lf 16443416773)) (lf 3277149) (lf 11274879016))) (node (node (node (lf 1597587) (lf 12214599734) (lf 1597587) (lf 1597587)) (node (lf 130303739125901) (lf 909818389160312868) (lf 130303739125901) (lf 130303739125901)) (lf 7315693605) (lf 107213658980392)) (node (node (lf 11610988683) (lf 1098986069003329604) (lf 11610988683) (lf 11610988683)) (node (lf 1532061) (lf 1062977062656868388) (lf 1532061) (lf 1532061)) (lf 16443662547) (lf 6420223625954293252120)) (node (node (lf 31337759285257) (lf 8117513223126915891208) (lf 31337759285257) (lf 31337759285257)) (node (lf 114912858300615) (lf 1062958370958917680) (lf 114912858300615) (lf 114912858300615)) (lf 3309861) (lf 85768350007324)) (node (node (lf 127005338443943) (lf 8117315071340380995604) (lf 127005338443943) (lf 127005338443943)) (node (lf 1736856) (lf 8560280157574954451026) (lf 1736856) (lf 1736856)) (lf 3178861) (lf 927833890537193512))) (node (node (node (lf 10000375941) (lf 13825065032) (lf 10000375941) (lf 10000375941)) (node (lf 1369155862660481064) (lf 3758489636) (lf 1369155862660481064) (lf 1369155862660481064)) (lf 66527500755017) (lf 107214061633582)) (node (node (lf 14026924169) (lf 9002677715489687502856) (lf 14026924169) (lf 14026924169)) (node (lf 11953940565910847266882) (lf 8707908129171172032550) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 8121147447) (lf 783709906099617816)) (node (node (lf 10537361547) (lf 8117234002149041668108) (lf 10537361547) (lf 10537361547)) (node (lf 1513271052884099144) (lf 8117450195821876772914) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 3506491) (lf 6420241649148895789096)) (node (node (lf 57727649128487) (lf 1062930883168043028) (lf 57727649128487) (lf 57727649128487)) (lf 68725987057749) (lf 3187075) (lf 783720897994670124))) (node (node (node (lf 1122313) (lf 119860995244116) (lf 1122313) (lf 1122313)) (node (lf 3825508373) (lf 1098976173398310948) (lf 3825508373) (lf 3825508373)) (lf 7315742763) (lf 1597512)) (node (node (lf 14161436819) (lf 747672308692598792) (lf 14161436819) (lf 14161436819)) (node (lf 127008023109831) (lf 8560181056392919564330) (lf 127008023109831) (lf 127008023109831)) (lf 1007735) (lf 10201464856)) (node (node (lf 121506572230797) (lf 8560036924712169029644) (lf 121506572230797) (lf 121506572230797)) (node (lf 51132995625029) (lf 1098987168514752568) (lf 51132995625029) (lf 51132995625029)) (lf 3244363) (lf 783718700582027304)) (node (node (lf 15570641062) (lf 7305793440084505690132) (lf 15570641062) (lf 15570641062)) (lf 1585320401457348688) (lf 107212584845336) (lf 119858310889516)))) (node (node (node (node (lf 1106053) (lf 11677728814) (lf 1106053) (lf 1106053)) (node (lf 26941055131661) (lf 8560235087493820203028) (lf 26941055131661) (lf 26941055131661)) (lf 1925315) (lf 774711505823563816)) (node (node (lf 11476787339) (lf 882780300131205128) (lf 11476787339) (lf 11476787339)) (node (lf 8120639529) (lf 1062960569982205988) (lf 8120639529) (lf 8120639529)) (lf 7449731119) (lf 117660831416406)) (node (node (lf 5838675991) (lf 7231925392399170682888) (lf 5838675991) (lf 5838675991)) (node (lf 12175328519691862294538) (lf 129749620293680) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 3326221) (lf 774704904257503260)) (node (node (lf 319523) (lf 765693303332306964) (lf 319523) (lf 319523)) (node (lf 9003002017000365523092) (lf 8707908146763358076998) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3440993) (lf 92366493515816))) (node (node (node (lf 1409359877) (lf 100063611977782) (lf 1409359877) (lf 1409359877)) (node (lf 26941189349415) (lf 1062940778772611108) (lf 26941189349415) (lf 26941189349415)) (lf 15638241477) (lf 981891932693938220)) (node (node (lf 774704907278172292) (lf 630578717038575624) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 516151) (lf 7453250308979743342630) (lf 516151) (lf 516151)) (lf 68727597867093) (lf 756688307798474776)) (node (node (lf 10330428900450345598984) (lf 9003001974662858768392) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 114363102478534) (lf 1044949469739221040) (lf 114363102478534) (lf 114363102478534)) (lf 3162411) (lf 116558702215196)) (node (node (lf 127005875364007) (lf 7453250299084138692628) (lf 127005875364007) (lf 127005875364007)) (node (lf 120960977617098) (lf 9003074078436385194076) (lf 120960977617098) (lf 120960977617098)) (lf 3285391) (lf 954855488033030184))) (node (node (node (lf 2617319431) (lf 983112) (lf 2617319431) (lf 2617319431)) (node (lf 133603213631667) (lf 114354578391076) (lf 133603213631667) (lf 133603213631667)) (lf 66527500509225) (lf 954870335600754742)) (node (node (lf 13959807112) (lf 801715503818375176) (lf 13959807112) (lf 13959807112)) (node (lf 125908377182341) (lf 891806189405732906) (lf 125908377182341) (lf 125908377182341)) (lf 1693419988264583224) (lf 819738702581776408)) (node (node (lf 14698111123) (lf 765688905285795852) (lf 14698111123) (lf 14698111123)) (node (lf 50033483997203) (lf 9002920932959310135346) (lf 50033483997203) (lf 50033483997203)) (lf 3178821) (lf 94569274638376)) (node (node (lf 31339370061861) (lf 7674647256766074994708) (lf 31339370061861) (lf 31339370061861)) (lf 12839492374438441861204) (lf 3416479) (lf 819749695013699628))) (node (node (node (lf 9740205152083657170948) (lf 14362083414) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1499191) (lf 120952453529636) (lf 1499191) (lf 1499191)) (lf 15772246187) (lf 13087244360)) (node (node (lf 46731190542357) (lf 7231889363602151653384) (lf 46731190542357) (lf 46731190542357)) (node (lf 1035945575395639430) (lf 7748542331546732412970) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 14093861976347205419070) (lf 83570937692184)) (node (node (lf 14832345229) (lf 7453250294686092181516) (lf 14832345229) (lf 14832345229)) (node (lf 46734814781461) (lf 1098993765584617528) (lf 46734814781461) (lf 46734814781461)) (lf 3359055) (lf 819747495990444072)) (node (node (lf 15570641032) (lf 9002893894868871446548) (lf 15570641032) (lf 15570641032)) (lf 1585320401457250336) (lf 963877532842246168) (lf 11543740460)))) (node (node (node (node (lf 1597573) (lf 837769591081353270) (lf 1597573) (lf 1597573)) (node (lf 59926403964941) (lf 9003001981259928535060) (lf 59926403964941) (lf 59926403964941)) (lf 8929278100447367282850) (lf 837761900606865448)) (node (node (lf 7453250302387237781643) (lf 134148203995172) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11585104751532957909018) (lf 1044949469739221028) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 62129454063665) (lf 13087211616)) (node (node (lf 12282175639) (lf 990866690986672136) (lf 12282175639) (lf 12282175639)) (node (lf 981897982089117834) (lf 945863679390810160) (lf 981897982089117834) (lf 981897982089117834)) (lf 3490073) (lf 783712105122873372)) (node (node (lf 1466531) (lf 909808493555646484) (lf 1466531) (lf 1466531)) (node (lf 14430134471) (lf 9003002010946742485066) (lf 14430134471) (lf 14430134471)) (lf 3539297) (lf 11275075624))) (node (node (node (lf 2483134469) (lf 102261024423994) (lf 2483134469) (lf 2483134469)) (node (lf 11745444006) (lf 891806189405683748) (lf 11745444006) (lf 11745444006)) (lf 7047274567) (lf 94568939716652)) (node (node (lf 1171591) (lf 666607515399782408) (lf 1171591) (lf 1171591)) (node (lf 581699) (lf 1062940778772693030) (lf 581699) (lf 581699)) (lf 112434676557187077582389332) (lf 94568200896536)) (node (node (lf 10268893321) (lf 666609713080860684) (lf 10268893321) (lf 10268893321)) (node (lf 113813011087502) (lf 1044950569250865200) (lf 113813011087502) (lf 113813011087502)) (lf 3522863) (lf 10469900316)) (node (node (lf 8486322024707295297670) (lf 801722100888240148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 120410617757850) (lf 3506545) (lf 981877084186689576))) (node (node (node (lf 10134560903) (lf 7516979272) (lf 10134560903) (lf 10134560903)) (node (lf 1089971177395601554) (lf 129749620228132) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 108807751488355205353373736) (lf 107214598504502)) (node (node (lf 10134659219) (lf 909801896485879816) (lf 10134659219) (lf 10134659219)) (node (lf 1026937276495052932) (lf 1062942977795948586) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8389615675) (lf 837753101091291160)) (node (node (lf 8043618171440365453450) (lf 891789696731217932) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102158438020455122562727954) (lf 9003074055346641010738) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3162439) (lf 8043555127638289121320)) (node (node (lf 57728185999397) (lf 9002812830075578630164) (lf 57728185999397) (lf 57728185999397)) (lf 121510666338460) (lf 3408255) (lf 11543314476))) (node (node (node (lf 10268778629) (lf 14630748250) (lf 10268778629) (lf 10268778629)) (node (lf 100617327796375) (lf 936856480001851428) (lf 100617327796375) (lf 100617327796375)) (lf 13429734148749317144620) (lf 1597536)) (node (node (lf 117108257235091) (lf 8560054936911655288840) (lf 117108257235091) (lf 117108257235091)) (node (lf 40136939708425) (lf 8707800044979138199594) (lf 40136939708425) (lf 40136939708425)) (lf 3219847) (lf 6715371533333206204444)) (node (node (lf 221207) (lf 882782497342357516) (lf 221207) (lf 221207)) (node (lf 64327672045589) (lf 1099008059235991608) (lf 64327672045589) (lf 64327672045589)) (lf 3244369) (lf 819747499480105000)) (node (node (lf 90068884532266470469812234) (lf 9002902902068126203924) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 942187) (lf 107212585238552) (lf 954857687056285740)))) (node (node (node (node (lf 1597575) (lf 100062001168438) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 765703198936973348) (lf 59926403915789) (lf 59926403915789)) (lf 7047258181) (lf 107213658783784)) (node (node (lf 1206988890263601156) (lf 134148203995184) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12550758555) (lf 1044950569250865188) (lf 12550758555) (lf 12550758555)) (lf 7852679251) (lf 6420169582758764707864)) (node (node (lf 12282159239) (lf 9002893888271801679880) (lf 12282159239) (lf 12282159239)) (node (lf 44535523139655) (lf 1098986069003108400) (lf 44535523139655) (lf 44535523139655)) (lf 3440927) (lf 837755297430192156)) (node (node (lf 30239724216359) (lf 1044916484390027284) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430150809) (lf 9002956978249003581520) (lf 14430150809) (lf 14430150809)) (lf 3178857) (lf 7822347321140702724136))) (node (node (node (lf 4630814725) (lf 12483231802) (lf 4630814725) (lf 4630814725)) (node (lf 62125695688749) (lf 1044928579017981988) (lf 62125695688749) (lf 62125695688749)) (lf 15638257831) (lf 107214061240366)) (node (node (lf 11745222791) (lf 7748299118475156291592) (lf 11745222791) (lf 11745222791)) (node (lf 1630403) (lf 8560199068592405823526) (lf 1630403) (lf 1630403)) (lf 134706416615636) (lf 783709902878392344)) (node (node (lf 3959660571) (lf 7305577262904345001996) (lf 3959660571) (lf 3959660571)) (node (lf 62128917192783) (lf 1062977062656868400) (lf 62128917192783) (lf 62128917192783)) (lf 3522871) (lf 927827292662120476)) (node (node (lf 22542605918217) (lf 936830091722620948) (lf 22542605918217) (lf 22542605918217)) (lf 53332555816989) (lf 3408249) (lf 92367299018792))) (node (node (node (lf 13355835527) (lf 8322416712) (lf 13355835527) (lf 13355835527)) (node (lf 7852204083) (lf 909824986230177828) (lf 7852204083) (lf 7852204083)) (lf 15638249640) (lf 107214866743354)) (node (node (lf 12013723795) (lf 1044909887320260616) (lf 12013723795) (lf 12013723795)) (node (lf 47833655336967) (lf 7453367404769078444074) (lf 47833655336967) (lf 47833655336967)) (lf 1711436586065756268) (lf 83571205799960)) (node (node (lf 10478164982626875817996) (lf 990868890009763852) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 133605092909203) (lf 1044942872669356088) (lf 133605092909203) (lf 133605092909203)) (lf 3457353) (lf 774711503206318120)) (node (node (lf 57727649128457) (lf 945837291111645204) (lf 57727649128457) (lf 57727649128457)) (lf 794719) (lf 878296495538143256) (lf 94566053642284))) (node (node (node (lf 1138699) (lf 983152) (lf 1138699) (lf 1138699)) (node (lf 12282282134) (lf 1098986069003108388) (lf 12282282134) (lf 12282282134)) (lf 15906717924) (lf 113262784675918)) (node (node (lf 702645114753925252) (lf 882780298319101960) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 57729796874309) (lf 936846584397054000) (lf 57729796874309) (lf 57729796874309)) (lf 3178761) (lf 7822176177757792567324)) (node (node (lf 1269911) (lf 1098955282677366796) (lf 1269911) (lf 1269911)) (node (lf 16443416787) (lf 8117513256112264724548) (lf 16443416787) (lf 16443416787)) (lf 3277139) (lf 7896044225443127574568)) (node (node (lf 129205167055019) (lf 8707773011286746021908) (lf 129205167055019) (lf 129205167055019)) (lf 1990885) (lf 878297595318222876) (lf 94566322274348))))) (node (node (node (node (node (lf 155655) (lf 95665028399150) (lf 155655) (lf 155655)) (node (lf 8633913991695749628042) (lf 8707800032884510294036) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1892547) (lf 107212853608476)) (node (node (lf 10403029131) (lf 8322482272) (lf 10403029131) (lf 10403029131)) (node (lf 66524279136297) (lf 945866977925742628) (lf 66524279136297) (lf 66524279136297)) (lf 15906668716) (lf 116561319788628)) (node (node (lf 954848893111279748) (lf 1044909887320358920) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12175328519692063694914) (lf 108856349229104) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 3178765) (lf 756690507358601244)) (node (node (lf 6509830173) (lf 9002956940865608237068) (lf 6509830173) (lf 6509830173)) (node (lf 14295802005) (lf 9003056050843736145988) (lf 14295802005) (lf 14295802005)) (lf 3318163) (lf 927833887450136616))) (node (node (node (lf 7158066364012550996100) (lf 12214796342) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906218125) (lf 936839987327189028) (lf 15906218125) (lf 15906218125)) (lf 6778560549) (lf 107213659013160)) (node (node (lf 10537246853) (lf 1098987168514957382) (lf 10537246853) (lf 10537246853)) (node (lf 1417373) (lf 1099005860212703268) (lf 1417373) (lf 1417373)) (lf 16443662515) (lf 6715371531134182948888)) (node (node (lf 10330320810210796666888) (lf 8560235080896750436360) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 114912858300559) (lf 1044946171204288560) (lf 114912858300559) (lf 114912858300559)) (lf 3326245) (lf 85769423749148)) (node (node (lf 100616656707719) (lf 8707610881700160389140) (lf 100616656707719) (lf 100616656707719)) (node (lf 1794139) (lf 9003002015344788996178) (lf 1794139) (lf 1794139)) (lf 3244397) (lf 8043735271623384268840))) (node (node (node (lf 13221601413) (lf 14227767368) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 107756703318052) (lf 1466419) (lf 1466419)) (lf 66528037642313) (lf 878304194132918326)) (node (node (lf 14026907785) (lf 747672307484622856) (lf 14026907785) (lf 14026907785)) (node (lf 11953940559313576148996) (lf 9003074048749571244070) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7986667575) (lf 783709906368053272)) (node (node (lf 12550643867) (lf 8707529812508821061644) (lf 12550643867) (lf 12550643867)) (node (lf 1712334) (lf 9002893911361545863218) (lf 1712334) (lf 1712334)) (lf 3522875) (lf 6715389554328785485864)) (node (node (lf 31338833174537) (lf 1098959680723877908) (lf 31338833174537) (lf 31338833174537)) (lf 53332555767837) (lf 3219847) (lf 95669054717996))) (node (node (node (lf 9740061028098481635332) (lf 14227865684) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7852204069) (lf 107756703383588) (lf 7852204069) (lf 7852204069)) (lf 7181262891) (lf 13087014984)) (node (node (lf 7748434236364146507923) (lf 8560036922513145774088) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1035945575865442498) (lf 8707755008982864412714) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1007727) (lf 10201530392)) (node (node (lf 14832345243) (lf 765688905688498188) (lf 14832345243) (lf 14832345243)) (node (lf 64327672045651) (lf 1098989367538040888) (lf 64327672045651) (lf 64327672045651)) (lf 3260747) (lf 783718701655769128)) (node (node (lf 127554691580040) (lf 7748515297854340235284) (lf 127554691580040) (lf 127554691580040)) (lf 12986944728738600452128) (lf 13087473688) (lf 11543511084)))) (node (node (node (node (lf 1138821) (lf 11677859886) (lf 1138821) (lf 1138821)) (node (lf 59926672416811) (lf 9002956945263654748180) (lf 59926672416811) (lf 59926672416811)) (lf 1925283) (lf 878296496611885096)) (node (node (lf 11476885643) (lf 1044909887320743944) (lf 11476885643) (lf 11476885643)) (node (lf 8120639513) (lf 1098989367538040868) (lf 8120639513) (lf 8120639513)) (lf 62129722695761) (lf 119859854442586)) (node (node (lf 5838921751) (lf 9002812823478508863496) (lf 5838921751) (lf 5838921751)) (node (lf 99740291233317385788735498) (lf 134148203675696) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3375385) (lf 774704906136551452)) (node (node (lf 352291) (lf 81367081975828) (lf 352291) (lf 352291)) (node (lf 1761367) (lf 9003056051943247773766) (lf 1761367) (lf 1761367)) (lf 3473761) (lf 92367030386728))) (node (node (node (lf 2483101701) (lf 100063612108854) (lf 2483101701) (lf 2483101701)) (node (lf 91277957943850287122169870) (lf 93461709930532) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 16443613413) (lf 94568939520044)) (node (node (lf 1171471) (lf 7748263089678137262088) (lf 1171471) (lf 1171471)) (node (lf 516143) (lf 91263223595046) (lf 516143) (lf 516143)) (lf 8389599349) (lf 756688308335345688)) (node (node (lf 10330428900450345582600) (lf 8707908112678497615880) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 936862535504150670) (lf 1062963868517138480) (lf 936862535504150670) (lf 936862535504150670)) (lf 3326251) (lf 117658213859356)) (node (node (lf 6715398561535624495238) (lf 8117333085738890510356) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 990912328639266970) (lf 9003074085033454960744) (lf 990912328639266970) (lf 990912328639266970)) (lf 3375473) (lf 954855488301465640))) (node (node (node (lf 4764803079) (lf 1015880) (lf 4764803079) (lf 4764803079)) (node (lf 133602945163411) (lf 115454224236580) (lf 133602945163411) (lf 133602945163411)) (lf 108807456308923179341512744) (lf 963877534855512118)) (node (node (lf 13959790728) (lf 74770549080072) (lf 13959790728) (lf 13959790728)) (node (lf 125358554259650) (lf 909820588183650346) (lf 125358554259650) (lf 125358554259650)) (lf 1693419988264484920) (lf 819738703118647320)) (node (node (lf 12550627467) (lf 76969035464716) (lf 12550627467) (lf 12550627467)) (node (lf 102158438020456222141603906) (lf 9002947954557074407474) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 3195205) (lf 7600833269868454576168)) (node (node (lf 26940786647049) (lf 7748434233061047418900) (lf 26940786647049) (lf 26940786647049)) (lf 12839492372788973043740) (lf 3539325) (lf 100067101294636))) (node (node (node (lf 10268778631) (lf 14362312790) (lf 10268778631) (lf 10268778631)) (node (lf 31339772796967) (lf 127550328602660) (lf 31339772796967) (lf 31339772796967)) (lf 1941613) (lf 13826023502)) (node (node (lf 5704458261) (lf 7305676339897124077576) (lf 5704458261) (lf 5704458261)) (node (lf 8486466157489704943750) (lf 8560199070791429079082) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 3162371) (lf 83571206127640)) (node (node (lf 990878240020267148) (lf 8560054939110678544396) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 64327135158293) (lf 1044956066809086008) (lf 64327135158293) (lf 64327135158293)) (lf 3440975) (lf 819747497601056808)) (node (node (lf 1400875) (lf 7453376399873705295892) (lf 1400875) (lf 1400875)) (lf 843877) (lf 981891931351760920) (lf 927836088755142700)))) (node (node (node (node (lf 1138823) (lf 102266795671606) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 8707908119275567382548) (lf 26941055082509) (lf 26941055082509)) (lf 1876069) (lf 92369916067880)) (node (node (lf 1155085) (lf 1098969576328912934) (lf 1155085) (lf 1155085)) (node (lf 11585104751532957843482) (lf 1062963868517138468) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 13577312605488510992464) (lf 13087211632)) (node (node (lf 14429659287) (lf 1044909887320424456) (lf 14429659287) (lf 14429659287)) (node (lf 1053955576127045770) (lf 990899676335603760) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 3391773) (lf 819740898920677404)) (node (node (lf 3020234789) (lf 936830091722522644) (lf 3020234789) (lf 3020234789)) (node (lf 14430134423) (lf 9003056054142271029322) (lf 14430134423) (lf 14430134423)) (lf 3162467) (lf 11275206696))) (node (node (node (lf 4630618117) (lf 102262098165818) (lf 4630618117) (lf 4630618117)) (node (lf 11745443982) (lf 909820588183601188) (lf 11745443982) (lf 11745443982)) (lf 7047274535) (lf 107213927415852)) (node (node (lf 1433743) (lf 7231790284410349322248) (lf 1433743) (lf 1433743)) (node (lf 614467) (lf 1098969576328527910) (lf 614467) (lf 614467)) (lf 134706416615636) (lf 774702705234247704)) (node (node (lf 10268876937) (lf 6272559594774731063308) (lf 10268876937) (lf 10268876937)) (node (lf 1712209) (lf 1098993765584617520) (lf 1712209) (lf 1712209)) (lf 3244337) (lf 10469965852)) (node (node (lf 1384489) (lf 81367618945044) (lf 1384489) (lf 1384489)) (lf 1810525) (lf 3277173) (lf 981877085260431400))) (node (node (node (lf 11208302727) (lf 8053850184) (lf 11208302727) (lf 11208302727)) (node (lf 1089973376418857106) (lf 134148203610148) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 15638249700) (lf 107214598537270)) (node (node (lf 10403094675) (lf 936823494652755976) (lf 10403094675) (lf 10403094675)) (node (lf 1026937276495052932) (lf 909820588183715882) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8255135803) (lf 10201137176)) (node (node (lf 1286173) (lf 909804095509135372) (lf 1286173) (lf 1286173)) (node (lf 102158438020456222074355730) (lf 891820483057057848) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 3211591) (lf 774711501327269928)) (node (node (lf 57727112224777) (lf 882786895388934164) (lf 57727112224777) (lf 57727112224777)) (lf 121510666338460) (lf 3539327) (lf 954857684640268332))) (node (node (node (lf 11342520453) (lf 917600) (lf 11342520453) (lf 11342520453)) (node (lf 100617260679318) (lf 990899676335603748) (lf 100617260679318) (lf 100617260679318)) (lf 13429788193594314407980) (lf 1335408)) (node (node (lf 86321931657349) (lf 8707628889501600137224) (lf 86321931657349) (lf 86321931657349)) (node (lf 57729796874311) (lf 8117513241818613563434) (lf 57729796874311) (lf 57729796874311)) (lf 3285391) (lf 6862945485923151052828)) (node (node (lf 221199) (lf 936825693676109836) (lf 221199) (lf 221199)) (node (lf 64327135043605) (lf 8707755023276515573828) (lf 64327135043605) (lf 64327135043605)) (lf 3293521) (lf 837761894499958824)) (node (node (lf 102816082665643) (lf 7748542319452104507412) (lf 102816082665643) (lf 102816082665643)) (lf 106994141370981130044981282) (lf 107212585271320) (lf 963864885774172204)))) (node (node (node (node (lf 1204363) (lf 100063074910262) (lf 1204363) (lf 1204363)) (node (lf 11068262641749675245580) (lf 91262686642212) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 7047258149) (lf 92369916395560)) (node (node (lf 9887652997285959254020) (lf 1098976173398679602) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 102816351084699) (lf 1098993765584617508) (lf 102816351084699) (lf 102816351084699)) (lf 7986896947) (lf 85772107743256)) (node (node (lf 14429642887) (lf 8707754990291166740488) (lf 14429642887) (lf 14429642887)) (node (lf 61028331806795) (lf 936857579513495600) (lf 61028331806795) (lf 61028331806795)) (lf 3178789) (lf 102265050841116)) (node (node (lf 88859811084653856798556166) (lf 1062930883167944724) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1753300) (lf 9003002014245277368400) (lf 1753300) (lf 1753300)) (lf 3211625) (lf 927833888658145320))) (node (node (node (lf 9463472261) (lf 102262098362426) (lf 9463472261) (lf 9463472261)) (node (lf 62125695688745) (lf 1062942977795899428) (lf 62125695688745) (lf 62125695688745)) (lf 15503777959) (lf 11678277678)) (node (node (lf 13892968591) (lf 8117233999950018412552) (lf 13892968591) (lf 13892968591)) (node (lf 1663171) (lf 9002920926362240368678) (lf 1663171) (lf 1663171)) (lf 134706416615636) (lf 95667712540696)) (node (node (lf 6107144219) (lf 7453151215494289850380) (lf 6107144219) (lf 6107144219)) (node (lf 62128917192777) (lf 1099005860212703280) (lf 62128917192777) (lf 62128917192777)) (lf 3359035) (lf 85769423945756)) (node (node (lf 57727112241189) (lf 945837291111579668) (lf 57727112241189) (lf 57727112241189)) (lf 68725718605909) (lf 3424633) (lf 92367030714408))) (node (node (node (lf 11208417415) (lf 8322482248) (lf 11208417415) (lf 11208417415)) (node (lf 3422855189) (lf 936846584397053988) (lf 3422855189) (lf 3422855189)) (lf 15638233256) (lf 107214866939962)) (node (node (lf 14161207443) (lf 1062924286098178056) (lf 14161207443) (lf 14161207443)) (node (lf 56630687948871) (lf 7674728333653995716650) (lf 56630687948871) (lf 56630687948871)) (lf 1711436586065756252) (lf 113259898847256)) (node (node (lf 86322065875085) (lf 1044912086343516172) (lf 86322065875085) (lf 86322065875085)) (node (lf 8929206032956583854226) (lf 1098986069003108408) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3490121) (lf 6862972514117985091624)) (node (node (lf 57728185999369) (lf 1044916484390191124) (lf 57728185999369) (lf 57728185999369)) (lf 778331) (lf 878297595049787416) (lf 113261241024556))) (node (node (node (lf 2885787659) (lf 1015920) (lf 2885787659) (lf 2885787659)) (node (lf 100617260679318) (lf 990900775847247908) (lf 100617260679318) (lf 100617260679318)) (lf 130307833233580) (lf 113262784872526)) (node (node (lf 7822122132367603810436) (lf 891787497708060680) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 44535120437257) (lf 990889780730806320) (lf 44535120437257) (lf 44535120437257)) (lf 3211529) (lf 7895963154052764991516)) (node (node (lf 1269903) (lf 1062926485121597452) (lf 1269903) (lf 1269903)) (node (lf 14832804037) (lf 8560235113882099269700) (lf 14832804037) (lf 14832804037)) (lf 3342675) (lf 837761896110571560)) (node (node (lf 6862972516324592599178) (lf 9002920916466635718676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1876163) (lf 878301993364799516) (lf 94566053969964))))) (node (node (node (node (node (lf 155659) (lf 95665565270062) (lf 155659) (lf 155659)) (node (lf 1417261) (lf 9002947938064399990804) (lf 1417261) (lf 1417261)) (lf 1892515) (lf 107212853674012)) (node (node (lf 11476770955) (lf 8322482288) (lf 11476770955) (lf 11476770955)) (node (lf 66524279136281) (lf 990902974870536228) (lf 66524279136281) (lf 66524279136281)) (lf 7584211023) (lf 117660831187030)) (node (node (lf 1237015) (lf 1062924286098276360) (lf 1237015) (lf 1237015)) (node (lf 12175256455500754599946) (lf 114354578456624) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3244301) (lf 756690507627036700)) (node (node (lf 6509830169) (lf 9003001976861882023948) (lf 6509830169) (lf 6509830169)) (node (lf 16443416725) (lf 9002947965552190685254) (lf 16443416725) (lf 16443416725)) (lf 3375457) (lf 954855485617012776))) (node (node (node (lf 1089541) (lf 12214829110) (lf 1089541) (lf 1089541)) (node (lf 129753983303820) (lf 990883183660941348) (lf 129753983303820) (lf 129753983303820)) (lf 15906709733) (lf 878301994438541356)) (node (node (lf 11610988677) (lf 1099005860212703327) (lf 11610988677) (lf 11610988677)) (node (lf 12483657884) (lf 1099008059235991588) (lf 12483657884) (lf 12483657884)) (lf 16309182643) (lf 756688305114120216)) (node (node (lf 10330428900450345598996) (lf 9002956938666584981512) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 114912858267791) (lf 1062960569982206000) (lf 114912858267791) (lf 114912858267791)) (lf 3162407) (lf 85769960620060)) (node (node (lf 127005875314855) (lf 9002758786880050085908) (lf 127005875314855) (lf 127005875314855)) (node (lf 51133398278219) (lf 9003056058540317540434) (lf 51133398278219) (lf 51133398278219)) (lf 3309933) (lf 954855486422417448))) (node (node (node (lf 13221666949) (lf 786504) (lf 13221666949) (lf 13221666949)) (node (lf 3959873587) (lf 108856349163556) (lf 3959873587) (lf 3959873587)) (lf 66528037642281) (lf 107214598111286)) (node (node (lf 9530605704) (lf 765686706262540296) (lf 9530605704) (lf 9530605704)) (node (lf 97926681115941660810297348) (lf 93462246850602) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 66528306077753) (lf 819738699897421848)) (node (node (lf 14698127515) (lf 9002677717688710758412) (lf 14698127515) (lf 14698127515)) (node (lf 1728595) (lf 8117459203021131530290) (lf 1728595) (lf 1728595)) (lf 3350935) (lf 6862963506918730334248)) (node (node (lf 57728185999399) (lf 7231925398996240449556) (lf 57728185999399) (lf 57728185999399)) (lf 68725987057693) (lf 3375485) (lf 7822203208151649861676))) (node (node (node (lf 9740205152082650513412) (lf 14228062292) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7852204053) (lf 108856349229092) (lf 7852204053) (lf 7852204053)) (lf 15906726091) (lf 10939662408)) (node (node (lf 1220629) (lf 8707610875103090622472) (lf 1220629) (lf 1220629)) (node (lf 963883583311200390) (lf 9002902914162754109482) (lf 963883583311200390) (lf 963883583311200390)) (lf 974959) (lf 10201563160)) (node (node (lf 10537312397) (lf 7231889365801174908940) (lf 10537312397) (lf 10537312397)) (node (lf 51132995624981) (lf 1044949469739221048) (lf 51132995624981) (lf 51132995624981)) (lf 3293515) (lf 783718702192640040)) (node (node (lf 127554691580040) (lf 8117450179329202356244) (lf 127554691580040) (lf 127554691580040)) (lf 1585320401457348640) (lf 927848735823216664) (lf 11543642156)))) (node (node (node (node (lf 1204357) (lf 11677925422) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 8560280123490093989908) (lf 24741897609229) (lf 24741897609229)) (lf 1990851) (lf 819747502097350696)) (node (node (lf 13624369291) (lf 1098953083654496264) (lf 13624369291) (lf 13624369291)) (node (lf 66524279021593) (lf 945870276460675108) (lf 66524279021593) (lf 66524279021593)) (lf 62129722695729) (lf 119859854639194)) (node (node (lf 10268893331) (lf 882780298319167496) (lf 10268893331) (lf 10268893331)) (node (lf 129207314800843) (lf 891820483057057840) (lf 129207314800843) (lf 129207314800843)) (lf 3408153) (lf 783712101901647900)) (node (node (lf 1368227) (lf 882786895388770324) (lf 1368227) (lf 1368227)) (node (lf 12618104422856248672278) (lf 9003074066341757288518) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3490145) (lf 92367298822184))) (node (node (node (lf 4630585349) (lf 100063880609846) (lf 4630585349) (lf 4630585349)) (node (lf 91277957943850287122137102) (lf 93462246801444) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 15906676933) (lf 107213927219244)) (node (node (lf 5301985295) (lf 666607514057605128) (lf 5301985295) (lf 5301985295)) (node (lf 1597507) (lf 936839987327270950) (lf 1597507) (lf 1597507)) (lf 8121131093) (lf 6420241640352802766872)) (node (node (lf 84122774184073) (lf 9003056017858387312648) (lf 84122774184073) (lf 84122774184073)) (node (lf 114363102478478) (lf 1098992666072973360) (lf 114363102478478) (lf 114363102478478)) (lf 3375405) (lf 119857237147676)) (node (node (lf 8486285992611741450374) (lf 8707628896098669903892) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 120960977617050) (lf 3457393) (lf 963862685677174824))) (node (node (node (lf 4765048839) (lf 113257751363656) (lf 4765048839) (lf 4765048839)) (node (lf 837769598262853778) (lf 120952453464100) (lf 837769598262853778) (lf 837769598262853778)) (lf 108807751456828358694338600) (lf 107214598307894)) (node (node (lf 5570207763) (lf 882780298319003656) (lf 5570207763) (lf 5570207763)) (node (lf 116561454579844) (lf 936842186350526506) (lf 116561454579844) (lf 116561454579844)) (lf 1693419988130267192) (lf 837753098406936600)) (node (node (lf 14698111115) (lf 76969572335628) (lf 14698111115) (lf 14698111115)) (node (lf 102157552558725185994768402) (lf 9002956961756329164850) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3227973) (lf 7822194198753371848744)) (node (node (lf 57727649128485) (lf 8560090972305744085012) (lf 57727649128485) (lf 57727649128485)) (lf 121510733455517) (lf 3359103) (lf 7822239236948668891180))) (node (node (node (lf 11342520455) (lf 14630518874) (lf 11342520455) (lf 11342520455)) (node (lf 93696104730989123407855638) (lf 129749620293668) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 68727060930605) (lf 14227767331)) (node (node (lf 5704491029) (lf 7453250292487068925960) (lf 5704491029) (lf 5704491029)) (node (lf 44535120453701) (lf 9002920928561263624234) (lf 44535120453701) (lf 44535120453701)) (lf 3187075) (lf 6346436651858344083484)) (node (node (lf 270359) (lf 8707628891700623392780) (lf 270359) (lf 270359)) (node (lf 64327672045637) (lf 1062977062656868408) (lf 64327672045637) (lf 64327672045637)) (lf 3457359) (lf 819747498674798632)) (node (node (lf 32438747504683) (lf 8560181044298291658772) (lf 32438747504683) (lf 32438747504683)) (lf 876645) (lf 107212585041944) (lf 954857685445673004)))) (node (node (node (node (lf 1204359) (lf 837769594302578742) (lf 1204359) (lf 1204359)) (node (lf 59926672416805) (lf 9003056024455457079316) (lf 59926672416805) (lf 59926672416805)) (lf 7315726437) (lf 11275624488)) (node (node (lf 9887652997285959254020) (lf 1098971775352168490) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12550824107) (lf 1098992666072973348) (lf 12550824107) (lf 12550824107)) (lf 13577312605488510795824) (lf 13087244400)) (node (node (lf 12282159251) (lf 1098953083654176776) (lf 12282159251) (lf 12282159251)) (node (lf 1053962173196812426) (lf 1044942872669356080) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 3490077) (lf 100066027552796)) (node (node (lf 88255274378863047984037892) (lf 945837291111481364) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14430036119) (lf 9003074068540780544074) (lf 14430036119) (lf 14430036119)) (lf 3309923) (lf 11275272232))) (node (node (node (lf 2483200005) (lf 102262635036730) (lf 2483200005) (lf 2483200005)) (node (lf 11745411214) (lf 936842186350477348) (lf 11745411214) (lf 11745411214)) (lf 6912794663) (lf 819750800632234030)) (node (node (lf 1695887) (lf 7305577260705321746440) (lf 1695887) (lf 1695887)) (node (lf 680003) (lf 1044926379994841126) (lf 680003) (lf 680003)) (lf 16443654372) (lf 774702706307989528)) (node (node (lf 84122707067016) (lf 666609713886167052) (lf 84122707067016) (lf 84122707067016)) (node (lf 53331750412361) (lf 1044956066809086000) (lf 53331750412361) (lf 53331750412361)) (lf 3359031) (lf 10469998620)) (node (node (lf 26940786663461) (lf 882786895388868628) (lf 26940786663461) (lf 26940786663461)) (lf 53332555817045) (lf 3252619) (lf 92366493712424))) (node (node (node (lf 13355786375) (lf 8322285640) (lf 13355786375) (lf 13355786375)) (node (lf 3825623077) (lf 882803388063301668) (lf 3825623077) (lf 3825623077)) (lf 128108541542568) (lf 954870335869190202)) (node (node (lf 12013707411) (lf 945830694041714696) (lf 12013707411) (lf 12013707411)) (node (lf 1630279) (lf 1062942977796014122) (lf 1630279) (lf 1630279)) (lf 68727732084845) (lf 83570400493592)) (node (node (lf 51129237020685) (lf 936825693676011532) (lf 51129237020685) (lf 51129237020685)) (node (lf 120410953392339) (lf 936856480001851448) (lf 120410953392339) (lf 120410953392339)) (lf 3342663) (lf 774711502401011752)) (node (node (lf 31339370061833) (lf 891794094777892884) (lf 31339370061833) (lf 31339370061833)) (lf 14832844956) (lf 878287699444989976) (lf 94564443029548))) (node (node (node (lf 11342651529) (lf 983136) (lf 11342651529) (lf 11342651529)) (node (lf 12282380454) (lf 1044942872669356068) (lf 12282380454) (lf 12282380454)) (lf 13429788191944845590572) (lf 1597560)) (node (node (lf 117108525703317) (lf 801715503818473480) (lf 117108525703317) (lf 117108525703317)) (node (lf 44535120453641) (lf 8707908131370195288106) (lf 44535120453641) (lf 44535120453641)) (lf 3293443) (lf 756690504137375772)) (node (node (lf 778263) (lf 1044912086343614476) (lf 778263) (lf 778263)) (node (lf 14832804051) (lf 9002902928456405270596) (lf 14832804051) (lf 14832804051)) (lf 3162451) (lf 102265856147496)) (node (node (lf 102815948431499) (lf 8117477200926966628372) (lf 102815948431499) (lf 102815948431499)) (lf 1892581) (lf 878294296783290396) (lf 94565516967980)))) (node (node (node (node (lf 1335435) (lf 100063611781174) (lf 1335435) (lf 1335435)) (node (lf 11611234445) (lf 91263223513124) (lf 11611234445) (lf 11611234445)) (lf 7852630117) (lf 92366493474856)) (node (node (lf 1206988891270258692) (lf 134148203995192) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 102816283967642) (lf 1044956066809085988) (lf 102816283967642) (lf 102816283967642)) (lf 8255332403) (lf 702645112269930520)) (node (node (lf 14429905047) (lf 9002902895471056437256) (lf 14429905047) (lf 14429905047)) (node (lf 43435743043599) (lf 990900775847247920) (lf 43435743043599) (lf 43435743043599)) (lf 3195173) (lf 10469572636)) (node (node (lf 88859811120682653817520134) (lf 1098959680723779604) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14363033752) (lf 9003056057440805912656) (lf 14363033752) (lf 14363033752)) (lf 3309929) (lf 927833889731887144))) (node (node (node (lf 10000343173) (lf 102262635233338) (lf 10000343173) (lf 10000343173)) (node (lf 62125695672361) (lf 1098971775351734308) (lf 62125695672361) (lf 62125695672361)) (lf 1908841) (lf 963877534318641198)) (node (node (lf 9597722761) (lf 8559955857719852957704) (lf 9597722761) (lf 9597722761)) (node (lf 1728707) (lf 8560226090190170095654) (lf 1728707) (lf 1728707)) (lf 16443539668) (lf 783709904489005080)) (node (node (lf 6107389979) (lf 7674512144379207122956) (lf 6107389979) (lf 6107389979)) (node (lf 12396716473473078771784) (lf 1099008059235991600) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 3391803) (lf 85769960816668)) (node (node (lf 31339370061863) (lf 990873288056373268) (lf 31339370061863) (lf 31339370061863)) (lf 51133398294557) (lf 3449251) (lf 92367299149864))) (node (node (node (lf 13355901063) (lf 13825212494) (lf 13355901063) (lf 13355901063)) (node (lf 7852154917) (lf 1044932977064558628) (lf 7852154917) (lf 7852154917)) (lf 1925227) (lf 107214866972730)) (node (node (lf 12013756563) (lf 1098953083654012936) (lf 12013756563) (lf 12013756563)) (node (lf 98531217785703672605851654) (lf 8560172049193664806954) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1711436586065690716) (lf 116558433779736)) (node (node (lf 10537361557) (lf 1062926485121433612) (lf 10537361557) (lf 10537361557)) (node (lf 8929206034056095482002) (lf 936857579513495608) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3162443) (lf 783718698971414568)) (node (node (lf 128104447402121) (lf 1062930883168108564) (lf 128104447402121) (lf 128104447402121)) (lf 778327) (lf 878301993096364056) (lf 116559775957036))) (node (node (node (lf 5033271307) (lf 1015928) (lf 5033271307) (lf 5033271307)) (node (lf 3825655849) (lf 1044943972181000228) (lf 3825655849) (lf 3825655849)) (lf 130307833233580) (lf 113262784905294)) (node (node (lf 954848893111279762) (lf 909801896485978120) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 57729259970569) (lf 1044932977064558640) (lf 57729259970569) (lf 57729259970569)) (lf 3227913) (lf 8043537106642709839900)) (node (node (lf 1237135) (lf 1098955282677432332) (lf 1237135) (lf 1237135)) (node (lf 16443482325) (lf 9002956971651933814852) (lf 16443482325) (lf 16443482325)) (lf 3359063) (lf 837761897184313384)) (node (node (lf 8633913991695816810658) (lf 7748569341049868779540) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 1876131) (lf 878304192388087836) (lf 819750794525327406))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 95665833705518) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 8117513229723985657876) (lf 26941055131685) (lf 26941055131685)) (lf 1990891) (lf 107212853706780)) (node (node (lf 13624254603) (lf 74771018940424) (lf 13624254603) (lf 13624254603)) (node (lf 3825541145) (lf 1044946171204288548) (lf 3825541145) (lf 3825541145)) (lf 7584210991) (lf 117660831383638)) (node (node (lf 3691192343) (lf 1098953083654111240) (lf 3691192343) (lf 3691192343)) (node (lf 12175328513094792527882) (lf 127550328602672) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3293453) (lf 94568469331996)) (node (node (lf 303139) (lf 8707908114877520871436) (lf 303139) (lf 303139)) (node (lf 134704470204565) (lf 9003002008747719229510) (lf 134704470204565) (lf 134704470204565)) (lf 3408225) (lf 92365419773992))) (node (node (node (lf 872488965) (lf 981884782378696758) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 1044926379994693668) (lf 1433647) (lf 1433647)) (lf 16443580645) (lf 11544059948)) (node (node (lf 11611119757) (lf 5460866824533992112136) (lf 11611119757) (lf 11611119757)) (node (lf 516155) (lf 765703199339659302) (lf 516155) (lf 516155)) (lf 2007157) (lf 92369177608216)) (node (node (lf 10330428896601853558792) (lf 8560280116893024223240) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 113813078204559) (lf 1098989367538040880) (lf 113813078204559) (lf 113813078204559)) (lf 3227943) (lf 85770229055516)) (node (node (lf 100617059360903) (lf 6567806583544469602324) (lf 100617059360903) (lf 100617059360903)) (node (lf 121510733373595) (lf 9003056064037875679324) (lf 121510733373595) (lf 121510733373595)) (lf 3342701) (lf 954855487496159272))) (node (node (node (lf 1105927) (lf 917576) (lf 1105927) (lf 1105927)) (node (lf 102816619585683) (lf 111055640854564) (lf 102816619585683) (lf 102816619585683)) (lf 62129453998121) (lf 13087719478)) (node (node (lf 13959807116) (lf 74770012209160) (lf 13959807116) (lf 13959807116)) (node (lf 11953940565910645915652) (lf 882798990016774186) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1693419988264583272) (lf 100065759117336)) (node (node (lf 12550627475) (lf 747674506507878412) (lf 12550627475) (lf 12550627475)) (node (lf 50033618231379) (lf 9002902918560800620594) (lf 50033618231379) (lf 50033618231379)) (lf 3547567) (lf 774711499716657192)) (node (node (lf 57727112241161) (lf 7305712375291212873748) (lf 57727112241161) (lf 57727112241161)) (lf 68725718556701) (lf 3391869) (lf 783720901215895596))) (node (node (node (lf 79791760605869319544422404) (lf 14228095060) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7852040213) (lf 114354578456612) (lf 7852040213) (lf 7852040213)) (lf 15906726059) (lf 13087211592)) (node (node (lf 1946361877) (lf 765686706665242632) (lf 1946361877) (lf 1946361877)) (node (lf 1035941177349128326) (lf 7674755355251759988778) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974943) (lf 83570400690200)) (node (node (lf 14832345237) (lf 7305676342096147333132) (lf 14832345237) (lf 14832345237)) (node (lf 64327135158341) (lf 1098992666072973368) (lf 64327135158341) (lf 64327135158341)) (lf 3342667) (lf 783718702461075496)) (node (node (lf 127554691580040) (lf 8560172037099036901396) (lf 127554691580040) (lf 127554691580040)) (lf 12986944728738600452128) (lf 963859940656201752) (lf 11543707692)))) (node (node (node (node (lf 1335429) (lf 11677958190) (lf 1335429) (lf 1335429)) (node (lf 59926403964965) (lf 8707854076080038838292) (lf 59926403964965) (lf 59926403964965)) (lf 1990819) (lf 878301994170105896)) (node (node (lf 13624500363) (lf 1098959680724262932) (lf 13624500363) (lf 13624500363)) (node (lf 1531963) (lf 990906273405468708) (lf 1531963) (lf 1531963)) (lf 62129722499121) (lf 13087146080)) (node (node (lf 10268893319) (lf 891787497708126216) (lf 10268893319) (lf 10268893319)) (node (lf 120410416439435) (lf 936856480001851440) (lf 120410416439435) (lf 120410416439435)) (lf 3424537) (lf 95667980976156)) (node (node (lf 1400995) (lf 891794094777729044) (lf 1400995) (lf 1400995)) (node (lf 12618104422856248573974) (lf 9002956974950468698186) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3514795) (lf 113260972589096))) (node (node (node (lf 1409392645) (lf 12482838586) (lf 1409392645) (lf 1409392645)) (node (lf 96218744414351) (lf 882798990016725028) (lf 96218744414351) (lf 96218744414351)) (lf 16443547845) (lf 94568939651116)) (node (node (lf 1171595) (lf 6567707497755597504520) (lf 1171595) (lf 1171595)) (node (lf 565315) (lf 1044926379994775590) (lf 565315) (lf 565315)) (lf 8389566549) (lf 774702703623634968)) (node (node (lf 10268893333) (lf 9003074032256896827400) (lf 10268893333) (lf 10268893333)) (node (lf 114363102445710) (lf 990907372917112880) (lf 114363102445710) (lf 114363102445710)) (lf 3359023) (lf 10469769244)) (node (node (lf 8486322021408760414342) (lf 9002776801278559600660) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 120960977551514) (lf 3482023) (lf 963862687556223016))) (node (node (node (lf 9597689991) (lf 981901273039798344) (lf 9597689991) (lf 9597689991)) (node (lf 1089973376620322978) (lf 127550328537124) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 108807751488355205487591464) (lf 107214598438966)) (node (node (lf 5570224147) (lf 891787497707962376) (lf 5570224147) (lf 5570224147)) (node (lf 125357547602052) (lf 1044928579018031146) (lf 125357547602052) (lf 125357547602052)) (lf 8389615707) (lf 102264782405656)) (node (node (lf 14698373275) (lf 882782497342259212) (lf 14698373275) (lf 14698373275)) (node (lf 102158438002440724053245970) (lf 9003056040948131495986) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3342661) (lf 7895981175048344272936)) (node (node (lf 31338833158153) (lf 8707664924895688933396) (lf 31338833158153) (lf 31338833158153)) (lf 14832845012) (lf 3383707) (lf 102266124582956))) (node (node (node (lf 92919001325703) (lf 14630649946) (lf 92919001325703) (lf 92919001325703)) (node (lf 93696104730989123407757334) (lf 891820483057057828) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 13429788193594314408036) (lf 1335392)) (node (node (lf 86321931657363) (lf 7674611221371986198536) (lf 86321931657363) (lf 86321931657363)) (node (lf 57729259987013) (lf 8560226092389193351210) (lf 57729259987013) (lf 57729259987013)) (lf 3195139) (lf 6420223628153316507676)) (node (node (lf 778273) (lf 76969572433932) (lf 778273) (lf 778273)) (node (lf 51132995510293) (lf 1099005860212703288) (lf 51132995510293) (lf 51132995510293)) (lf 3211601) (lf 819747499211669544)) (node (node (lf 90068884478223274941366282) (lf 8707754996888236507156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 876647) (lf 107212585173016) (lf 954857686519414828)))) (node (node (node (node (lf 1335431) (lf 12214403126) (lf 1335431) (lf 1335431)) (node (lf 59926672416781) (lf 9003074038853966594068) (lf 59926672416781) (lf 59926672416781)) (lf 7852597349) (lf 92369916264488)) (node (node (lf 1206980094170578948) (lf 114355585286192) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12550824091) (lf 990907372917112868) (lf 12550824091) (lf 12550824091)) (lf 13577312605488242360368) (lf 13087244408)) (node (node (lf 14429642899) (lf 8707745983091911983112) (lf 14429642899) (lf 14429642899)) (node (lf 1695823) (lf 1062957271447273520) (lf 1695823) (lf 1695823)) (lf 3522845) (lf 819740902141902876)) (node (node (lf 1368103) (lf 990873288056274964) (lf 1368103) (lf 1368103)) (node (lf 118211594469526) (lf 8707809073069113884752) (lf 118211594469526) (lf 118211594469526)) (lf 3342691) (lf 11275305000))) (node (node (node (lf 4630683653) (lf 12483035194) (lf 4630683653) (lf 4630683653)) (node (lf 26941189365801) (lf 990885382684229668) (lf 26941189365801) (lf 26941189365801)) (lf 15638257863) (lf 878301994572759086)) (node (node (lf 11745222795) (lf 7453151213295266594824) (lf 11745222795) (lf 11745222795)) (node (lf 1614019) (lf 8560172046994641551398) (lf 1614019) (lf 1614019)) (lf 16443654356) (lf 6862972505321892069400)) (node (node (lf 1269787) (lf 6567707499954620760076) (lf 1269787) (lf 1269787)) (node (lf 62127843434569) (lf 1098999263142838320) (lf 62127843434569) (lf 62127843434569)) (lf 3424567) (lf 927827291588378652)) (node (node (lf 31338833174565) (lf 909808493555744788) (lf 31338833174565) (lf 31338833174565)) (lf 68725987057755) (lf 3375481) (lf 92367030583336))) (node (node (node (lf 11208351879) (lf 8053981256) (lf 11208351879) (lf 11208351879)) (node (lf 3825623061) (lf 891810587452260388) (lf 3825623061) (lf 3825623061)) (lf 128108541542568) (lf 963877535123947578)) (node (node (lf 14161191059) (lf 990866690986508296) (lf 14161191059) (lf 14161191059)) (node (lf 47834058006599) (lf 7305793452179133595690) (lf 47834058006599) (lf 47834058006599)) (lf 68727329366109) (lf 83570937364504)) (node (node (lf 10478164982626875818004) (lf 945832893064970252) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 120410819158163) (lf 945863679390810168) (lf 120410819158163) (lf 120410819158163)) (lf 3424585) (lf 774711502937882664)) (node (node (lf 57728186064937) (lf 936830091722686484) (lf 57728186064937) (lf 57728186064937)) (lf 14832795804) (lf 756694357796782104) (lf 94565516771372))) (node (node (node (lf 756688309476966532) (lf 1015904) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12282380438) (lf 1062957271447273508) (lf 12282380438) (lf 12282380438)) (lf 13429788193594314358828) (lf 1597564)) (node (node (lf 117108257235077) (lf 74770549178376) (lf 117108257235077) (lf 117108257235077)) (node (lf 57729259986953) (lf 9003074050948594499626) (lf 57729259986953) (lf 57729259986953)) (lf 3318163) (lf 92369446043676)) (node (node (lf 86441664369572614215221262) (lf 1062926485121531916) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14295916741) (lf 9002947964452679057476) (lf 14295916741) (lf 14295916741)) (lf 3227987) (lf 7600896320263237877800)) (node (node (lf 102816082649227) (lf 8560199058696801173524) (lf 102816082649227) (lf 102816082649227)) (lf 1925349) (lf 878296495806578716) (lf 94566053838892)))) (node (node (node (node (lf 1597579) (lf 100063880216630) (lf 1597579) (lf 1597579)) (node (lf 15906218155) (lf 882796790993436708) (lf 15906218155) (lf 15906218155)) (lf 7315693637) (lf 92369916461096)) (node (node (lf 10537246859) (lf 1044942872669577284) (lf 10537246859) (lf 10537246859)) (node (lf 1532077) (lf 1098999263142838308) (lf 1532077) (lf 1532077)) (lf 7718199347) (lf 6346436649659320827928)) (node (node (lf 1253401) (lf 7748569334452799012872) (lf 1253401) (lf 1253401)) (node (lf 100949364644900102929432590) (lf 1044943972181000240) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3227941) (lf 927827290380369948)) (node (node (lf 100617059377319) (lf 6567788569145960087572) (lf 100617059377319) (lf 100617059377319)) (node (lf 1753240) (lf 9003074071839315427408) (lf 1753240) (lf 1753240)) (lf 3342697) (lf 927833890268758056))) (node (node (node (lf 13221568645) (lf 102262635364410) (lf 13221568645) (lf 13221568645)) (node (lf 11216124826914795126824) (lf 97859890708516) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 62129454243913) (lf 107214061436974)) (node (node (lf 14026924173) (lf 8707529810309797806088) (lf 14026924173) (lf 14026924173)) (node (lf 1613893) (lf 8117513239619590307878) (lf 1613893) (lf 1613893)) (lf 8121147479) (lf 783709905562746904)) (node (node (lf 10537361555) (lf 7748299120674179547148) (lf 10537361555) (lf 10537361555)) (node (lf 1513262256791076936) (lf 1044932977064607794) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 3440955) (lf 85769960947740)) (node (node (lf 26940786663433) (lf 1044916484390125588) (lf 26940786663433) (lf 26940786663433)) (lf 68725718605853) (lf 3506553) (lf 92367299215400))) (node (node (node (lf 13356032135) (lf 13825343566) (lf 13356032135) (lf 13356032135)) (node (lf 7852154901) (lf 1062947375842476068) (lf 7852154901) (lf 7852154901)) (lf 7315742795) (lf 589859)) (node (node (lf 14161240211) (lf 747672308155727880) (lf 14161240211) (lf 14161240211)) (node (lf 98531217821732469624815622) (lf 7453376411968333201450) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1711436585663037532) (lf 10201333784)) (node (node (lf 10537361549) (lf 1098955282677268492) (lf 10537361549) (lf 10537361549)) (node (lf 1744981) (lf 1044943972181000248) (lf 1744981) (lf 1744981)) (lf 3195211) (lf 7822203205952626606120)) (node (node (lf 11342758024) (lf 1098959680723943444) (lf 11342758024) (lf 11342758024)) (lf 778319) (lf 878304192119652376) (lf 117659287601196))) (node (node (node (lf 5033517067) (lf 8053981280) (lf 5033517067) (lf 5033517067)) (node (lf 3825655833) (lf 1062958370958917668) (lf 3825655833) (lf 3825655833)) (lf 15906717868) (lf 963886881576763476)) (node (node (lf 954846693886673028) (lf 936823494652854280) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 57729796874249) (lf 1098976173398310960) (lf 57729796874249) (lf 57729796874249)) (lf 3293449) (lf 756690505747988508)) (node (node (lf 10335993998) (lf 8707800028486463782924) (lf 10335993998) (lf 10335993998)) (node (lf 14832803989) (lf 9003002007648207601732) (lf 14832803989) (lf 14832803989)) (lf 3424599) (lf 837761897721184296)) (node (node (lf 8633859947400709554314) (lf 8117504222524730900500) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1925351) (lf 107212853280796) (lf 11677532206))))))
set_option maxRecDepth 524288 in
private def p17047 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5040114c5584e2094261dc3e9187604aa115c4890455314e278851c8aaf16242ab830098a30f141f14293827213441494c4f8ab2162a626c0f301de008a625c57f071d31261f48c3b0251311e02182cc988b148c2a74c3980ea3004605c17d02693026056831e980f02940508022980301d40624beb816203222e5c4dd0a2f145c2e54aa7840608922e9c11104f1174602981ac8b9f083c55345b38b660f8a2e6c439035916f621d82e888eb2f8c23a45ab8b7a12520b9c4d11816121c0f685ab17fa14ec0b9822a8b9302cc11945c797f605622e1c13902b1170604380a88b7b16c41f4417382e60a4a2d8c58d0b6116d621482ca8b6713742d7c5970b0d144e2958512809f013c028817e800f001c27a45ad86ce26d22cdc8ad06d623722a1c5430b21163e07084a504a5160e0c68c388ab700ac5f5409d805e0272081c2850205151e1088c08855f0abc600430b88c6301a158c2b10b3508ae155822a83df062c0f742df85660c2a154c2b105bd09be154826e833b06240ce419b8312066a116c2ab04590c1e159830685870abc16142c1855e0b02163c2af058d0d3e15a834e85bb0ac416e434b856a0d2a1a9c2b506a50d3615a834c8a87151c2a145398a8e14e2298c5470a6114562c785148a8b163c2ad45118b1e1442291c5450a4514262a285088a03151428040078b06001a2b9c5830ae5141e2c185068b5316bc2d6456d8b5e15b22acc5af0ab115fe2de857e8aaf16f42ab45978b92171a29ec5c90a7914662e785188afb173c2be45698b9e15a229dc5cf0a7514d62e785348b2b16a42d945818b5216022b8c5b50ae115862da85608a6716d429945058b6a14122b7c5c30add0fce2e083f289d7170427545758b8215d2274c5d309d1164e2e884e88a33173427443f38b260fca289c59707e513d62ca83f282ef14640bb400789ea001a277c4ef000d13ae275800687cf060c1ec83e70b0e1724289813902ae171c26884db0b0a173c29d825f05230a9c1484293854e0a4a1c6c3dd07190e3e1ee838e863f0f7c18f430585660c12184c2b306110c0e159830286a30ad41a84c4387b20f921f0c3d907c10f8e1ec83e285a70adc16942d1856e0b42610c18d18412ebe15b8bae97e30aec5f8413d854e04f25fac2bb17e931060218482977f10a45df4bc5808a2f120fdc18f03f507fe0c781fe83fb063c0fe42cd856e0b32165c2b705950c4615d8310835f06340d741b1831a06c2100c18f040109360c8824c84a30644128435d857a0d720d5c18d03550ba615c82e8849f064412742538322094a101c18f04050bae15c82ea85cf0ae417342e385720b8a172c2b905c90c4e15d8312862b0aec18a435b857a0d6a60cc18f18312f060218bc08acb01142b24c3f884e12d202bc0c900ae06b261ec12518771624287c5bd0a1d30e611981aa986f100425a45378b7a14da169c42d05a502de05c80b700450b1615782c4986b100c00c81ac9867044413b4c318272055a5bcc36b16f12dee1b9836b16f530be0a68c2d815e05fa28bc5470a2d0fa61ec83e885a300fc1684c2b822209ca614c3d907ca131c613c5890b7716f42dd4c2594222dfc1b48ba296332c644e183691665308e0bc81348a5715142954c2180a606ba60fc59d09ff160c27f4c1d807a04cc03b4c1b84f2044408c807697930ae421b82e68a5f2f242974c1988d2023c1004c178956136a60ac0a7018d07c60c5807b03e13026230818b00f630240f885290a05304e437887b076e21ca608c42b0969303e1be84b6976f10ec5db4c0d8166031a605c48708da1252604c07b17b9301e03f81ee980b1f8c236887684db0aa41364c0389f6152a600c02d0585092e0118bbb049609da5ffc11b004604fc0bf4bfd8b9e14ba5fdc58717f317242894bf7816603220d6c18d03592fd60438312976f06345db4bf381760cb25f8c087062916362c7858c89a701045e58022827b134c09e829097df02cc0624bed8116101420183ff0406051c0114beb83722fa60ca8be780ca2f9628e84fb8b8613ea033c11f00cd2f8617f8be097c7168c28f450b8afa173c2854be189160d025efc1d303292f76013809897b70fec1fa82e697b3117c2384bd7853205fa5eac54d0b4716d42d14bd3823a09da2aec55d0b82146a167c01f00160b3a096c12d02fd02760aa809c979f14442c785be82070aa408384c104de132c29a85cf0b6d03f6081800d01f911de15d8bce88e711dc1f6847297a3117c23a4bcf88d2023c1894bcd87de112a5e5c0d301a205fa5e4c5cf0b5515462e0855c89db13b42a84565856e1592294c5c10a512f1e2a9855e8af3044c0bf44f389e615e22cdc43105b913c6278859a8aa713c42a94bc5856e0e0c1664bc388ea15742e085a08acb10bc2b24bc1856e10a41674565870e0b4227bc4f70ac92efe1c18bbd856e0b42292c5c10a49120e15b82ce8237045c08d802288ff120c1fb847e9777046408a80229773043c0868022976f017c0d745c58a76173c2e244bd80da01cc01144b7897a0fe425b496392da258c10c8ad092db0854109820712d9252e4a58a51042228aa5dacaa514a6085c4af4195830e0652124c18d080209240d84bb386760cdc42e4bb180ae016c0bf4baf80860b4a5d6c0410201229e5d688a7004e00ac49848a7975a22b401888a6975b00a401780351151) (ReplayFast.packedGroup 6 0x2f9c49c42df85ce0ba41c5839505be24ec18a83a7060b0c9c0bf42df862e15d42a8849908be0f3c1d182df000a0d4a108c45f091611c2003c3f708260fd4012800d0016002415a8cf1000e07c41088943126225140c38499051e146c27685510aea0c1449d845f07e610c449c82e705d20c5c1c5834f000a0c1a182c31506260e8c18b834b19020e2c1748938851f074c1fc841304ba065449b820f087e24ca108c3f907ee104c1fa828f142e266c1088ae513dd08460e9849905ce0ba418b838b04ba273c22083050a3627e42ba821106290c1603e81d30882146c2a8830507460e941e78a0e8883065410689ad087f0a54129428f87ee104c1fa82b50a8e0a3c4ce899309322b944c782e700260c5c4c8845f16c6210c33684f709ea1104432428f8a8e074c10c81950a3613b41478a0505b227ec1898321062e32044f842d983a608640ca82b18a42141c275428f83a608640ca851f0b46146c0c382b509320a3c16c8ae505610b6622f83f308e210fc42142b18932074c10c81950a42141c28d857513d60ba41c5834f000a0262147c49903a608640ca851b0aea13b418a831307460c5c1a8834b00060e2c17482b104c62752108c3a3069507c645688c100f7098c458400787f20fdc20983f5004a00340058009019a01ec24c821104ce236c45480070af614ac12f88c904a60a3c14a81f11189001e15a834f06a20e2c1d182e9062a233c468843100fa117c421866d05b2001a108c94d0422099c24c80cd14be097c1fa8b610aee158452c4c8188620bdc02582dc94b3151c52d83f510860bdc52b82e700260c5c52c8b6380fa117c1834b61869e0e2c1748ae514ad297e12f8a5e969310c417b8cda84230fd41338499019a0fe41328253042215ec1a7838b05d22b945324211851e14ac53681f1052a28b20f8c461042207c2572c2f7108529862198c80929b099c132894c80f701ec4bec95f04c225f251ec2ff0916112a03dc07b154a09845b8407b80f6237448ac261122913ae03e809880f70fe41fb841307ea0034004807b0a8e2a54066884305ee2a0417382e906420c5c1c58a8b00fa117c183856309e60d3c24f84eb14c1151e17f884289d7094c14782950a8e28f203dc0cd004a002c00481870432074c0ca82610a3615442ba825b00f600040258b6105ce0ba418b838b069e0d341f883a3062a0c1c5b1407b8aea13b4012800d0016002415a84eb00f601f45a4825310860bdc57282e907160d341d1831516c52b9614a8ae49693002c0048b49062a0c4c1d18317069a0e2c1748b4705630bdc1584cf1978633c4679caa304c22dba678c26704ca29aa5e1ca151332098c4ed401387ee0fd419082e700260c4a293c07d08be2f0c183423f833608fc299852699df01040808ced803602a2675c1b5032914fe2dd853e99d300ec0544ce78a4a066a672c46108e1338e10c819499c30e941844be397c611c266dc04b19b5337e0328c1f08953376248844a99b70c6416e4cd98862112a5e3cbc7060d0b1601682c518060192662c1fd198a07ea66bc3ff08f133560848c8d19a72f3c0924cd1880e12d2667c07b01312f9e17b804b17cd3336234808f0405332e246844a9993118c1834be587fe0c4a2a9cbe5032913be2a984ee998f10ec02f81b0998b0ffc00981b0998711945f84cc187220ba265fc07d0a42141c04d4477864211da65ec05505d132ee21782ca997310a46594bbf808a2efa282c5050a3d32de04281fa996b10bc1c082d0996700fc2414cb180a606aa657c2a709a21462160c03905823116622819486b31004173835896cf063c0c6823086b30d641cb44dd89a213724ebc9d716ce099c5334cad897e131a655c4bf02120e3a654c0af0162008a09fc141027e329e038806b0045329609c84d1052107b60f6829282b30f140ac438d821212fc1c64ca3963e0bc458a4ca1967224ac0e58aa09937073c52744df8b5e137a2c8c591193629ac0e58b06993707640e98a408b2323dc48981cd119514e61f48c9b0a721642269c085031e134a39cc33b066a1ce264fc3390e4532760c1813b0772171e2e38c4281bf0a1406f4c9b850a041c260826e9933326410c8217149d32664ba821512b525be64c896f042a253264cc219042e29024bdc97b042629b24c3caa11672084c4c34c97980a21ca614c4a91851325622187be992711b426f4c91823a0e5a647c4cf0b6504a60c28128991b12fc26440df820e312206dc0df01b605fa645c355073d322601f8076990f0cc41a14c558016004c03b4c49830a3122124c24918a9316e62d81fe990b021425cc46703fd116e43a88790676212222cc4a30971069e22c83f508b502e605c81a70469320e07880f700453206024819c98ff087c23f41938326294263ec0e70302055a63dc0e7048a31be2688139052231bc0ab427390ea0f143994115822a09ca2b6c56d0b1531e61e0818518e931de06a824c98eb310c2d784da98e70af415d83aa989702ec11a456b989615aa638c14902fd31be28a85408b9704e426885cb02b105de287817698db0124219800687cf0f141f34c6b85aa0c02634c19f046a05f413c4c67817608ca632c5090a9d318e278854a98c300f4027802298bf05ec0644c5d807e0b3262dc469065915fe2bf85888afb15f42c283e898b304fc0a084bc97ff028c5ff4c57827e)) (q (ReplayFast.packedGroup 6 0x324a540c38b073d28b61d0839f06ea0e5a415c20b14591ba60a384bc837b075c0de8a268d931ba414582810d911ba6415827f0dd1016e02d81ae92bb07540de88c2929325244ae4a5786f60b324c7ca81131e097c52b4c5180a20e5a405c793046e202a627c03b17a12556549821712a930f6236884a90071d743c4823710051d7611c823d0eb930ee02f81ac8b4b16943c44c3988da1e5a53fcc3914fe082c51c82f71461257651d820912b930e646d88c5841623124a4c2170416252251ac21111b924b6549820b1469247648e892d05de246260fc14f028a0a92601c05d072a0ba25f0c29704a514de0c284c1020e0fa42c4850f0a6e16ec136812504be1322499c9e7126628525efc4ab099129960c283e894c7298c53288ca8d5b1ab411d869e976b2f7c2478bb497bf2a842488a9297bb0dec6234bd18106057c0544a7f954229fc46d4bb5891a2a42162c04b058929961788a648e971d2c5da87469787313c1f442a98a9213b41544bb585ae1d3a53fc2f714fd2ea60738b9d987a0fa25cdcbcb01f12e560be80c496e70bdc17e8b72971b307c03244f589ea0fa25c2c4c109950abe01682ae96c301545e442af80ca300c15745a9984e0fa2249c58b0b52124a5a8c7550eae110c3a34b4f82f603125a5c0d904a12d1e02a82e685930b241614ae5830a30ea125c40d049512c620e84b0947b105451e409b882a026a545c3b7191d092602d8248930f32644c34159830605622f4c1830bd129860188ce294bf00cc1634939883e2f422b9c4230ae5046608c89388a5700ac2954a59838e2982507c18318a10c2e0c5830a8443088464249ff95de08a455e49f982f6031a2a3c4190a8d170602185c093df16440e481d711b104065e5810081ff00f409980fe93d7015460e49cf879a273a136c4c104d9275604280810465273e1aa89cd828a0eb24e4c40307f6114a4c8c05d05c925f60bc816a86b3005408b8358929b01640bf4939834609e249bc1d503b6326a499c36d06e62832458c8b105de0bb45ce48b197160be45c2419b8866066a457c8af04b6099c5a548af940a09744e448ad915a097412d89f0915b271c1338b468aa7154c5a782671399154e12e825b1429018e2a98062915302d40bf45e98772310a2f3c5e70bd2104239cc9ff151e099c5cd471f811a0e9c18a466d810a080232fcc2f18e2329a2decc3900ea028c04f85b1977204d22bec18302ad0e360c2857d07190a3e3cc87a506721e9a0f8c3a503e20a3a2d2c7b5066a1e722cec04102ca03e22cdc08503fd15ee0b28bac8aef106c0e68cdc8ae700e416144b189ae12c211fc229047d156e024855a8ac300c420d8213039a0652026c319009915562a88b628a8f0bf4157452b88362f7a27bc41b0329119e2338200886b014c03b42dd8b621252026c04d086a0b7227acc27099513be22f83a50605125e2168c4088e7128c129444186721b8221fc039188a0b1a115c0ad04550fc62d8849687cb08a40cd43a380aa0b921a9c18d03c10d2602f85bc85bf0f641e084a907ca309c26442d98e72327c38f42c998c6112a04dc1d9199501ee03d809a851f01f4670407b808a00fc03d42118422097412f88ac842322bc13388c880f701ec4568265119501ee133807a83e30fc41a8409b807e237402289151181000e00182ca812b1194189406983fe0ffc0d6406788d20c52003cc530329000e021803f008a0094006800b001210bc21682c90852001c001836b00ce24542cd40678012002c00680250006019c1b5897c80cf0024005800d004a000c1b58cf300ce2a945da83f7082601a45458313062e02540ec8a52812b032c0098a8105ee012c64085550a020192034c4eb0a0614242a885a716c6084418b83431529019e004800b001a0094001836b19e60fdc20981d300ce026c5ca8313062e07c40ca851b0a4213b427f850719022e341908b9f05fe01a40328001012907c60058205041a2bdc100829504b62d4204dc36b0136084c59e409b86d60d945d481d3004a0654290850700fa026a04ac0e90129019e004800b001a0094001836b19e6074c2098219032a148427f850701d603b403180010129000e5e181f107f20fdc20983f5051e0b640018067133a27ec0e982190626065418b851b0a4213b42b98c8113e20c845f08a0480cf0fdc20982df13220c5418983a308820d2418b849907ea10fc03385a106a61692220c1d9131510fe18b85990b3a0d4e27685750a0e32044c782e907160d4c0028bdc80cf104c21f89930026263c17b804b190215542808067074110fe17f848b08e612a422842df85be0d8c21f43cf879e05141eb443f93ea0d141e783d7028a0ec216fc31503a608640ca851b074615d424c82df06a60e2c1cd42df800a0b7a1a3c50717b9000e50b899b13f212640e98441062a0c4c28d852107460c5c276857509fe32044f782e906420e2c501835305fe000c03242d985b2285c4cd84ef08c626b421f834689df110428d8551030e126403e82b507e610c44f782e7062e0c1a220c1d308820d1e12e89ce85b30b644ce8363132e0d1c2b3850900fa0d2404dc09b02a60f5a1a4c21713150d1e22f807d056a2d8c1848317068e0d24173898f08620bdc02582a90cbe13ba16fc1d304320654290850701310a3e1fb83f5128624c44a281d3051e0d8c28d894105be) (ReplayFast.packedGroup 6 0x2e0258cc489181129862108a6092c710ec61d494b80aa31420ddcaaf036e293a00ac1bb15550036006801500ed08364a58d1112c608344bb485f807e295a00bcb1917660cd442f400f801e005c03b447d884a11f258ccbb310e52c462168cb293b32e941b48a1492ff2c444ce45ad92fe16b458c451393b21692185c4630a260c2a689c0cb19cf2d3c5ca8ce69a23252c107896281bf1d0c3a9869f01be1d5a676c90503a629424ecc79112570ce43c748e591ca2b0455081b9125523964ec88db037623924ecc1d313b133265838b0105fa23da5adc2fd05e22e2a420c841108d289e03f8cc88dfb0ed437e436b952e265c1b58a9e93b328a40e38aa093a7274c4ef836713b1238e0e788de9187289c47188d91186071446548e396b607440db88e296b72d6c4894a2799da076c0e181cf144d33b66768a1d038e29aa676c1d303722ad25c0c41f08322a825b4c41b0842108c5c04b5b837623825abcb5706e60da45b44b5796b60dac5ab4b1186d22a6a586c90303a2231a4bfcb1906d60dcc58848fb801a33b2473c905118e083c47348f991f62c3c58688f891f725fc58682ed11f525fe4bf88fe961b0bd417d8b0c9a1f2cac1078acc9a1b343447f8b2905fa2c3a686cd0d05f20bfc47c4d0d92060bec58a4d0b993e317c06488a900b1328e651890311f60bbc47c4ca399460bdc17e8b0c9a130e841cd8113072d33ce337833b0ce523be30b833b0c351ab6224844710f10f8e1f188e911e20be447743e38d5a0bfc1f14b1b843211d2070c4a501c125fe1788b1a92ab255410a897f04262552567ca49043225ca563ca4f159e083c59c4a43958e083c5214ac9948a083c56445a999e616a458a82ed163d33ce5878b1b05de2ca25fecbfd045521861dc88608a6f14dc09a4a71874229c41cf49e5957a0be41798b5287e30fa422183f08afb281c1b389e4827704ec1dc857c988b108c6224841867221022d6c5ad137516a617982f91619164e0c681e487c70bec56e42dd85ba0f8a282c20d0a09150e507854305250a460a48cf284db16a4646417184da05c4148453d89a2130412285930a7a3292683c58f192134162db8bde9a07060463d406f83d2078403781b081c303841ad44d58a3213542634cad87ba32b2335c51110b1198633886610cd5340617788ac99ff03846484cfd885611e2656c4bf095632bc2db8cac83eb07d404846e982961ba25e1cbc3060133ee0c880dd097933e6139887c99e733cc1d84cf78946094267ac0b5065533ce1d7835707ad2fa60158be899e30a2c2884ce791520d0a427c3b90786213a671c119049531be0c080e718dd33860c782248cc30cd43304cdd883e0aba66dcb7f174e0bbc5c34ae387aa0e2253fc083010205fa52ec0dd052e093202cc05905cd23ce52e88da8b8729fc103821515ea2b8c17b88f289bb022c0bf415b82b602a20f6c3c503da13742a082170a2a170a26ec1ed0b8a137251ac0e7030212ac51a49899312082c4cd498f878a263c0ac497b88da1b924a1c2150426250a4b7c96f12f5334e10a8207135926661d983888adb0cd416b83e90ada3022085c01705cd02b60568335021522c64588998999706340ef4a35820e130451a4c6381ce318a64fc17d019131e60848176975305f40634517878e145a29bc113073514460c18ba8824b0614083853701ce1244288812498c70f142874c27808203e213ac18d032209d25fdcc270999143e0c08c430b12161c2878bf918c604925d4c3c5099312ac2648c4296ef0a1429b46338022007c0544631820e061413f8ba881f7010407d462d8c6218cc208462b8c5618b42084b5d807601da56dca7d05e229d24f7c44308921d520eac9ef03aa1642496cadb12592d562608b85048a13d42db816d0a6a09b2270c4ad09561eaa264c5890b0e16ec2cb84c909c2305a578c08903fd2bbe07387328a17142c094431f815a042e085831e8a2f136c28b815695b7081c10a8af0863f0b5c261831e86ab0e7c1aa83a0957b2d945ae82ef16a929c61bb8396916322c45c182f316e9288e5118a708fb71f8c3e883350fb50d561aa8c9094e32a440da8abc80af174402b4a23839a07045114a5d840e23ca16fc18505be12a42708c7892db07f44a4c96d1291296e0738a3599a61322356caef05fa2b6a13dc11d04f5048e0738a0f078a16242c3850f17f2048c0b8857c86eb0ec41ba83d689bf12ac26f46a18d5a08f411c86a089bf0f1426f8a0e8b5f12ac2d7498f97f6310a2a9c553131e297455148af915e2a544c9825f14b508461088a34929f08244a74a5d84be099c52e456b820e037c09484910a2314442df8b8489270cec249431f8ad60c7a249c185092526664588b768b87060c2e14539830a14e24c7c553133122b6456898e8207110c0814a6f85fa0bdc53748d391a629c417e8a90971b012c5c68cd899370a6c0bf44cb89820a14265449389260fa20bbc1770249324e05a8c92993327fc2478ac104522bd2649c083010e22a4601832a9917322c1d04c8f87fa0fec2d848bf925e099c45f4be780562f9c2954c85823a09e2640cce70a352e264958b8105e22e22622c039188909be29a826e97c303745f04c45988a15ca282c031199e14140ca42118422230412d890a825715741844035806a0652093c12b02da049a631c17102ad16be1e28a0f0b5e))) (q (q (ReplayFast.packedGroup 6 0x10145dc83ff07ea01c40bf847917da0892040c28f016a01c402a82b9018e04dc17483ff080a0204196810d0cbe2fc20a6c7650f7608e43ab4137851e069c4b18055057204dc0a643d38eba1d1a09bc781016a15e409b8113018e29fc049807111de197c62b8023028e0e641968cc3199a16941e985690a69169638087b5193a1eca1e9c33b19321d820a6c28f016a069c02a82b90af204dc08980c7012630741cc815f07a614d42b486130f0e1bd432f884f029915a63d584430e021ed41e1814c8a6b1edc3df87030306263a1e9ca91140209845b2428f92c6069c1d1805505ce0ffc14780c1017a02bc15c810b00e232a40de817b0802044c1e98535183a0e4464280e3049e0a7c14a8c09041a1d543ab87470e82110c4ff453592561692262c3390f050f4e3da879b0f0e1edc3b08443066e08e44ff875305a30a7c101428f834e258c0de805505ce10041fa83a30226042c03881a705aa0ae42bc865f18ae30741c8839905a212cc1e9828f098a1edc3d887b9163a1e92262c6fd09890a3e2d2828f092224ca262c3e10b0a15a43af853512663094262876516321e7a3afc79916321d7a4a3c449178522861cc8cbc8b671f0c3a4823b0fc912561e281830b6506f624a81bd1141228e25c8a19038228e2297c52f036a228a297c961039a251a225c52f089504a608382850251272e06e8022938b0fd466b42c188460b024c6c271193505d61fb8cd08103015415c802302ea02023becb69170229dc20a8a748edb1ef43be87bb02e21db20cdc20b033507be01982c2833708a4230819b000207ba474c8e90382073451448e9954206d4560429185220f52471c21f0971233e4678a1f038229d2467c1cd036a2ada452c8a5039a06d455c48a5950e070451048a38382256a040c0810659228624a8a1d038229aa24ac1cd0929142e14681090a1632aa44fc0b30469000e00182cc913b044402d489b95fe096c4e1444b889629e244cc6f302e21c1236dc4430db52256190899091270c842b8488980260c84241800900162f9417345419a0e2f4a28ac00b00762a9a149c1d317cd056614981390a8615041998515018e024c0ac485d87f211e236dc33b16a9110636f84410db519be12f8a528b8f07ec26ec08909b906de0db81b911ed15be4718aaa8a6b2d5c4e944ad850e0a2c3ca442d895a10b2070c0e119210c56232831489cf10141fe8452894f11b44374455874e3382225c52f1686096c4f4441187fe0fdc22a43a788160ff423c436787fe0cfe1fb8452863f10845f18a60850710cc225426f89120c7a0b6c449050606645c284f50b6e05b413742cf87ee0b3a193c32713a20d9c4e5432786e60da45a6430d99020652182c6a901ce1c020b8c281048a13042688d050a6a14ec0b842e192c602ec2b841bb878a060c63a414d8306171a0a4c14d029105d601d833e82df21741ee83d9066621a444983d9066605d40b784e703760c142b783dd10d2129c3378671074e0e8444a830d02260c9c65d82e1108a10442138888894f129c1cc89cf113512861458a34860b0f6444c81bb09420c144e683ad02f222740bd83d919760e84422840f081a0fe420084531113197c444489d87ba0f6443481bb094e139c0b7817507b20e6444dc72f0dbe21d41458a5a860b0f741ec830510d10e9e194889b06590c160dd84a10666225444d832d074e0c1244ac895065d222e21b8cbc91132224445889e91130be417f888882930524011489b82f60c9c1d8489987b621b244ac17d072d053e0a783b0895b12b4257887c91270e44448c0b5065d22360468314860b0e54182488b85f6222a432c43708a506ee1ec8875037612ac43b485d87be0f6442e456f87b60f64436455f8ade157a341c05500ed18d624588468aff0c9c02c454b840a11fa293c4af0a4d0cfe0438022837722740dd888f04c22242176c081010e0cb20ddc1bb114201140dd8383114106ee44881bb111a15fc2a541bb91220f7c1ec833f03760ccc17c82ed114a228c5b0826b816a031a0ddc899066606ec452868305da228c4f582b900aa2d8421b8c03197a077405a8c85112608d444e8c9309a62f2c0bf8895097a33ec114863504d6226a341c8910a970f7c1ec833f8ae6152c2b7833e8377224417c849107be0f640dd457f85fe0bec4528bbf11410c2622f830887d3108c675438f87d215fc1c7430b83160c2a033c08f00cd15c602f85708d032ec40d8452f8a5e099c12e89c48b8b2b5c56e82f711d115362a68a6f15b515c621d82e68a9b236446682ef119d14be4c6825f14a913862708683095a1a5a270c4af09561a02216c8670956219219ec42d090506ee2b981bb0679136e26882930b8a136a0e2c4d10526171460b41bb8ae215320a0c42508a5005600a81bb03a2071450d40f389c214ba05bc0f301de02dc0bf814118992ad6651861293b32d9c01180b700a608d2499c9d916f624ca297c7a9095e1efa24ac1b503922ad2116c487092a14bc1164d11822204d2628c1df187710e422949d993b22e0a085c405021530261fa8bb387fe11ea00acb07002a290258ec3bb095230923d5c7a908861e9a022c04505990fc619d83f08f47072c53046fd8dfa1eac1db87a28dfb0f0c37e4abd966a2c741778b1293cb2af44f28b5905da2d7a124c0d9049105ce11c8172841b25241064b818846) (ReplayFast.packedGroup 6 0x94c0a782b702662b8a00cc06f020e272400c81e9186a174a00cc019080606c40f288c3027101be20683fb096a03d44e48409056e0af41c4848100de047c13483ec80df041c00c84030362007c20481ff00de00540b4820d0c1504e62fa81390c310c9e24383f0863b01d409a430b891215b20a2c3cd02890a3e15c82bd097e1304147430185760af418042db8c9e110c32242d786521792168c343055b02d419842a78d16053c32c427b881a0fec00f8409080609ec31581ff041909ee00f840904af0b44112414d890a121c33c814d0c7d091632d814f0d1905de211843e82af00ac2108be3032900560de80148273188c3078621024f0a04288410788e60044010850b01f2103421a829f04a605341fd82b705720af425a81270cf6181434b865b0be20a9c09c818101ce05dc328824518f609fc08389c707660e240ab4177829a19ec20683fb096a0ae415e8c910d0e22b416b866682af0f7c20683fb096a0aec27089fb063a05da093c0110042142c07c8435053e0ae415e812702ae1454648839c82af138420683fb096a0a7c15c82bd02ae19542ef80ed0516060466a82571922195a0abc40d00420a7c12982ad02ae09ec2f941578272060407389d1048a192432984d102ad0ab609c82a7081a008414f8253029a089c15c82bb057a324445682ad0516060407389fb111e0b6c33e8689063a31e216dc0e703020a2c09c84d102ae335433f42ad856e112c15c88ad040a10341fd8409055a100c15d82bd0be6179436e85e7078e03b4193897f05b6136c50589fb093e108c18541278a16178c20683fb096a0044010850b01f20adc15e8389076610d414f8019051612bc5f7806100ee31a428a80e704ae049c09c850d17f231f228ac5fd0c0e05c42fd44af895e10d2285c40d004210d414f8253016600642018c330a1606bc11a450b81663004257c21d0b9110d621a850b00ea12ba285c43518d20534008802101f210341fd84b504a2145429d89c90a16154c22185fe8a17154c221850b0502191229dc6510cf6181434885f1067218c221ac5c9016608d41528019080606bc21a8517852a30ca28ac6950d1e1a4c2f78cf10c0510d60598235002210d4257450b856e0ae422588ad0aa60bbc32286670cd228d42f044af8c662fba239c01f08120a8c15082010b910fb62068021003e10240b482a10402094c1068625186617621edc29f04a630ca180c5eb029e177a147c64d19221a1213dc1710bb9095e32185df0cb628d432e41c5890a16aa0b6c1650711055e07684af0a2d053615c82bb017505160a28c72817702ec198413d8272060c2f485890b0a161c2dd853b17f204f40ab825704be3232040c2e1046500960d38025113e0d245db80250ae2319c170818d0102015403082d5057205345ae8c0d066609ec3c8414d80e215e404589cb186502060de8081001a2edc01282e1029a15c4633834917a6128c4c68252829b06f4040805516ba05341d08349072201dc01f803d001a2edc1708025071230341a48bd304860ecc2b8811d18ce0184199817f131a058c0b686e3050e07145778ae4838b1cf441e8c6f110505b6222828902d905360de83490ae22edc08e802518ce0b845eb81bd06922edc08e8277037a15c4040805516ba0e841a4839100ee00fc01e800d004a319c0f58bb7023a0b8403082d5181a05fc199847307120ecc0b1828f029a20ec39d81c5110105360a683e10892155a147c83f10fe22142a1873e82db276c535826708e62dba040c025037a15c46338349176e0474170818d057230cc0bf80dd0116329a012c96300aa018416a81a7010201dc5ae8025007e05b4147820506020c5c05a80c706660c841ed827b8d4e1e4c3ca827b0f010f6e29788cf114a01f404c85030a120f4c2a8854f14be0fb41834301851e0154040807705ce0fd41ff847906010f4e1af83a086030a7c28a428f88fe02040b6828f00aa31545ae806105aa0f4c180820d03fe07ec1cf839507fe2d1c14c88a886031d543ab869f067609ee0c2827a851f05b402a808118aa2d740d3896300c20b54297828f08fe23a418086a10476123c0c287c7128e1f02180c2d50fae1fec35a850b030a1fcc4a3839506660cd44fc88a90fd50a3e1098209042e228c474416d82da1e42040c08102db069c4b181bc829b216441983e70e4504de260816c810304dc0a6813707a602041808333051e0f6c3c9806105aa169411c82a10ddd0f6e03082d50eaa169415086ec87a70f4c3c443018f6a1d8411c8752851f04dc147808101860ccc05a80710f26015403082d50572110c2d283010ab2162c1f083b307b61bb429ac2390ddd0f6e23f83db02f2315c2e3820d0c110f6e096816a826f0a3c040832101860ccc05a813703ea258c03082d505461e041ed85690dfe1c0c37786f30e0a14d42218487195a321437d45698dfa15a43db46fd888616943b087b90ef6121c0b88cad0ed632143d645a5830609ea1edc07118361db20fac14b03e909ee2218bc2826f0a3c04080c3066602d4038896300aa018416a82b9026e15e422a814918ae008c0a380dd04f61db41ed85350f1a14f637a83e70ee50f6e3db87610ed61ee437f87b10ef60aac24383db0a7914d629a87030ad31dfc1f387be8a6b110c5e181830de61c140b886f0826f0a3c04080c3016a01c402a82b905d2)) (q (ReplayFast.packedGroup 6 0x1226051848880b7227c1028123045e17fc2a58bb703aa0a9414c817f00b60fd462085c50f121a943b487870f16049437a45ff8542057c336817f07fe016a2f0c227051e057c05185e08bc70a542f145fd91f6309a2a1c6f70a861dd22fdc94f145d08264a8820914610dbe1b7836086e70d841b98c248bf3215442d86d916ee207a2fbc17110a517d60fb82a48be717cc4f388bd05e227b22f9c5f305fa0bbc45a45f391660bdc4f041f7844e0a3c0fb82990be30f6c0bf45e780220eba0fcccd31311048e0f4806d00ea01cc030854b18d207e44c38c0d12de0ccc2f686c90886123437183a1073e09fc4168829030a048c5458717139e209a0fcc2050b9202cc113828f13aa0e7c25785e703f20a922e2c54d042a17122f7c9431262085c4cd454983e215222f6c5ed103a09fc37145ed85020a2c36245eb947208244ad45e981b60e222f3c227051e080408d8bd688cf0a6404584668bcb022c2db42c983b20b222f1cbd3073d17861ed836c8bbf32141cf45dd82f211cc2e345c597122dcc48b82ef123501be2e285dd00de23aa2eec2ef05e223c22edc17f07ba1a02244c1af09120f740bf45d991b62a4c17f8aa08baf234c2eb88cd05fe29d22ebc2f905f623620b0c16102fd10662ba89928593106416445d5809210cc66f45bd9766114a2dbc13102fd0d3606a8022865b0d341964143828605aa2d8c26104ca294a2d5c261149116964aa8acf16551676046817e8aeb09841328a94869b099c44d430995922c82002c5510aea0c24002834c81b303640bf412b88be04aa15ec92d057916364f9826715050cde19b87368b17031c4fc857d81c60fea2b7c14b028e008a158c2fb03960ac22b6cd0b11f1132e088817e898b10dc601436d816605fa19ac33506da1e1c44884c486db0cec19b88910f350cd63c487b5066a22443ce40818102258a01ec03d17350d86265836114160db44f1436186c20d8c4f444cb8afa2842094c4cb179e04a20ddc4d1037515ae3e88c3d108d15a61d683108ab3044461980b30b9205fc04580dd0805155e49b81d5161914ee28e84f119b1146610c8c448a2b0bf415740ff86fe03fa0f8c5510aea07c20abc2150396055a07cc03d01f1143622184470e0509b60c2828b04d90ee61dc887710da0efc39743b987721cd41db872c87730ee41e28870876b0ed41e18860876b1cb41da87288a170b34165800917b5138606a859c856f06440c682b689b72be4596825d1491115e1fe818d080a115c461861489a70a0436d44cf99e6199225dc9c3136209744c5442b885612ea02ec05d1299131e1f0816a898712240b54451811e11a40ff444f92c62fcc2b842b1842a31120adc21300560ac43d140838106056a1f5c5410ae232120a4c45107d6113a008c011029112f600889d8895f00445ff44898022315a05bc011016d120600885b088e70044374443f8022316221ac01119f51036008865e881300442de44038022329a09fc011027d0fee0088ca887db004464143e98022134a1f0c01118c10f7e0088c0687bb00445dd43db80222ee208dc01102350e7600884bc80470044011432d8cde28fa194c18d002906de142856a836b06d40db430180720fa216dc40f19c5092e207824a847f051c11f42d7870232ea0b7c16f112d049614581248247060c09141c3820e286c52081c3118d0af66878a48857702d419642b98322063461542b78bae30ac30642a7831a230a147cb670c7509ee1fe818d080a077c22b424594a2099c4e0423f848e0a72105c01100ea16c20b6c43903ba30820a7c39106910536105823e828b0474516413d85ee2d4a09dc44b1a02154a056c489015904e648782ef1225049e17882fd16bd041e0db856e80df0bf4570401180220ae415e8d08804306145ce401f877204f2008c0110ced00665628a41041e2c22008c01900220e6400f806f0d0e130c010865080df0e6425f84c10042192a00fc01900de00441cc801f081a0fec25a8675020e16fc2c6812706660ae415d8cf50cc1049e15b82bd07c2283c1d9838901ea008414f8514820f12ac5ef84c705020b6c010c40d00420f6a00fc2ab0d221a14147866309560f74083801f0b6e131c221868e820f0534347401f85760af428c8caf099e0a9a008c06f0032041c00885f10bda007c5ef85bf0b1a16dc15582b905760f6428885d5028a17ac26783b70a320f84244833305ad0046008860105460062008c40d07f612d4008802102a603e400c810718c6039c4ef84ab0d21041e15d82bd020e17c415186910c0a06141e280e71886161c5fc813b18620912083c4ab051617b415185d503761344267830080df049c0378019020e18fc08385db19e20a8c2fc406f803210341fd84b5056e0ae415e839900de049c25581070c7a18fc31c89c9191a144445885bf0bf20ccc2c680f513320f82037c06f024f041c320406f881a0084140810707b618da00fc40d07f6102420182b9057a12fc26085e71922177200cc019081a0fec204840300de007c2ec862d0bee33c4315401f80de007c204810703fe0fec008848101520832037c3fb028a006420684b500de007c204810703fe0fec206840308f6083413d85d90c5a18a40c283b705161322037c2b7057a05a40b6401980de006433886750c02049c323401980de10341fd84b5057a0aec01080191866) (ReplayFast.packedGroup 6 0x258c13c413f827e16da1aec0770ade16da1a0c011075502460bc809107b90cfe008888c86332ea42c5430592222dac0e98a6885cb15e402e42cf876a21b443183bd0e5d0a762ab859083331e040cc87fe852f00fc341404180820402132c03d0b9e286a10bc41b042d05160a2839e842f00ac10b4239838e1752110c3f5080212ca10bc1d31719085618c83410abe289a104c46300fe0c645e3804c81072d74041804e83ef00f40fb41998332205a100c42f090507f60fe82cf03f507de0fb8b1683ff00f447341f985f633720fbc03d1485006601e801883db1b9436781710d8d075620c857504c628120d0c295049e101c336416d876e1322097c23d03bd016e0458200807b00f402d81a6822702f42db4083989e317a02dc03d040a020c089805b18020d9c10b830480b700f4041811300b60a8401e820506ce085c4b6405b807a020c089805b007a08141b38217129207fc578800b1735020e02d803d040a01040b2816d00ea332c0ef81d5034204bc041812283ab02cc2fa85c88343032462f83fb047a0354619416d80b6059410285fc824302f45e5839c80b7081423f803d00b6044c1b384e71a2625242288af10bba031c0bf8343098a0cc2089cbef03ba227a02dc205036600f402d80751a22332c09a8c230812044c5e0839b06be077c21c823d0692114c2e48413084e0a9414a821080b7081401e805b0b92227c0d0812105420cfc3364121807a016c6348205113e05b45e081a10b9202cc0d982a5052a0a640bf845318060e84209842706be084202dc03d00b601b405e839f09ce075401e805b017a08141b3859b042e07e4061892d054a00f40ee8205042e0e7c642821500e61b2411c848f051e0824239826104ca006c14e8cf71549016e01e82051996077c21c8121013e057c15080a308fe32dc2ed805b017e02d4220892c8243024c1028121196e07b423f805a8243081423f803d03be10e409083331782114c1cf83f9084e07dc08e8bd317c2048a0fbc03d047a331c110829705c9048601e8c5f193e22a411e8277052a08540fb81f9125a048422041ed83da0d7411c86bd0d861adc0c183c508da172a1aec1ed04721a62182caf112910b16097840a842322b42258211058a0b96456844b05e2084211ec4390d0108de0208082842f10942de406f8b360af202dc1f7042a04840fc403d80de016c01e8237042e08d40618025017a0cbc01d823c846b02f401d813f013e17c210bc20500b601bc01d803d16ba2f44027420797ae171a02dc205042e00f402d8207130e25240378025046a25bc06081d7066a255211ac1310b6e0a642e34217840e00f4037805b040a003462a800f129207fc0fd83ff0532174410b84bd05420f841824207846a00f4102806f004a016c09882070972119c6164235807a016c037802518aa238c103c803129201bc58882068427036c1ae41d5813e12ba01ec54b03aa00f4037805b040a25240f081310b8e145c14c80b702fd00f61cf820506a6016c037854b03aa25242ee81e112de084c14a82a117a61b2405b8987092208e4037805b007a08842f784430d82039c38841ed8d3a1b4435f86e703da1baa109c05b040a25240f08cc5023a171a0eac06f00ea01bc05e80c300da00ec2a5805b040a0d4c0f082350a5e24b410981d4846b02f401d85dd0b36021411a4213813e0e7c26784ae841311cc08d817e840f0b941ed82ef0412081c1098966842b085456a820714d9085610a882a860b17bc0738535060908f6102805b015208f4042851303aa06f2205ca7f015108de1478239046e186a1f1c40b07fa11ea1edc5fb040e084c4b242e58bd6081c109896a854f20c42fb88188493046c1cf406f80de344a11ec3e3047a202a110c22107b6092442b86d516ee206a124c2390d721ff4092880483ab2f4405482a514fe092414e406f80de016c10281e9054e0754150809f0146057c23f81fb07ba048c454892d002e200a0eac1e9054e016c10288fb10060b9419981d485cb0b94064804307f50a9e14782a70472186a0eac1d507c501be03784970086016c1028c4117a20fd41fb86810b36078c40185c31a16156602e8395024514be15e8bb5091e12441038af480bb017417443db900208e4428406f83d2016c401806f05ca02fc297809f0146057c0bf8395180610141ed839e8a5f14bc10282a48a5f016c0f4880300de258c46182e505420ccc1f144bd8d421aa2244cbb103550f8e3c982390eca1bbc3b085af0ecd0b96037805b040a175c685820707fe166c1f142218e1a08e4391406f80b615342e28207044201ba11ac3ff0bb507de47982151189048e05f817e816f2bc41ff868080b71724113828f00b602dc2ac8205016e016c09180b300e207dc11a8c2107fe179410040b78246016c01280b7073e2f4c14a8540816f016c0918205016e0a8462a80b3040208d41ff8c20842f14bc10b88e8816f016c0918205001a03e40598c55016e152c0128235097a25bc1528c21007e17b414a80b987ea100425a813a816f016c102808519d1016e113828f040a016c17285171a22044405c80b705490b965f78123040a016c0598235176e2fdc19980850bc2152c15281f7008617140ea87890f1a1e2c37a85af0f0d016e02d8bee83530174172405b80b602140918227051e08140598235017206a424485e30549)))) (q (q (q (ReplayFast.packedGroup 6 0x52c0a343738fce1f8c3588b770f95076e1b98b3683af1d143ac874302e21d5a0e8c717105220541f3882c838307040eb851683832ca452481d11609022604483ec837f076c49381d111ad01de0df8076833707040cd4033879a00ca05bc17b016d0d360c8834c80ef123403b4379831a176a132c02d04c90dce4de825f15f50cae0bd833f06550dbe526817716250d862048357872a0e7a0d4c8a903510ce6212836708f108c61188cc68647246412e8908859302fc64342c78f1a14f43c342c38f1a1e2c3c384df0de90a6e37888990e0506660cc8095155d034e63380670175034661380d101a6048a118cc670ae208c212cc71f04b10a5e219830c851f32543de427f88ca0c8c262404f809e0f5a12bc25708e1076e0e781db153904f63f3828b0d6104e648e8b5b16ea0bdc5c14127827a049c09c426585fa0b2212cc32302fd04f65ac813d1219095e5ea82c2812305f404840b9895a02e414486e280670d5c4e6401d80660072129c25304c6096446442539216095446e42518eea1bdc3cb83e70f21093600482e88427111c3fd41f58f1211b43c641c58ae207120e1c0d904a106d617e851880bb10dc02e4107838606d4083895c838b32144c88278837b25ec37041b78daa11b436c41518536054207dcbcb01f5007600e86ab05021a8a00ec28b003905d65d885cc82cf02cc578416381b2094a0accc390f2500ce1438289006504ee1ea82130711045608a8a72811b0044046411d83ea008a08acb7f04ba2d02076c3390389020e07680eb0d35013e0b1817e801b003401d804f0106003207fc2651561006e01e801a813b057c0bf405181b20452017c3f5186d006e1478609047618ba007c70f04761cc2006c01b001e3154006809c8037006c6448051005e009453840df86e60d841b8836e817312b4353401b801a315400d81a7005e00941cf80ff01be0a8c14f824d017232c40de83dd027605d467e82568173003406f829f049a0a8c00d81a7018200bc012833300c2172444f81eb184202e40ac40df801a006c0d3802f004a00f4199806101be005461083f5080212d4128816681ff2f4c08e8c91094a03fa0acc5f9054e0d640ac8811106a20cc0db86cc82cf154c09d80f881ff2f8420440f98e8e1f6422287d681bb00f40e682c0805f3154017409d81f2059c2e3402f805e003407c800f01fe131a017c3a104fe32d413f802f001a33dc0d380950a8500be13f835f034e0df406e80950efa00bc58a8975130e26fc59a82c718ca027206ec27f06f20df4017835f0036069c14b8095162a25d452789bf16462cd45988423058e03342a440d981ba0362027c2a3053e013a18ac5b10a5d09fe0d3827e852f160c1aa831484ff12ec04ac5570d5a1e4c2218794806709f4365401d850e09fc3b7401b806600fc04a801b003a15d204ac03313f200fc14b83e118ba003c0068a5706ee0fec197856880670254606803307c2031c05784690b1500ce0d38095018e02bc6068337161e0f845948b2b083e25cc0198a490b4a11a42e584510a122b342a785a719ca141422385728b9725cc2d28469199e11445664095818e02bc13580948b8f131c07c4095812a0f82234c22508d2095a2d9c451053e3332263c15d098d157e3c0879306761e4201bc2050abd00be0178037006624d21f0c5b3004a003c62a800d13f22ea41f085c7073e0e841cb837903a9171e2d9802519ea005a2e2c3ff04ad170e439887b18c61cc22dec17519f916ce2d9800f18aa00344fc8ba907c222a42de85aa8b6316c44c58263138516f625684408b672c1419bcba913f222a400b4245848a2cf200bc017066d16be5238267136d075e0eb81c91521001e20d80068b5716ac4dc459b84c62cb225dc4bb149d164615d83a28b1700f42d945178a2e299a25dc9bf04ce2cea196c32d0975160e1908be5168d15e66338c1901750cd619983348aeb0fec063455f88a2083219bc84110890c2e3bc877706161d6a16cc2d90e420cdc39d450d8a1a1cfc2248700805f25c401789b48aaf1e044248445108d014e0298cb10166160a2a5c40710b9150e4df8a4f04b62bf2184c03d061108be01e8ac6842f0bdc10b41a1843a068205bc22f016d086e01e821a848300f41204301807a0c0229ac26712290c7e10c831e8a5f26cc5208267161508265228a47143629241048a2a81130224045812c83ab07544eb414d829a1e421eec7690f161e3437a84a10d4909d613b827507b9119e233884484070894297820286df0d941b78b7c8a5f0a541124517839a2d92267cbc103d107b60f686e2895f12bc1cf44c5867e05fa0a6c5430f2d01de02484330299013e62a800d00ee0e7c027894b1916054225ec849105e212c0b8881689071dac3dc87b702e21dea1acc4830e49093e1268359049d10be239842e854f0a9c42a44b38022008c1ea85e8895f01cc1ce811b01b60e5a241c7190e4e05c4389447b815e095a233c84b105e0f9c38e444b90b61c941f38834885f022c1014373984a0dcc5bc836086eb0dd41ea441997922d845f54409818205fa196c0e506590c4644e8bb106da06b20dac1071482232c0df8a1c820f041c0da81cb03922382046c08d0621020e061808287b726e41338b2c877b027c0518022871b1f9c3f186b1071a1f7a1adc0db06b5051e0a38402876b132c04684028757) (ReplayFast.packedGroup 6 0x29c04f80a303d20a7400d848080c7302c064405d88f6031a020c42116362982017c0630262017401781a70082007c1cd80950029018e020805d00a3069c14e404180ba157c02e837d00a100be02080c100c6044402e801f073600bc5e9818d081a03840a8808080c7018c1998051053e119a031c01f0082317406080c3026601c4035805d034e0ccc02885b708aa0f3c25b829f14ba00441678143096e076c079802519b5017602e80b3015e05f40bd805100ea007c09a839b03d2077c078836708722f4c0a080d5175a080a02ec05100ea0314052805d04f60284105801f0201017603a81e880b7110c2664051811201d40d3805b0262007c1cd8095005e017407c889f00a2005403187570dda1d4c3a1875903061304614405180a21f4c3f6833b0fdd025603a8071031a025405983fb05c232c467f8276812b01d40c6806b081a02b40d78bb7080202541cb40ad80ea063400f8bd301c203641da844e80bb00f400f8089073601d40d3805b026601c400a889f01ee02d405e80ad00ba03d42d48059072208842d640f7811201d4099807100d6043207ac2d3177a08341fb8af0812b007c206835a80b7022403a81a7011201d404a80f9003e0e6c098805b002a1d2202dc409018201d400f818d028e103402d83d1059e03840128b34812b0224061807508fe02544c340e181c22f4a078c12f03d102b63d287850f321ea437c87a7030612141f840899a26007c02080c919de302a020cd13017e007c020853680a31f4c3a680510fd9018e03183c307821c2a031c7f9078e1c2202ec1f50dea1e243c18787030603b2029c1bf060901463e287cd026e1fc2017cc850735007e00f82a3005e04c402880bd013a007a028c02f00ea01444fc8ba906da22a400b81a70b1602545944051805e01d40d38051031e0f741f1820c80a300bc060813f003d00be00f8d13014e027c05180f50902323c2078ccb00b9007e00f8075034e022400f80bd00e201ac017811114fe01440c6802301b230ca028c07504d2047c0288015056e100a00fc053034e0224056802f00a6007c0318385043a174c040829d02721e02056c02f0222022405680639a2200ba029c02f0222022453f831d05720fb40d181de805f00bc09980f7053e014c0d3829d0abe0942029c02f01ee0a7c63b8089070a0dfc102839901e2007c1af811f036607a466581df0872114c1ef8349008e12f4209806300a633e4140882510420f1438a406394c605dc03140f7805e03dc162808880a70e5412982f1022900be0448399005e01ac0388075017a030c0d3810f043a014c00a85b702760cd41be410f811200bc0388178821b0a941ae83fd081e017625a814a805f022409a810d021e00bc1ef8ccb08ad00be611813518160e6400f805d034e032414e8333034e079401781270be609842a6405d98460e64044801f06be06cc02e81df03d210e411e84530b92104c21381a1042105e6098840a827732f42c883ff080a0cfa056c0f70815018e191802b00c500be6018895080200bc1ba83af027502266898089033205e40d580b5018202cc057817d00ea01c4035801f073230740d481a7015a092c60884690382116c16c8289062a27940d6823b1002144440340ad834e087c0298015053e0cd405641ab9a2602242db41798332344c03a808902620db40bc84cb081202bc2e985c500ad05e60448d1302620db403a81a707320664035801f03560a7c0d48409115205e400b8a2301590666689807500e201ac044801f073204c42db81a906da10240cc80af0572174c1fd8069047e0a920ccc1ab0b1605e60d385a9033103e607c8b508287050c144827d03a1050e0a18b6f13b6097c59f414383fa0d640a182a6815b120c163829b03060c2c1f387a10ee21d9c05687ae81f303e44f7821281132d3c038806b02f605e404489f906860e9c4e2827f11420cc2044cb4f00ea01c4035817b02f2007c0d389f9068608d46708225081a0224045806709660cc41cc802f197908d603a82a5028e0a641f04139824e1534131813883fb14340fe84470892221441f83e710fd07f6241828f07ce14443bf41ad90ae1c8c335885082870b1c22584450cd5006e00d8ab4803f007c0a1809f014603d462083fd046a323a0a1c01f035a01d465c807100d603d408f837b0286130c19486170c26186c15b861f09a618420d6c0f505860dec4be401f882e007c06180bd0359052e00d8314803f105c65983fd07ee0fd45888075197201c40358381003e031c4fc80af016602d402c831107da00541cc8377002e0c642d28203029506b620b8cb307fa0fdc1fa807100d60e041cc83830b6e32f4195801703a9007e20b8b11003e08940608cb307fa0fd41cc8471197a0d0c0338330803f105c0608cb307fa0fd45888075197201c4035839906ba11c465e83430af206b40fe8015041a1d3c3a887450dda1d4c00f875688e304c42064469866a07520a8c4cb01b20542232c03d0629105e23284170586043c08683df07fa3102232c4170586327c2e08c4107ea300c1644417972a0b0e1c1813483cb15ac161405d80ba0d240f243e1841a0f761948608879b0f34550841d15450f3620d8417082a2a920a8c08b02a10e565a28a7b04ba2e1a1bec29f04a1052e5a8874b171627b41338a7c80b701d46588c2100a60db41ff805a828f)) (q (ReplayFast.packedGroup 6 0x267402e88c1084a108c2ad8c3b1349042e0858007933a001c4e1410b933a270c01e800513d2042c6224005800a01745e08d12822321944f840419182056c4e14005800a23040208945018628140208945092e285c08889fb142a122c00288c1007e3174423867305e627c402a8bdd06ee0d045088a0b074a21ba088ca150082251424b8a1709160014460803f18820fd41fb83fd17ea211c17989f100aa300c19f88a8808300144608a151622285c0208101933a298428f8533138612341204041800a23040d98094806301f4530812b08be086401883bf0081026620d85670aa2148c2d084f7088e2f62013c2ff01e500164e18027128a285424b8a17091a076401e8061133a04044f88005099e1e22002c497142e123417f8005140a224c4fd845f02ae2672013ca15007a009c08889fb00fa026428385210a562672088ca15012600f4088888913e20a4c4ce411180c2032a087c47713f503d64ce82b11385026e04d810b00ba285407a89c281370814085899d00ba285404d8c4482170bec17c88c100ba2852079c41b09162f3418f409b839a270a005c0f3000f07244ef4005933a26940e38049086600ac20d80070666042c27b830d0a3614942a8819d0222002c4a2810f13d2010c44482cd092e27ec1af8a170136295c1bb8a11141613bc1d2826f0009026e0e38433005613dc28e84f10136270a005c9a50216044401581c709ee148428380070016285c08981b513d1044e44484eb13f5044614989f0801700ac4d281c7021613dc28d8525009210cc00589c307ca043610f89ae80172694085841b021e27a419e800b0056071c27b851b0a4a10cc024830d044e12e4086410f838e012401584f70a4213fc17e8064800f00ac50282ff134a071c2198007138504364d783e51385042e01e89c281ef00b407b40fb891e2dc2074c38318b9037600d81b70d5d029e05980a68123063406c8091023a058a048c18d01b209c42ce802280f30614076404794660244569804715b201e44768c5d070e098c5764079808e2b640868aa900c22b2c01e8bbf15d607a4149808115bd011e0238079019601e4573804712d2108c07481ef0a9e148c02e80dc81d30bec17c80fa80f301e456f80e905e20bbc07dc8ed00ba2baa074c0fb11da03a404a40fb80f22b7c211804b159600f40e58be881d306cc0798aca81bb2bac2b08aca812326a41308ad280f30434554804712d200e40c680dd11da017404a8aeb159608c4039803d0ac2024413b85210812141c21a80790131037600d8ad3039e043c1e98176808f0434554818d01ba23b407480bf008e0bc456f843b00be0d241188c0317a62b4c09180d907be08dc13089a8808f037447680e91596072c01e80bf08460434554818d00362fa4160804700960d7c56f810b13522f2c1de80fa82170da408540e981ba23b457382fb159600f40e58c4481bb0434554818d0036017405e80c315d62b2c0068ae705f2124407a80dd0daa30540508723024203a44d4410d821a01740cb801b018d0436476802b0372043457682d715b20444024806505e20bf456f8aeb086e109c229411189f614741808aca821f00f4565410d84c62b4a085c14f15d1001e01e80070aed040620d81d30a560bdc29d40f986922f4c11840f785fa123420a803d04ca0fbc12b40f5807a12443eb40f3807a3112077c46108be2ba2070cbfb14c9034616582cd07ea0932063c1e1001900c60188cbf011102b60d9800d0539029e00d800d0191008619d802080d70e1425b405d803600340ee805d0686312c061806b09ce0d9c19c8225085e16cc1b082ac80bb0d9c02e842508f1017605380b5065e01ac05380b5003600340ee8c4b09ce0d9c036888b00ba0f7c08b82bb18e22fc2053c06b09ce0d9c00d800d03ba2d8444f801b001a029c11280bd014212ba053c21d00b901ae00d800d03ba227c035406f9492166c582406b815a0d9c23e84e7003600340ee8073014e01bc00b80b500d608345e8817f073e0bb408d406b80d609aa037c06f0b49029e030843d00361f9c35887e30252029c3e540ad815a006c00681dd0686312c06080c306660d9c23e8cb9036610f403080c712ee2c5c52884230a0a2b44228820706ae0ab2063c56b192e031c01b801f055a061416a8bc2818f006c3f386b10fca1f0c0c28326815b006c00681dd0686312c199843d00c200f43f387d10d621f943e187e302522994155848707b21fa43e585890b0a124c64285bb0fbe12fc26a40a7803600340ee85de812b006c006408980620652042c1590e9101d60b280d080c7018c3e8406b816a312c035407189ca13d2035c08518b5018e3f1833b0fc900be43e846d10f1007e0de801b805e007c031808900c600bc0af8113005e018c00d809f014609ec240406380c6069c00d406380ea344a00dc02f0036018c05e815f0b6d018e00d8133005e01ac4fc816b181e006c03a8063005e01ac4fc8ba9018e01c400f82a1014e0e6c23280950a8200540eb40a7816a02cc1d183ab02160e44127857c80d7006c01780c100d60574096406b803600bc0608075003e018c09f818f081e0f740a5842b0419018e151802e8037006c017801f00d6018c044c0ef0af501ae065801b99ce00bc0b2801b19ce02fc017809f01461204611840505c9006e673802f02ca007c6738c47005e) (ReplayFast.packedGroup 6 0x21ec43e8825024a21da010c04d03da0144409802110710146028882304e6340a028ccf102e22082026c7150e661c6c0b887348067006c01e800d006601443a44033801e00cc151805903e6013202cc05903d600cc199800d00a2053202cc033001e01366338342806700345fb800e805b0f9c14f86ce804305c4250871a801f00f400d804d0042003c38386b10c4e162c3f487e7027a0a843e781710f961f8c08c818509920ecc1db87e1139a273c01983450b1e0ef41c6827706662ea2007c02105461cd4007802100361cc4387869b0e66121c255828b005a018438e8443099a16fc2dc85450b2e0a7c38d84d102e232b426c87150e56123c6358540805b1cc401680a1014a006c34d8733051612ac14f82230e3605c438a81e905b610f43978c3f01f60382016c7330956006c34d8b4f172a032c4548333053e1c6c0b88715038a1cbc2a0826d0e55003e00780218036008402c802d00ca016c3c88cf10f29016e143823b00b501964048cf11019016e0a985c2805b203c43d823b0f2d0086032802100361b9437184ab0dbe006c372829f03761b3a010c06502a6060401080e719f221d4621858717f20a7c61888388043008443d8cf110e500860328181004221dc07384ab05163354434802d09422082016cbd3108a0a7c121805b106e14fc652402182a633c401680e7024a209414f850f07660ee40348021109501a608c8105021209e413b8c2f10d606942c78541075a0ea417384350642317a032c01b007a1fa435887e719e21f8a026c04d00c9003e151800e80cb0194151801b007a1ac43f487dd0fce04f416f87e280cb006c34d87290e661cd425480fd096e03ac002400f801e1bda02cc6e10d7608ec353404d82a6006c07e804d096e10b4002404d82a6039c04186dc80970c841a14041999a0cc2013c02718a62982016c28b10f90066102801902ce0d9c00c803d017a02fc049802d14922944527848b015e02cc058820500d207ac01e80b500b2086c0f1852d0ec62ff43ce402d840a00640b383f707fe02cc05781fb031e00f405e80bf02fa05ec016856d175e010c1fd838306ee0a54071402d807a01040c380af016602f40588205003201a40b3845d08a207ec0f580bf02de02d40168887120a240c47f88fd09160acc14a805911ea078c46f87630f3a10cc141822b0636166429883f3093a126c27440418842106c59c402d840a00640b383ff007a02f405f804b00820134024802d1561013605f803d0032012c0208b2b005602bc05980bd016208140348065009a13e2020c0b3040a02bc0fd803d017a02fc00d809b052a016457c8aad0082096c26d8b0f137205941c380fc8137122c05780b301620814034805903c61e4a02cc16707fe00b60f4802c809702bc05980bd0162081400c806902ce0ffc0fd803d016a02fc59c8b29052a01640258049163e2abc1758bd3016d01a60d980691185016657e801b03f2150c12e8b1502ca03f41c38b3a809b13b401582050032059c1ff80b308a200f405a81d300ca13f428085a30b3e01345928b4900b22c82026c1d3005608140b3840707ee117405980b1017a02bc2458239029211bc01e8205095612d40f480691565006601e80bd016a02cc05f82bd03fe026c026822f05fe0064016896307fe0c2402580a70056074c10b8065091613e42768b4917ea2c92053c0bd03fe026c059801912c60c2405f802d07fe0af4026822f05fe00f405a80af14a228ac24582150626291a00cc0bd03fe02fc15e804d045e0bfc04d803d0036230c06f81890866012400c8a51145607e42458415147a11840fb861d0c3608e42cc804307e60fec014898b09c2035c51f849f1495006602484330056106c03284f90a0214942cf8a59089a0a0400c404d813602f40ff80bf057a00f405a80b3015e05ec0ba80df0092106418482f5014e082401581b900ca13e4276804d1596083c59240df807a03fa053c4110625026e05e81ff017e0af405880b5014e037c0fb81b3007a026c0258bc90611037e5e080a7817a07a204dc2fb03f20abc2118a5080af118c02b407f80ba006c057800d06a60e7202bc2b300fe31b2020c049038e145201cc18508da03b2018cca311ee2c045818b070a8e012c21882a8805b029c02b4025884200c2009c43f169d002e1b5800b133a0d9454d400b86c60dc44ca400798a207a2002c00500262852002c007142e00144f4800b004a2302005c00b140a001404d89e88027002c5028007142e00144f4805d01ea2302005c99d001623040038a17000a27a406f89c3007a03dc6228a1505e227c421b802d13f6004c229402d800e285c00588c1000a27a401c8945138603dc50a80df007a311417889f1086e300c0bb835f017e00b4020816107ad01060038a17000a27a40208a108073002c46080df000a27a40038a17083e146428282f1135e27c401c810e81bf073c4ef404188be107c0ca81770a36147c2a885a31272037c1dd839106060c5c1714039800e285c0058040804b03dc4e1400b8016030c4a2400b80ba28540038a17012a06cc0804007800a27a44e1803d133a00e42118007032a146c2a8847f022228540858a0500160bf417788c113e200940f088930ae227ec18b8a270219002e00289e9133a002c4e1411180ba2304212800513d2044c17881108227270c01e800513d2))) (q (q (ReplayFast.packedGroup 6 0x24152856f048e01fc0bf4009887e0a8445483ea800b0e7405e80d88007000c62083fd07f22f04005800310be31041fe8c5d06ee010c00083f70012030c67a80048017006c04a80bd038603641ce8a7f04e2031a004cbf1012a0eb40368010800b03a41008017115d000e0008bc1099e0a7400280430402125c5e28003010a028462083fd0036010c1cf811b14e100162678bc1053a157c5e2801b0086080400081d5068600141aa801c800b31041fb8bf10559000e4ee80df16e100060048c4107ea300c1fe83f70002000c5a34001800a002424b80270002002c0128ca1039a33b2012c001004e002424b8005001603840f4855e80172a8446d85d914a22ed40ec81e90f110016002800918820fd420984970086009c5e2800105ae2224061855917a2081410e81e90102009424c800b1542266c46d8a89147628a406680290316015a005c2d70002009c0048497178a030c0218c4107ea15645e88205043a07a4040802511ca22fc133802b142627044d6800b13450096472892f154a2eac59e8af7158600ac005400980122c446894015801e0cb2005c04904520132002c00f000a0b5c599800b001e2f1400282671375002e0078005149500265e2800105ae003c122400587220ddc0684001801e000407482d70629000e02a803f0186038a000c2d70002001462380030b6a142c18b82cb07ea0b3400482e9072200546018045004a2a34192804f00162a5c26b8866804b0b5c000800500060b2c1fa82cd00120ba41c8804500a20b5c0008005188e000c2da850b062e0b2c1fa82cd00120ba41c88015008a229c44480bb0b1a08645b18083108602641338a08802b2a6c5d28b991306249403888890a3615545c7400585ae001400a800f14a5005600a837b000a29340008a8f11ae009c54e802518820fd4021855917a208740f48a37010201dc5124015804a31041fa80151112014a00ac005000200540078a48802b00940218c4107ea0ddc0028015004e0d7c00082d506860c5c2ac807b17a223445438a47043a07a4023808100ee288200ac00f149500160128c4107ea010c013837b07060ddc00082d700fa22242ac8bd1040a08740f48081000a00d400a8ba112422cbc5798077157d0056077801509ae003c02c802b120100d60078b32800b0094021802718820fd416b8001070601f41a1855917a208740f48081002a081418b88890826025c04d8005006a146c29485250aa213bc5c98b2715da066c55d409b812e0094021802718820fd416b800106be0e0c03e83430ab22f4410e81e90102081418b888907f20b54133807b13ee22dc295851b04ba14a42928be1133e269c0cd89b0812f0b5c000838306f6009c0128c4107ea01f4021855917a208740f48081012e099c50688bb137a26ac03b89a0812f001413080d680fb003c1ed40538afe0322012c38300020b5c0ea80250706229c013837b06be000416b888906860c5c029809b019e0014066815501da01f40f88503012d03b60078b26819f003c1af82d500f616ba04dc2d50136254c03d895e8137003c4bc82d500f6099c079407b89ae12641d284ef0ac61654279858109620d441a583c9079612fc0678183071d014e453809b056a11ac02983cd153a265c46b8a9f150a033424c845f00fa2d8c2b184f3069e0e2c1a48a25031231b2029c05312522e445d38b630aba01c2029c07b00a6298203dc51b0aa22d8c076402586f60e0c1bb82d7004a281c5d18267152d009616b837707060004012805111122a0c5c7826713e501464fe8a8d04ce2e62012c2d700020ddc1c1802700f602ec0288a8d123e074c012405185ae0ddc1c1837b004e01ec05d807d08be229c07a805106860c5c18385670a12025a07ac00f004a074c48040f3927a222449d40ed81da1ce4133888913e903b654788891509000600080eb86660cda000c001004e03b462083f507fa0fdc021837b01e603ac0f440f3812a014c2af40ed8002009c1c182d7001e12ec24580ed10f503ae601833301d503b6245800f18820fd460183fd00860b5c26b884705fe241c02a8b471826004445440eb80aa2d1c071c8a9067e0aea03dc0e31531009e214886480030b5c62382cb059a000c02285b518ba0fd400482e9072203ac013807b0001009e31a8a988003000401388ab14c2314c0794027804e260c133893e800326044918219000101ee07a81d300f503ae00185b518ba0b3400482cb07ea0ba41c880eb008a0b5c07680f5801e2cc2076c2ff0a6a22e2075c8d505fe2a62071ca0904ce2e92070c2d7173e03841c182671405038616582cd00060fd40048cc1172d037e1338a6c81af003c5854089801e26ca000c42101122fa42908001068d00ce38e873300361cc406b869b001e1cbc019802081af1cc438e800f0e5e006c34d8033051a0a141f886f70e2a121c634870e817724fc4ab8267130502de35787d90f9214e43ea40b3869a09d2053c01b0d65026e4a0895904ce2612049c4a70fc1020e20e82190a4d01c610c852a808302ec020401980320322034c01b0741019663f85c880b700f423682dc80b3108423a819480a32a5c0aa8994806706140c0872e80430fc4221833b00e1003e01e802100361ac4019800f0fce1f9444f8197033e1f2c08187d0809b106c14b40218066003c634829f003607b4151804d0042) (ReplayFast.packedGroup 5 0x3140558bef000e000c199801b19461b5435c80dd0459007e0008013172a2d3c45480150036007c00787930f22021403c878e8027006c00780150042004c1518023010a02e45844023813e02fc04e80a3000e000400d85930491004e011801b0025008e00080230036001c04481e90171008e00d8074802b001c00d80ac800f069c00d83a10002001c0ef83f700360054689814f19162fc416840158002001c0ef842707f20fdc665800300360d0c68980750712008c0258259028a2d2c00a402382d20f5416483b10522017c1ef8c1e800f000400340218002009423f401d80360072009c01f01ce00ca008c0a1015e0312001c0030002344a006c01b0fb2215c36b884d10a600e442d40018012000404a806d00e6030c060801b005608944e2854b002200341cf4011844a01940d8400d80422f4a000c18f012a01b403980c1003600040478067004631c408b839e80030d0c0c78029012a01b403980c3018200b4017801308e60044045804107aa0034000838900d100be168840900ba006c601843b018d00b60c780950182006c06d839d09ba0e4c1cf40298056063460784b706be32d404a806d00e606cc0048205054600a400785e707720dba014c02b012a32d42de8c0f031a00b400482a3032e16cc6348028805b16f40618225001100ae00d805d018d00a61a1809500da01cc00d8029061e0044124840880530d0c19080c30666017400d80d30772019c01b8225016e003c55e4027820e144a012c2231a25008604881c2803f1b9437080210d621b7c013801f004a00cc15086cf03da05cc63486ba804f1b9437080210d6211b423f800f03261a9a012c183078a11b402d84e30929008600f82a300661b7c01686e4803f1b7c00f86e080330064065401f86761b4a002c03b010e02a402e80bd00da030c002835303c2087407c8233003e0ffc1bc832f0119007e4488312800b0644002400d97960fa41ce80c48017003c006801f165a0e14005401f9492098c582400d80de2c14524801f13720034213845904aa2be2006c00d0aca2c3a006c2bf160a07040058025026600340638353004216a421d85711806009c4fc88a8804f29fc0904025857e002c0e08b051a1a00865248c4504aa098c57c8b2d01aa0e14251857b0856169200fc0e5001716ac58240098036002401e800b0ad6325c00f8185005e0a2c01083a1073e0a2c64b81850b8621ec4e7816d0125002e004803d08fe2c240058b3d04c62942005c06b13820984528400988fe017400480a70faa1fdc3fa8443051630145b640098036003402e83530d62006c09e8063003601b4039806118920e7c082837304ee)) (q (ReplayFast.packedGroup 2 0x3ac00b82bb016a0014064400380160006007800d053e0a8c0008013172a2d3c4548015000e000c199801f0ae207140f3801d19920b1a00fc0010006001c00a800d053e0a8c1998ca303d20b1a006c0070002007c0f3819700262e545a788a90006006c2b88021001e328c006828b150200c2010c00f0002) (q (ReplayFast.packedGroup 1 0x6c5fb80c90546032c62f8011016a02c4052844105b2039c00380b301120a2c22d4007800600140788489004d0016004809503660004001855f0546) (ReplayFast.packedGroup 0 0x700060014000847f193e317c00c88a90fb5001e00180050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17047 : (runProg 6 (evenMask 217) (s17047,get4 s17047 0) p17047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h72 h82 h88 h90 h92 h94 h96 h100 h102 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u72 Z792 72) 79) 96)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u128 := (R u96 (R (R (R (R Z1657 u80 80) u88 88) u92 92) u95 95) 96)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have good : Claims4 f s17047 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5469 u100 100) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1074,Z7155,Z1074,Z1074⟩,(R u113 Z2531 113),(R (R Z4156 u38 38) u102 102)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5870 u112 112) u120 120) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1398 26),(R Z7264 u82 82),(R u26 Z1398 26),(R u26 Z1398 26)⟩,(R (R Z2804 u102 102) u126 126),(R Z4668 u124 124)⟩,⟨⟨(R Z510 u90 90),(R Z6800 u88 88),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1843 u44 44),(R (R Z7502 u88 88) u92 92),(R Z1843 u44 44),(R Z1843 u44 44)⟩,Z3359,(R Z5070 u120 120)⟩,⟨⟨(R u15 Z759 15),Z7024,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 Z2176 108),Z7766,(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3746,(R (R (R Z5268 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5621 u38 38) u102 102) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1112,(R Z7180 u82 82),Z1112,Z1112⟩,(R u49 Z2548 49),(R Z4248 u124 124)⟩,⟨⟨(R u72 Z276 72),Z6567,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z7290 u82 82),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,(R u113 Z2946 113),Z4922⟩,⟨⟨Z579,Z6870,Z579,Z579⟩,⟨Z2004,(R Z7537 u88 88),Z2004,Z2004⟩,Z3495,(R (R Z5153 u100 100) u112 112)⟩,⟨⟨Z950,Z7064,Z950,Z950⟩,⟨(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124),Z7837,(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124)⟩,Z3810,(R Z5291 u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5753 u38 38) u100 100) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1208 u8 8) u32 32),(R (R (R Z7203 u82 82) u88 88) u92 92),(R (R Z1208 u8 8) u32 32),(R (R Z1208 u8 8) u32 32)⟩,Z2655,(R Z4364 u124 124)⟩,⟨⟨(R u72 Z386 72),Z6747,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1733 u38 38),Z7395,(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u63 Z3025 63),(R Z4964 u124 124)⟩,⟨⟨(R u79 Z646 79),Z6897,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z2053 u8 8) u38 38),Z7593,(R (R Z2053 u8 8) u38 38),(R (R Z2053 u8 8) u38 38)⟩,Z3595,Z5193⟩,⟨⟨Z977,(R Z7093 u88 88),Z977,Z977⟩,Z2360,Z3866,(R Z5317 u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z5797 u38 38) u102 102),Z141,Z141⟩,⟨(R u26 Z1302 26),(R Z7226 u82 82),(R u26 Z1302 26),(R u26 Z1302 26)⟩,(R u49 Z2707 49),(R (R (R Z4556 u38 38) u100 100) u102 102)⟩,⟨⟨(R u65 Z452 65),(R Z6767 u92 92),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1808,Z7458,Z1808,Z1808⟩,(R u63 Z3237 63),(R (R (R Z5026 u38 38) u102 102) u120 120)⟩,⟨⟨Z706,Z6929,Z706,Z706⟩,⟨Z2141,(R Z7659 u92 92),Z2141,Z2141⟩,Z3665,(R Z5218 u112 112)⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z7128,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,(R (R Z2475 u44 44) u64 64),(R Z4084 u100 100),(R (R Z5385 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5477 u38 38) u102 102) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1079,Z7160,Z1079,Z1079⟩,(R u113 Z2535 113),Z4190⟩,⟨⟨(R u65 Z232 65),Z5991,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1409 26),(R Z7270 u82 82),(R u26 Z1409 26),(R u26 Z1409 26)⟩,(R u63 Z2826 63),(R Z4692 u126 126)⟩,⟨⟨(R u15 Z519 15),Z6808,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1896 u38 38),(R (R Z7510 u88 88) u92 92),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3380,(R Z5084 u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7038 u82 82),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2187,Z7794,Z2187,Z2187⟩,Z3760,(R (R Z5274 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5648 u112 112) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1130,(R Z7186 u82 82),Z1130,Z1130⟩,(R u113 Z2570 113),Z4296⟩,⟨⟨(R Z298 u102 102),(R Z6714 u82 82),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7299,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2977,(R Z4934 u120 120)⟩,⟨⟨(R Z590 u44 44),Z6880,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z7549 u88 88),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,Z3517,(R (R Z5158 u38 38) u102 102)⟩,⟨⟨Z961,Z7074,Z961,Z961⟩,⟨(R (R Z2342 u111 111) u125 125),Z7851,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3823,(R Z5296 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z5759 u38 38) u100 100) u102 102) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1274,(R (R Z7208 u82 82) u88 88),Z1274,Z1274⟩,Z2667,Z4444⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R Z6751 u82 82),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1758,(R Z7402 u88 88),Z1758,Z1758⟩,(R (R Z3094 u44 44) u64 64),(R Z4988 u120 120)⟩,⟨⟨(R u79 Z657 79),(R Z6902 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2090,Z7611,Z2090,Z2090⟩,Z3632,(R (R Z5199 u38 38) u102 102)⟩,⟨⟨Z981,Z7100,Z981,Z981⟩,(R Z2369 u38 38),Z3875,(R Z5342 u100 100)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R (R Z5803 u38 38) u102 102) u112 112),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1341,(R (R Z7234 u82 82) u92 92),Z1341,Z1341⟩,(R u113 Z2745 113),(R (R Z4588 u100 100) u126 126)⟩,⟨⟨Z472,Z6783,Z472,Z472⟩,⟨(R Z1815 u100 100),Z7462,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R u63 Z3247 63) u64 64),(R (R Z5054 u120 120) u124 124)⟩,⟨⟨(R u94 Z717 94),Z6938,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2145,(R Z7677 u92 92),Z2145,Z2145⟩,Z3680,(R Z5237 u100 100)⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z7136,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,(R (R Z2479 u44 44) u64 64),Z4100,(R (R (R Z5389 u38 38) u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5588 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1086,Z7169,Z1086,Z1086⟩,(R u113 Z2540 113),Z4206⟩,⟨⟨Z244,(R Z6231 u82 82),Z244,Z244⟩,⟨(R Z1470 u30 30),(R Z7275 u82 82),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2878,(R (R Z4716 u112 112) u124 124)⟩,⟨⟨(R u79 Z544 79),(R Z6825 u92 92),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1919 u102 102),(R Z7525 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3437,(R Z5100 u124 124)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z7045 u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 Z2217 108),Z7814,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3764,(R (R (R Z5281 u38 38) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5668 u100 100) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R Z7193 u82 82),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,(R u49 Z2597 49),(R Z4306 u124 124)⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z6736 u92 92),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7318 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2986,(R (R Z4943 u38 38) u102 102)⟩,⟨⟨(R u108 Z600 108),(R Z6884 u82 82),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z7554 u88 88),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,Z3543,(R (R (R Z5162 u38 38) u102 102) u120 120)⟩,⟨⟨Z969,(R Z7082 u88 88),Z969,Z969⟩,(R (R Z2347 u111 111) u125 125),Z3831,(R Z5303 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5783 u100 100) u112 112) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1285 u90 90),(R (R Z7213 u82 82) u88 88),(R Z1285 u90 90),(R Z1285 u90 90)⟩,Z2673,(R Z4464 u124 124)⟩,⟨⟨(R u65 Z434 65),(R Z6756 u82 82),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1762 u100 100),(R Z7409 u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u63 Z3128 63),(R Z4999 u120 120)⟩,⟨⟨Z669,(R Z6908 u82 82),Z669,Z669⟩,⟨Z2108,Z7632,Z2108,Z2108⟩,Z3642,Z5203⟩,⟨⟨Z985,Z7106,Z985,Z985⟩,(R (R Z2396 u102 102) u112 112),Z3882,(R (R (R Z5373 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R (R Z5810 u38 38) u102 102) u126 126),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1381,(R Z7250 u82 82),Z1381,Z1381⟩,(R Z2776 u38 38),(R (R (R Z4608 u38 38) u102 102) u112 112)⟩,⟨⟨Z489,Z6790,Z489,Z489⟩,⟨Z1822,Z7472,Z1822,Z1822⟩,Z3320,Z5060⟩,⟨⟨(R u15 Z731 15),(R Z6949 u88 88),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2155,(R Z7687 u92 92),Z2155,Z2155⟩,Z3691,(R Z5246 u126 126)⟩,⟨⟨Z1048,Z7144,Z1048,Z1048⟩,(R u49 Z2518 49),(R Z4116 u124 124),(R Z5401 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5613 u100 100) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,(R Z7173 u82 82),Z1095,Z1095⟩,(R u49 Z2544 49),(R Z4240 u112 112)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z6399 u88 88),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u94 Z1481 94),(R Z7280 u82 82),(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u49 Z2920 49),Z4906⟩,⟨⟨(R u79 Z555 79),Z6847,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1978,(R Z7530 u88 88),Z1978,Z1978⟩,Z3463,(R Z5128 u100 100)⟩,⟨⟨Z922,(R Z7050 u82 82),Z922,Z922⟩,⟨(R u108 Z2272 108),Z7822,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3793,Z5285⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5678 u38 38) u102 102) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1186,(R Z7199 u82 82),Z1186,Z1186⟩,(R u113 Z2624 113),(R Z4332 u100 100)⟩,⟨⟨(R u79 Z343 79),Z6742,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7374,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z3015 u90 90) u124 124),(R Z4956 u100 100)⟩,⟨⟨(R u15 Z621 15),Z6892,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2038,(R Z7564 u88 88),Z2038,Z2038⟩,Z3579,(R Z5169 u120 120)⟩,⟨⟨Z973,(R Z7088 u88 88),Z973,Z973⟩,Z2352,Z3859,(R (R Z5309 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5787 u100 100) u120 120) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1292 26),(R Z7219 u82 82),(R u26 Z1292 26),(R u26 Z1292 26)⟩,(R (R (R Z2698 u100 100) u120 120) u124 124),(R Z4500 u112 112)⟩,⟨⟨(R u65 Z446 65),(R Z6761 u82 82),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1774,Z7445,Z1774,Z1774⟩,(R (R Z3199 u30 30) u64 64),(R (R Z5020 u100 100) u126 126)⟩,⟨⟨(R Z695 u30 30),(R Z6913 u82 82),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2125,(R Z7649 u92 92),Z2125,Z2125⟩,Z3656,(R Z5207 u126 126)⟩,⟨⟨Z989,(R Z7112 u92 92),Z989,Z989⟩,(R u63 (R u15 Z2411 15) 63),Z4060,(R (R Z5380 u100 100) u124 124)⟩⟩,⟨⟨⟨Z194,(R (R (R (R Z5814 u38 38) u102 102) u120 120) u124 124),Z194,Z194⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z7256 u82 82),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,(R (R (R Z2800 u102 102) u120 120) u126 126),(R Z4636 u112 112)⟩,⟨⟨(R Z506 u90 90),(R Z6796 u88 88),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1830,(R Z7494 u88 88),Z1830,Z1830⟩,Z3351,Z5066⟩,⟨⟨(R u79 Z747 79),(R Z6958 u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 Z2165 108),Z7755,(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3703,Z5252⟩,⟨⟨Z1064,Z7150,Z1064,Z1064⟩,(R u113 Z2527 113),Z4132,(R (R Z5414 u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5470 u100 100) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1075,Z7156,Z1075,Z1075⟩,(R u113 Z2532 113),(R Z4180 u120 120)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5871 u112 112) u124 124) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1403,(R Z7266 u82 82),Z1403,Z1403⟩,(R (R (R Z2805 u102 102) u120 120) u126 126),(R Z4672 u126 126)⟩,⟨⟨(R Z511 u90 90),(R Z6803 u88 88),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R Z1892 u38 38),(R (R Z7503 u88 88) u92 92),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z3372,(R Z5071 u124 124)⟩,⟨⟨(R u15 Z762 15),Z7026,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 Z2177 108),Z7767,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3756,(R Z5269 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5623 u38 38) u102 102) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u94 Z1122 94),(R Z7181 u82 82),(R u94 Z1122 94),(R u94 Z1122 94)⟩,(R u49 Z2551 49),(R Z4252 u126 126)⟩,⟨⟨(R u72 Z284 72),Z6599,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u96 (R u94 Z1540 94) 96),(R Z7291 u82 82),(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,(R u113 Z2947 113),Z4924⟩,⟨⟨(R Z587 u44 44),Z6871,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z2007,(R Z7543 u88 88),Z2007,Z2007⟩,Z3496,(R (R Z5154 u100 100) u120 120)⟩,⟨⟨Z951,Z7066,Z951,Z951⟩,⟨Z2295,Z7839,Z2295,Z2295⟩,Z3813,Z5293⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5754 u38 38) u100 100) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1235,(R (R Z7205 u82 82) u88 88),Z1235,Z1235⟩,Z2664,Z4424⟩,⟨⟨(R u72 Z392 72),(R Z6748 u82 82),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R Z1735 u38 38),Z7397,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u63 Z3037 63),(R Z4965 u126 126)⟩,⟨⟨(R u79 Z647 79),Z6899,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),Z7596,(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120)⟩,Z3596,Z5195⟩,⟨⟨Z978,(R Z7094 u88 88),Z978,Z978⟩,Z2361,Z3868,(R (R Z5318 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z5798 u38 38) u102 102) u112 112),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u26 Z1303 26),(R (R Z7228 u82 82) u92 92),(R u26 Z1303 26),(R u26 Z1303 26)⟩,(R u49 Z2719 49),(R (R Z4576 u100 100) u112 112)⟩,⟨⟨Z455,Z6776,Z455,Z455⟩,⟨(R Z1812 u100 100),Z7459,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u63 Z3238 63),(R (R (R Z5027 u38 38) u102 102) u124 124)⟩,⟨⟨(R u94 Z707 94),(R Z6932 u88 88),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z2142,(R Z7666 u92 92),Z2142,Z2142⟩,Z3666,(R Z5219 u120 120)⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z7131,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,(R Z2476 u44 44),(R (R Z4088 u38 38) u102 102),(R (R (R Z5386 u38 38) u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5478 u38 38) u102 102) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1080,Z7162,Z1080,Z1080⟩,(R u113 Z2536 113),Z4192⟩,⟨⟨(R u65 Z237 65),Z6019,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1410 26),(R Z7271 u82 82),(R u26 Z1410 26),(R u26 Z1410 26)⟩,Z2871,(R Z4696 u112 112)⟩,⟨⟨(R u15 Z531 15),Z6817,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1897,(R (R Z7511 u88 88) u92 92),Z1897,Z1897⟩,Z3432,(R Z5087 u126 126)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z7039 u82 82) u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2189,Z7795,Z2189,Z2189⟩,Z3761,(R (R Z5275 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5650 u120 120) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1153,(R (R Z7188 u82 82) u88 88),Z1153,Z1153⟩,(R u113 Z2572 113),(R Z4298 u112 112)⟩,⟨⟨Z300,Z6725,Z300,Z300⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7308 u88 88) u92 92),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u26 Z2978 26),(R Z4935 u124 124)⟩,⟨⟨(R Z591 u44 44),Z6881,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z2025 u111 111),(R Z7550 u88 88),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3525,(R (R Z5159 u38 38) u102 102)⟩,⟨⟨Z964,Z7078,Z964,Z964⟩,⟨(R Z2343 u111 111),Z7852,(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3826,(R Z5297 u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z5760 u38 38) u100 100) u102 102) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1277,(R (R Z7209 u82 82) u88 88),Z1277,Z1277⟩,Z2670,Z4448⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R (R Z6752 u82 82) u92 92),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z7403 u88 88),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R (R Z3096 u44 44) u64 64),(R Z4989 u124 124)⟩,⟨⟨(R u79 Z658 79),(R (R Z6903 u82 82) u88 88),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2104,Z7617,Z2104,Z2104⟩,Z3633,Z5200⟩,⟨⟨Z982,Z7101,Z982,Z982⟩,(R Z2373 u38 38),Z3879,(R (R Z5343 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R (R Z5806 u38 38) u102 102) u126 126),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1343,(R (R Z7235 u82 82) u92 92),Z1343,Z1343⟩,Z2753,(R (R Z4592 u38 38) u102 102)⟩,⟨⟨(R u26 Z475 26),Z6784,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1817,Z7465,Z1817,Z1817⟩,Z3317,(R (R Z5055 u120 120) u126 126)⟩,⟨⟨(R Z719 u80 80),Z6943,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z2146,(R Z7682 u92 92),Z2146,Z2146⟩,Z3683,(R Z5243 u112 112)⟩,⟨⟨Z1023,Z7137,Z1023,Z1023⟩,(R u49 Z2509 49),Z4104,(R Z5394 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5589 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1088,Z7170,Z1088,Z1088⟩,Z2541,(R Z4214 u100 100)⟩,⟨⟨Z247,Z6291,Z247,Z247⟩,⟨(R Z1471 u30 30),(R Z7276 u82 82),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R Z2880 u64 64),(R (R Z4724 u120 120) u124 124)⟩,⟨⟨(R u79 Z545 79),(R Z6826 u92 92),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1920 u102 102),(R Z7527 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3452,(R Z5117 u100 100)⟩,⟨⟨(R u26 Z875 26),(R Z7046 u82 82),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u108 Z2219 108),Z7816,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3765,(R (R (R Z5282 u38 38) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5669 u100 100) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z7194 u82 82),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,(R u49 Z2598 49),(R Z4308 u124 124)⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z6738,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7319 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z3012 u124 124) u126 126),(R Z4948 u112 112)⟩,⟨⟨(R u108 Z606 108),Z6886,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z2030,(R Z7556 u88 88),Z2030,Z2030⟩,Z3547,(R (R (R Z5163 u38 38) u102 102) u124 124)⟩,⟨⟨Z970,(R (R Z7083 u88 88) u92 92),Z970,Z970⟩,Z2348,Z3847,(R Z5304 u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5784 u100 100) u112 112) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1286 u90 90),(R (R Z7214 u82 82) u88 88),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R (R (R Z2694 u100 100) u120 120) u124 124),(R Z4468 u126 126)⟩,⟨⟨(R u65 Z437 65),(R Z6757 u82 82),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1763 u102 102),(R Z7426 u92 92),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u63 Z3140 63),(R (R (R Z5012 u38 38) u100 100) u102 102)⟩,⟨⟨Z671,(R Z6909 u82 82),Z671,Z671⟩,⟨Z2109,(R Z7643 u92 92),Z2109,Z2109⟩,Z3644,(R Z5204 u112 112)⟩,⟨⟨Z986,(R Z7108 u92 92),Z986,Z986⟩,(R (R Z2397 u112 112) u126 126),Z3886,(R Z5375 u100 100)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R (R (R Z5811 u38 38) u102 102) u112 112) u120 120),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z7253 u82 82),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,(R Z2777 u38 38),(R (R (R Z4610 u38 38) u102 102) u120 120)⟩,⟨⟨Z496,Z6791,Z496,Z496⟩,⟨Z1824,Z7475,Z1824,Z1824⟩,Z3324,Z5061⟩,⟨⟨(R u15 Z732 15),(R Z6952 u88 88),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2156,Z7739,Z2156,Z2156⟩,Z3694,(R Z5248 u100 100)⟩,⟨⟨Z1051,Z7146,Z1051,Z1051⟩,(R u49 Z2524 49),(R Z4120 u126 126),(R Z5405 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5614 u100 100) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1097 u30 30),(R (R Z7174 u82 82) u88 88),(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u49 Z2545 49),(R Z4242 u120 120)⟩,⟨⟨(R Z272 u38 38),Z6447,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1490,(R Z7282 u82 82),Z1490,Z1490⟩,(R u49 Z2927 49),(R (R Z4912 u38 38) u102 102)⟩,⟨⟨(R u79 Z556 79),Z6854,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1980,(R Z7532 u88 88),Z1980,Z1980⟩,Z3488,(R (R Z5129 u38 38) u102 102)⟩,⟨⟨Z940,(R Z7051 u82 82),Z940,Z940⟩,⟨(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124),Z7829,(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124)⟩,Z3794,(R Z5288 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5702 u112 112) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1189,(R Z7200 u82 82),Z1189,Z1189⟩,(R u113 Z2636 113),(R (R Z4334 u38 38) u102 102)⟩,⟨⟨(R u79 Z346 79),Z6744,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7376,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z3016 u90 90) u126 126),(R (R Z4957 u38 38) u102 102)⟩,⟨⟨(R u15 Z622 15),Z6893,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2047,(R Z7565 u88 88),Z2047,Z2047⟩,Z3589,(R (R Z5187 u112 112) u120 120)⟩,⟨⟨Z974,(R Z7089 u88 88),Z974,Z974⟩,Z2354,Z3860,(R (R Z5310 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5788 u100 100) u124 124) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1296 26),(R Z7220 u82 82),(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R (R (R Z2699 u100 100) u120 120) u124 124),(R Z4508 u124 124)⟩,⟨⟨(R u65 Z447 65),(R Z6762 u82 82),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1782,Z7446,Z1782,Z1782⟩,(R (R Z3200 u30 30) u64 64),(R (R Z5021 u38 38) u102 102)⟩,⟨⟨Z702,(R Z6914 u82 82),Z702,Z702⟩,⟨Z2134,(R Z7651 u92 92),Z2134,Z2134⟩,Z3658,Z5210⟩,⟨⟨Z990,(R Z7115 u92 92),Z990,Z990⟩,(R u63 (R u15 Z2417 15) 63),Z4064,(R (R Z5382 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R (R Z5815 u38 38) u102 102) u120 120) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z7261 u82 82),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,(R (R Z2801 u120 120) u126 126),(R Z4644 u124 124)⟩,⟨⟨Z507,(R Z6797 u88 88),Z507,Z507⟩,⟨Z1831,(R Z7497 u88 88),Z1831,Z1831⟩,Z3352,Z5067⟩,⟨⟨(R u79 Z748 79),(R Z6980 u92 92),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 Z2173 108),Z7756,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3706,(R Z5254 u112 112)⟩,⟨⟨Z1070,Z7151,Z1070,Z1070⟩,(R u113 Z2528 113),Z4140,(R (R Z5415 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5471 u100 100) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1076,Z7157,Z1076,Z1076⟩,(R u113 Z2533 113),(R Z4184 u124 124)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5872 u120 120) u124 124) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1404,(R Z7268 u82 82),Z1404,Z1404⟩,(R u63 Z2814 63),(R Z4680 u112 112)⟩,⟨⟨Z512,(R Z6804 u88 88),Z512,Z512⟩,⟨(R Z1893 u38 38),(R (R Z7505 u88 88) u92 92),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3375,(R Z5072 u126 126)⟩,⟨⟨(R u15 Z765 15),Z7033,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 Z2178 108),Z7781,(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3758,(R Z5270 u100 100)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5624 u38 38) u102 102) u126 126),Z35,Z35⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z7184 u82 82),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,(R u113 Z2568 113),Z4264⟩,⟨⟨(R u72 Z285 72),Z6707,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R u94 (R Z1551 u90 90) 94) u126 126),(R Z7292 u82 82),(R (R u94 (R Z1551 u90 90) 94) u126 126),(R (R u94 (R Z1551 u90 90) 94) u126 126)⟩,(R u113 Z2958 113),(R Z4927 u100 100)⟩,⟨⟨(R Z588 u44 44),Z6873,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z2010,(R Z7544 u88 88),Z2010,Z2010⟩,Z3498,(R (R Z5155 u100 100) u124 124)⟩,⟨⟨Z952,Z7067,Z952,Z952⟩,⟨Z2300,Z7841,Z2300,Z2300⟩,Z3816,(R Z5294 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5757 u38 38) u100 100) u102 102) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1236 26),(R (R Z7206 u82 82) u88 88),(R u26 Z1236 26),(R u26 Z1236 26)⟩,Z2665,(R Z4432 u100 100)⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z6749 u82 82),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1736,(R (R Z7399 u88 88) u92 92),Z1736,Z1736⟩,Z3086,(R Z4981 u100 100)⟩,⟨⟨(R u79 Z648 79),Z6900,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2083,Z7601,Z2083,Z2083⟩,Z3613,Z5196⟩,⟨⟨Z979,Z7097,Z979,Z979⟩,Z2364,Z3873,Z5320⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z5800 u38 38) u102 102) u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u26 Z1304 26),(R (R Z7229 u82 82) u92 92),(R u26 Z1304 26),(R u26 Z1304 26)⟩,(R u113 Z2732 113),(R (R Z4578 u100 100) u120 120)⟩,⟨⟨Z459,Z6777,Z459,Z459⟩,⟨(R Z1813 u100 100),Z7460,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u63 Z3241 63),(R (R (R Z5028 u38 38) u102 102) u126 126)⟩,⟨⟨(R u94 Z714 94),Z6936,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z2143,(R Z7670 u92 92),Z2143,Z2143⟩,Z3668,(R Z5220 u124 124)⟩,⟨⟨(R (R Z1020 u82 82) u92 92),Z7133,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,(R (R Z2477 u44 44) u64 64),Z4092,(R (R (R Z5387 u38 38) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5479 u38 38) u102 102) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,Z7167,Z1082,Z1082⟩,(R u113 Z2537 113),Z4202⟩,⟨⟨(R u65 Z238 65),Z6027,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1414,(R Z7272 u82 82),Z1414,Z1414⟩,Z2872,(R Z4704 u124 124)⟩,⟨⟨(R u79 Z539 79),(R Z6819 u92 92),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1911,(R Z7522 u88 88),Z1911,Z1911⟩,Z3433,(R Z5092 u100 100)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z7043 u82 82),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2212 u44 44),Z7796,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3762,(R (R Z5276 u100 100) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5652 u124 124) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1154,(R (R Z7190 u82 82) u92 92),Z1154,Z1154⟩,(R u113 Z2573 113),(R Z4300 u112 112)⟩,⟨⟨(R u15 Z320 15),(R Z6731 u82 82),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1659,(R Z7313 u88 88),Z1659,Z1659⟩,(R u26 Z2981 26),Z4937⟩,⟨⟨Z593,Z6882,Z593,Z593⟩,⟨(R (R Z2027 u111 111) u119 119),(R Z7551 u88 88),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,Z3527,(R (R Z5160 u38 38) u102 102)⟩,⟨⟨Z966,Z7080,Z966,Z966⟩,(R (R Z2344 u111 111) u125 125),Z3829,(R Z5299 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5766 u100 100) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1282 u90 90),(R (R Z7211 u82 82) u88 88),(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2671,(R Z4456 u112 112)⟩,⟨⟨(R u1 Z415 1),(R Z6754 u82 82),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z7404 u88 88),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R (R Z3097 u44 44) u64 64),(R Z4992 u100 100)⟩,⟨⟨(R u79 Z659 79),(R (R Z6905 u82 82) u92 92),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2105,Z7622,Z2105,Z2105⟩,Z3635,Z5201⟩,⟨⟨Z983,Z7104,Z983,Z983⟩,Z2381,Z3880,Z5345⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1364,(R (R Z7236 u82 82) u92 92),Z1364,Z1364⟩,Z2768,(R (R Z4593 u38 38) u102 102)⟩,⟨⟨(R u26 Z478 26),Z6785,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1819,Z7467,Z1819,Z1819⟩,Z3318,Z5057⟩,⟨⟨(R u15 Z727 15),Z6944,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2153,(R Z7685 u92 92),Z2153,Z2153⟩,Z3684,(R Z5244 u120 120)⟩,⟨⟨Z1025,Z7142,Z1025,Z1025⟩,(R u49 Z2510 49),(R Z4108 u112 112),(R Z5399 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5596 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1089,Z7171,Z1089,Z1089⟩,(R u49 Z2542 49),(R (R Z4218 u38 38) u102 102)⟩,⟨⟨(R Z268 u8 8),Z6347,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u94 Z1478 94),(R Z7277 u82 82),(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R Z2883 u64 64),(R (R Z4728 u120 120) u126 126)⟩,⟨⟨(R u79 Z550 79),(R Z6828 u92 92),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1922 u102 102),(R Z7528 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3456,(R (R Z5118 u38 38) u102 102)⟩,⟨⟨Z887,(R Z7047 u82 82),Z887,Z887⟩,⟨(R u108 Z2224 108),Z7817,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3773,(R (R (R Z5283 u38 38) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5670 u100 100) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z7195 u82 82),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,(R u49 Z2610 49),Z4318⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z6739,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7340 u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R (R Z3013 u90 90) u124 124) u126 126),(R Z4949 u120 120)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z6887 u88 88),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z2035,(R Z7561 u88 88),Z2035,Z2035⟩,Z3572,(R (R (R Z5164 u38 38) u102 102) u126 126)⟩,⟨⟨Z971,(R Z7085 u88 88),Z971,Z971⟩,Z2349,Z3854,(R (R Z5307 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5785 u100 100) u112 112) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1290 26),(R Z7217 u82 82),(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R (R Z2695 u120 120) u124 124),Z4488⟩,⟨⟨(R u65 Z440 65),(R Z6758 u82 82),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1765,(R Z7432 u92 92),Z1765,Z1765⟩,Z3182,(R (R Z5018 u100 100) u120 120)⟩,⟨⟨Z689,(R Z6910 u82 82),Z689,Z689⟩,⟨Z2110,(R Z7645 u92 92),Z2110,Z2110⟩,Z3651,(R Z5205 u120 120)⟩,⟨⟨Z987,(R Z7109 u92 92),Z987,Z987⟩,(R (R (R Z2398 u102 102) u112 112) u126 126),Z4052,(R (R Z5378 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z7254 u82 82),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,(R Z2778 u38 38),(R (R (R Z4616 u38 38) u102 102) u124 124)⟩,⟨⟨Z498,(R Z6793 u88 88),Z498,Z498⟩,⟨Z1825,Z7486,Z1825,Z1825⟩,Z3325,(R Z5063 u100 100)⟩,⟨⟨(R u15 Z737 15),(R Z6956 u88 88),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u108 Z2163 108),Z7740,(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3697,(R (R Z5249 u38 38) u102 102)⟩,⟨⟨Z1057,Z7148,Z1057,Z1057⟩,(R u113 Z2525 113),Z4124,(R (R Z5412 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5615 u100 100) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u94 Z1110 94),(R (R Z7176 u82 82) u92 92),(R u94 Z1110 94),(R u94 Z1110 94)⟩,(R u49 Z2546 49),(R Z4243 u120 120)⟩,⟨⟨(R (R Z273 u8 8) u38 38),(R Z6491 u92 92),(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z7287 u82 82),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R u49 Z2930 49),(R Z4918 u120 120)⟩,⟨⟨(R u79 Z557 79),Z6855,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1990,(R Z7535 u88 88),Z1990,Z1990⟩,Z3489,(R (R (R Z5148 u38 38) u100 100) u102 102)⟩,⟨⟨Z941,(R Z7052 u82 82),Z941,Z941⟩,⟨(R (R (R u108 Z2291 108) u112 112) u124 124),Z7831,(R (R (R u108 Z2291 108) u112 112) u124 124),(R (R (R u108 Z2291 108) u112 112) u124 124)⟩,Z3799,(R Z5289 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5703 u112 112) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1195,(R Z7201 u82 82),Z1195,Z1195⟩,Z2647,Z4348⟩,⟨⟨(R u72 Z380 72),Z6745,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7380,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R (R Z3017 u90 90) u124 124) u126 126),(R Z4962 u112 112)⟩,⟨⟨(R u15 Z634 15),Z6894,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z2051 u38 38),(R Z7566 u88 88),(R Z2051 u38 38),(R Z2051 u38 38)⟩,Z3591,(R (R Z5188 u112 112) u124 124)⟩,⟨⟨Z975,(R Z7091 u88 88),Z975,Z975⟩,Z2355,Z3861,(R (R Z5311 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5792 u38 38) u102 102) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1297 26),(R Z7224 u82 82),(R u26 Z1297 26),(R u26 Z1297 26)⟩,Z2700,(R Z4512 u126 126)⟩,⟨⟨(R u65 Z449 65),(R Z6763 u82 82),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1788,Z7450,Z1788,Z1788⟩,(R (R Z3201 u30 30) u64 64),(R (R Z5022 u38 38) u102 102)⟩,⟨⟨(R u94 Z703 94),(R Z6915 u82 82),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z2135,(R Z7653 u92 92),Z2135,Z2135⟩,Z3661,(R Z5212 u100 100)⟩,⟨⟨Z1006,(R Z7116 u92 92),Z1006,Z1006⟩,(R u63 (R u15 Z2420 15) 63),Z4072,(R (R Z5383 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R (R Z5816 u38 38) u102 102) u124 124) u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1396 26),(R Z7262 u82 82),(R u26 Z1396 26),(R u26 Z1396 26)⟩,(R (R Z2802 u102 102) u120 120),(R Z4648 u126 126)⟩,⟨⟨(R Z508 u90 90),(R Z6798 u88 88),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨Z1834,(R Z7498 u88 88),Z1834,Z1834⟩,Z3353,Z5068⟩,⟨⟨(R u79 Z751 79),(R Z6981 u92 92),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 Z2174 108),Z7758,(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3716,(R Z5255 u120 120)⟩,⟨⟨Z1071,Z7152,Z1071,Z1071⟩,(R u113 Z2529 113),Z4144,(R Z5433 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5472 u100 100) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,Z7159,Z1077,Z1077⟩,(R u113 Z2534 113),(R Z4188 u126 126)⟩,⟨⟨(R u65 Z227 65),(R Z5973 u88 88),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1408 26),(R Z7269 u82 82),(R u26 Z1408 26),(R u26 Z1408 26)⟩,(R u63 Z2815 63),(R Z4688 u124 124)⟩,⟨⟨(R u15 Z518 15),(R Z6805 u88 88),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1894 u38 38),(R (R Z7509 u88 88) u92 92),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3378,(R (R Z5079 u38 38) u102 102)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z7034,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2182,Z7793,Z2182,Z2182⟩,Z3759,(R (R Z5273 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5645 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,(R Z7185 u82 82),Z1129,Z1129⟩,(R u113 Z2569 113),(R (R Z4278 u38 38) u102 102)⟩,⟨⟨(R u72 Z287 72),Z6713,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7293 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2965,(R (R Z4928 u38 38) u102 102)⟩,⟨⟨(R Z589 u44 44),Z6878,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z2016,(R Z7545 u88 88),Z2016,Z2016⟩,Z3501,(R (R Z5156 u100 100) u126 126)⟩,⟨⟨Z960,Z7069,Z960,Z960⟩,⟨Z2330,Z7850,Z2330,Z2330⟩,Z3817,(R Z5295 u120 120)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5758 u38 38) u100 100) u102 102) u120 120),Z88,Z88⟩,⟨Z1273,(R (R Z7207 u82 82) u88 88),Z1273,Z1273⟩,Z2666,(R (R Z4436 u38 38) u102 102)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R (R Z6750 u82 82) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R Z1737 u38 38),(R Z7401 u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R (R Z3092 u44 44) u64 64),(R (R Z4982 u38 38) u102 102)⟩,⟨⟨(R u79 Z656 79),(R Z6901 u82 82),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2084,Z7604,Z2084,Z2084⟩,Z3620,(R Z5198 u100 100)⟩,⟨⟨Z980,Z7098,Z980,Z980⟩,Z2367,Z3874,(R Z5325 u124 124)⟩⟩,⟨⟨⟨Z165,(R (R (R Z5801 u38 38) u102 102) u126 126),Z165,Z165⟩,⟨(R u26 Z1308 26),(R (R Z7231 u82 82) u92 92),(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R u113 Z2733 113),(R (R Z4584 u100 100) u124 124)⟩,⟨⟨(R u26 Z471 26),(R Z6779 u88 88),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1814 u100 100),Z7461,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u63 Z3242 63),(R (R Z5051 u112 112) u120 120)⟩,⟨⟨(R u94 Z716 94),Z6937,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2144,(R Z7672 u92 92),Z2144,Z2144⟩,Z3670,(R Z5221 u126 126)⟩,⟨⟨(R (R Z1021 u88 88) u92 92),Z7134,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,(R Z2478 u64 64),Z4098,(R (R (R Z5388 u38 38) u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5480 u38 38) u102 102) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1083,Z7168,Z1083,Z1083⟩,(R u113 Z2538 113),Z4204⟩,⟨⟨(R u65 Z239 65),Z6167,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1447,(R Z7274 u82 82),Z1447,Z1447⟩,Z2875,(R (R Z4712 u112 112) u120 120)⟩,⟨⟨(R u79 Z543 79),(R Z6820 u92 92),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1912,(R Z7524 u88 88),Z1912,Z1912⟩,Z3434,(R (R Z5093 u38 38) u102 102)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z7044 u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2214 u44 44),Z7807,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3763,(R (R Z5277 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5663 u38 38) u100 100) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1167,(R Z7192 u82 82),Z1167,Z1167⟩,(R u113 Z2575 113),(R Z4302 u120 120)⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z6735,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7317 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u26 Z2984 26),(R Z4942 u100 100)⟩,⟨⟨(R u108 Z595 108),Z6883,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z7553 u88 88),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,Z3536,(R (R (R Z5161 u38 38) u102 102) u112 112)⟩,⟨⟨Z967,Z7081,Z967,Z967⟩,(R (R Z2345 u111 111) u125 125),Z3830,(R Z5302 u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5769 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1283 u90 90),(R (R Z7212 u82 82) u88 88),(R Z1283 u90 90),(R Z1283 u90 90)⟩,Z2672,(R Z4460 u120 120)⟩,⟨⟨(R u1 Z421 1),(R Z6755 u82 82),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z7408 u88 88),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u63 Z3127 63),(R (R Z4993 u38 38) u102 102)⟩,⟨⟨(R u79 Z660 79),(R Z6907 u82 82),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2107,Z7631,Z2107,Z2107⟩,Z3641,Z5202⟩,⟨⟨Z984,Z7105,Z984,Z984⟩,(R (R (R Z2395 u102 102) u112 112) u126 126),Z3881,(R (R Z5354 u38 38) u102 102)⟩⟩,⟨⟨⟨Z175,(R (R (R Z5808 u38 38) u102 102) u120 120),Z175,Z175⟩,⟨Z1366,(R Z7248 u82 82),Z1366,Z1366⟩,(R Z2774 u38 38),(R (R (R Z4606 u38 38) u102 102) u112 112)⟩,⟨⟨Z486,Z6786,Z486,Z486⟩,⟨Z1821,Z7471,Z1821,Z1821⟩,Z3319,Z5058⟩,⟨⟨(R u15 Z730 15),(R (R Z6947 u88 88) u92 92),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2154,(R Z7686 u92 92),Z2154,Z2154⟩,Z3690,(R Z5245 u124 124)⟩,⟨⟨Z1046,Z7143,Z1046,Z1046⟩,(R u49 Z2514 49),(R Z4112 u120 120),(R Z5400 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5608 u38 38) u100 100) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1092,Z7172,Z1092,Z1092⟩,(R u49 Z2543 49),(R Z4238 u112 112)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z6375 u88 88),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u94 Z1479 94),(R Z7279 u82 82),(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R Z2884 u64 64),(R (R Z4732 u124 124) u126 126)⟩,⟨⟨(R u79 Z551 79),Z6846,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1977,(R Z7529 u88 88),Z1977,Z1977⟩,Z3458,(R Z5125 u124 124)⟩,⟨⟨Z917,(R Z7049 u82 82),Z917,Z917⟩,⟨(R (R Z2241 u111 111) u123 123),Z7821,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3774,(R (R (R Z5284 u38 38) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5676 u38 38) u102 102) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1183,(R Z7198 u82 82),Z1183,Z1183⟩,(R u113 Z2623 113),Z4320⟩,⟨⟨(R u79 Z340 79),Z6740,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7359,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R (R Z3014 u90 90) u124 124) u126 126),Z4954⟩,⟨⟨Z618,Z6888,Z618,Z618⟩,⟨Z2036,(R Z7563 u88 88),Z2036,Z2036⟩,Z3575,(R Z5168 u112 112)⟩,⟨⟨Z972,(R Z7087 u88 88),Z972,Z972⟩,Z2351,Z3858,(R (R Z5308 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5786 u100 100) u120 120) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1291 26),(R Z7218 u82 82),(R u26 Z1291 26),(R u26 Z1291 26)⟩,(R (R Z2696 u100 100) u120 120),Z4492⟩,⟨⟨(R u65 Z441 65),(R Z6760 u82 82),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1770,Z7444,Z1770,Z1770⟩,Z3194,(R (R Z5019 u100 100) u124 124)⟩,⟨⟨(R Z694 u30 30),(R Z6911 u82 82),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2116,(R Z7646 u92 92),Z2116,Z2116⟩,Z3654,(R Z5206 u124 124)⟩,⟨⟨Z988,(R Z7111 u92 92),Z988,Z988⟩,(R (R (R Z2400 u102 102) u112 112) u126 126),Z4054,(R (R Z5379 u100 100) u120 120)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R (R (R Z5813 u38 38) u102 102) u112 112) u126 126),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z7255 u82 82),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,(R Z2779 u38 38),(R (R (R Z4620 u38 38) u102 102) u126 126)⟩,⟨⟨Z500,(R (R Z6794 u88 88) u92 92),Z500,Z500⟩,⟨Z1828,Z7488,Z1828,Z1828⟩,Z3326,(R (R Z5064 u38 38) u102 102)⟩,⟨⟨(R u15 Z741 15),(R Z6957 u88 88),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 Z2164 108),Z7753,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3701,Z5250⟩,⟨⟨Z1063,Z7149,Z1063,Z1063⟩,(R u113 Z2526 113),Z4128,(R (R Z5413 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5616 u100 100) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u94 Z1111 94),(R Z7178 u82 82),(R u94 Z1111 94),(R u94 Z1111 94)⟩,(R u49 Z2547 49),(R Z4246 u124 124)⟩,⟨⟨(R u72 Z275 72),Z6559,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R Z7289 u82 82),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,(R u49 Z2932 49),Z4921⟩,⟨⟨Z565,Z6863,Z565,Z565⟩,⟨Z2002,(R Z7536 u88 88),Z2002,Z2002⟩,Z3491,(R Z5149 u100 100)⟩,⟨⟨Z948,Z7055,Z948,Z948⟩,⟨(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124),Z7832,(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124)⟩,Z3800,(R Z5290 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5705 u120 120) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1205 u8 8),(R (R Z7202 u82 82) u88 88),(R Z1205 u8 8),(R Z1205 u8 8)⟩,Z2653,(R Z4356 u112 112)⟩,⟨⟨(R u72 Z383 72),Z6746,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1712,Z7384,Z1712,Z1712⟩,(R u63 Z3024 63),(R Z4963 u120 120)⟩,⟨⟨(R u79 Z645 79),Z6895,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z2052 u8 8) u38 38),(R Z7575 u92 92),(R (R Z2052 u8 8) u38 38),(R (R Z2052 u8 8) u38 38)⟩,Z3593,(R (R Z5190 u120 120) u124 124)⟩,⟨⟨Z976,(R Z7092 u88 88),Z976,Z976⟩,Z2358,Z3863,(R (R Z5312 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5793 u38 38) u102 102) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1298 26),(R Z7225 u82 82),(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u49 Z2706 49),(R (R (R Z4553 u38 38) u100 100) u102 102)⟩,⟨⟨(R u65 Z450 65),(R Z6765 u88 88),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1789,Z7453,Z1789,Z1789⟩,(R (R Z3203 u30 30) u64 64),(R (R (R Z5025 u38 38) u102 102) u112 112)⟩,⟨⟨(R u94 Z705 94),(R Z6916 u82 82),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z2136,(R Z7657 u92 92),Z2136,Z2136⟩,Z3663,Z5215⟩,⟨⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z7117 u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,(R u63 (R u15 Z2421 15) 63),Z4076,(R (R Z5384 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5869 u112 112) u120 120) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1397 26),(R Z7263 u82 82),(R u26 Z1397 26),(R u26 Z1397 26)⟩,(R (R (R Z2803 u102 102) u120 120) u126 126),Z4652⟩,⟨⟨(R Z509 u90 90),(R Z6799 u88 88),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1837,(R Z7500 u88 88),Z1837,Z1837⟩,Z3357,(R Z5069 u112 112)⟩,⟨⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),Z7020,(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨(R u108 Z2175 108),Z7765,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3719,(R Z5256 u124 124)⟩,⟨⟨Z1072,Z7154,Z1072,Z1072⟩,(R u113 Z2530 113),(R Z4152 u100 100),(R (R (R Z5464 u38 38) u100 100) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17047 ok17047)
