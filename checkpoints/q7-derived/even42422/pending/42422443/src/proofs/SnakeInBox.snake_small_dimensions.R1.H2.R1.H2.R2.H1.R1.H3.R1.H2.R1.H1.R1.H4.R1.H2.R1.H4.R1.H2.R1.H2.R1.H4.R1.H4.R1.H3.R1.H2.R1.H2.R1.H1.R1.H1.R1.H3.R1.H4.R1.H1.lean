import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s11912 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12348883012) (lf 90119) (lf 90119)) (lf 1663051) (lf 3424567) (lf 6980100104)) (node (lf 10330573015638421454868) (lf 66526426865689) (lf 131948911853603) (lf 122609640308818)) (node (lf 90068884532266470469812234) (lf 1639378441399517228) (lf 954876376337989656) (lf 91266713174028)) (node (lf 94905178124558541550600218) (lf 2105591) (lf 1080959575597105196) (lf 801732000116785190))) (node (node (node (lf 1206980094371930122) (lf 936852083834486844) (lf 1206980094371930122) (lf 1206980094371930122)) (lf 53331750412305) (lf 3211601) (lf 6980100116)) (node (lf 270351) (lf 1794205) (lf 9664004112) (lf 12348194824)) (node (lf 91277957943850287122169870) (lf 111225898279995991998988336) (lf 1134992876326191132) (lf 12348915724)) (node (lf 35738221912093) (lf 8657969249) (lf 1008926169741606956) (lf 93466273382442))) (node (node (lf 26939175837705) (lf 102158438020455122562727954) (lf 3514795) (lf 105015306387506)) (node (lf 2214830105) (lf 1843297) (lf 113259361976336) (lf 12348424200)) (node (lf 26941055115281) (lf 8121147479) (lf 102258474057768) (lf 103358119936020)) (node (lf 516143) (lf 3350935) (lf 138551351017536) (lf 118759604551728))) (node (node (lf 3422773267) (lf 48934106587159) (lf 3539313) (lf 108859436556358)) (node (lf 352291) (lf 62129454243881) (lf 1134992876326060056) (lf 103361072824328)) (node (lf 7852236821) (lf 1153058410315055288) (lf 12885426216) (lf 103361072824340)) (node (lf 1153027620231119008) (lf 3375389) (lf 136354475212896) (lf 114356994572336)))) (node (node (node (node (lf 1543577607) (lf 114361558171728) (lf 1543577607) (lf 1543577607)) (lf 12175328513094792527882) (lf 3473729) (lf 6375899148)) (node (lf 3959660571) (lf 123159866687700) (lf 1008922871206674467) (lf 7248609375)) (node (lf 33538393350187) (lf 7449927727) (lf 1135023662652096536) (lf 93465736462348)) (node (lf 9224227824150620029098) (lf 2023663) (lf 12885426220) (lf 846767996390572070))) (node (node (node (lf 1171471) (lf 7785480260) (lf 1171471) (lf 1171471)) (lf 1513271052884099088) (lf 3424599) (lf 105015709843494)) (node (lf 516119) (lf 2072789) (lf 864770297587662864) (lf 7784792072)) (node (lf 855780147877691534) (lf 16175186128) (lf 8265006121918684200988) (lf 103361341259788)) (node (lf 8389107757) (lf 17249050865) (lf 8855301942174068244526) (lf 846770195682263082))) (node (node (lf 82209907429028706310520840) (lf 14631485651) (lf 3309923) (lf 111057050353732)) (node (lf 2214797329) (lf 15101272273) (lf 131951059927056) (lf 118753161773064)) (node (lf 62125695672337) (lf 16712130775) (lf 119852807585832) (lf 115454224236564)) (node (lf 1564847) (lf 3293453) (lf 117661971955796) (lf 103361072824368))) (node (node (lf 5704491029) (lf 119311441748167) (lf 3424633) (lf 122609103339594)) (node (lf 88859811120682653817520134) (lf 1621357445551800360) (lf 1008906378532012056) (lf 7248609288)) (node (lf 101717107859607) (lf 2072701) (lf 16107044904) (lf 114356457701396)) (node (lf 680003) (lf 3522845) (lf 138555109113976) (lf 7248609328)))) (node (node (node (node (lf 22541666230281) (lf 118759604715608) (lf 22541666230281) (lf 22541666230281)) (lf 61028197556295) (lf 3178821) (lf 7248535564)) (node (lf 33537051025421) (lf 50033349713947) (lf 9663873040) (lf 7785513055)) (node (lf 59927477723179) (lf 1974385) (lf 1135030259721961496) (lf 6979715084)) (node (lf 35738222026781) (lf 9445859000902036996286) (lf 1135012667535654956) (lf 936839989743452198))) (node (node (node (lf 5301723147) (lf 115456506396754) (lf 5301723147) (lf 5301723147)) (lf 16175079633) (lf 3440987) (lf 12818350128)) (node (lf 1319055) (lf 794719) (lf 1116971880478507024) (lf 846767993437601800)) (node (lf 26941189365777) (lf 68727597867123) (lf 136349911810076) (lf 7248609292)) (node (lf 139101174472891) (lf 17248952513) (lf 123157785346106) (lf 936846584397054000))) (node (node (lf 10738606222) (lf 64327135158293) (lf 3178861) (lf 6980100164)) (node (lf 6509830161) (lf 942183) (lf 9150666003643397701648) (lf 97863514603528)) (node (lf 62126769446929) (lf 66528440393833) (lf 138546786959400) (lf 7785021460)) (node (lf 11806492703664705601568) (lf 3440913) (lf 136353669906516) (lf 115454224400432))) (node (node (lf 3691192343) (lf 1777753) (lf 3219847) (lf 972891875097378896)) (node (lf 12215238823) (lf 7315742795) (lf 13825064984) (lf 12348194828)) (node (lf 9076653868811560468630) (lf 14020102025499227553852) (lf 1135023662652096552) (lf 765703199339659302)) (node (lf 1630279) (lf 3490079) (lf 8265123246295321624660) (lf 936846586276347954)))) (node (node (node (node (lf 2885787659) (lf 103361072889916) (lf 2885787659) (lf 2885787659)) (lf 8191291231262545068174) (lf 3293509) (lf 14965833748)) (node (lf 85835946946058649289785356) (lf 1843419) (lf 85771570872336) (lf 6979420168)) (node (lf 59926672416781) (lf 62129722695729) (lf 954848888546983964) (lf 103366441533452)) (node (lf 68723570860061) (lf 8658067521) (lf 16643981356) (lf 846770192460939306))) (node (node (lf 13892968591) (lf 1728595) (lf 3408225) (lf 12818645040)) (node (lf 1237135) (lf 1843423) (lf 8855220860888101011472) (lf 91267250044936)) (node (lf 35737416622097) (lf 8121131093) (lf 8855392004271011168284) (lf 91266444738580)) (node (lf 138551351550108) (lf 3187075) (lf 119859653066816) (lf 103366441533488))) (node (node (lf 1543675923) (lf 64327135043605) (lf 3441009) (lf 7785406532)) (node (lf 12953329809) (lf 7047274567) (lf 927827290380009496) (lf 12348915720)) (node (lf 1523891) (lf 13872528070710259417176) (lf 1080959575597105192) (lf 118759604551700)) (node (lf 141300197728441) (lf 3326231) (lf 123159932829786) (lf 7785185328))) (node (node (lf 14429905047) (lf 53332287348761) (lf 3383707) (lf 114356994695248)) (node (lf 57727649128457) (lf 68726792478765) (lf 15033171992) (lf 91262686642188)) (node (lf 16644513974) (lf 1007735) (lf 819750793317302316) (lf 91264028901414)) (node (lf 12027736550504384708614) (lf 3309867) (lf 9298167939321234718810) (lf 103366441893948))))) (node (node (node (node (node (lf 155655) (lf 972888582535184458) (lf 155655) (lf 155655)) (lf 58829979639883) (lf 3359035) (lf 7785406472)) (node (lf 10330573011789929414664) (lf 66526963769369) (lf 131948912074792) (lf 118754235899992)) (node (lf 12483674283) (lf 1639378441600868396) (lf 1008922871206674456) (lf 93461709930508)) (node (lf 103916399648939) (lf 2105583) (lf 864793387331960876) (lf 101166210678822))) (node (node (node (lf 1206988890464952330) (lf 103361341620284) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 62127843434513) (lf 3162451) (lf 14966128660)) (node (lf 221207) (lf 1843413) (lf 1080943082922639376) (lf 103358119706632)) (node (lf 91277957943850287122137102) (lf 111225898279995991730552880) (lf 102265050841116) (lf 103358656905228)) (node (lf 68723839311917) (lf 8657969217) (lf 1117024657037197356) (lf 101166479147050))) (node (node (lf 44531361882121) (lf 120410953392339) (lf 3539297) (lf 1004411580500721714)) (node (lf 2214830097) (lf 12987084341976450662432) (lf 116557896908816) (lf 103358119936008)) (node (lf 62125695672361) (lf 8121147447) (lf 105557411594280) (lf 4563795988)) (node (lf 1581247) (lf 3178761) (lf 9298239982621621616704) (lf 12348882992))) (node (node (lf 1946361877) (lf 65426781003847) (lf 3277173) (lf 122608835002438)) (node (lf 417827) (lf 66528037642281) (lf 327704) (lf 103361341259784)) (node (lf 1499191) (lf 8389615707) (lf 1080969471201902632) (lf 103361341259796)) (node (lf 565315) (lf 3391773) (lf 138553498501216) (lf 115456506216496)))) (node (node (node (node (lf 2617319431) (lf 114361558204496) (lf 2617319431) (lf 2617319431)) (lf 14631420107) (lf 3506497) (lf 111057050353676)) (node (lf 6107144219) (lf 136354476007638) (lf 702640708586242064) (lf 14966161512)) (node (lf 26941055131661) (lf 16175194287) (lf 1135024762163740696) (lf 12348424204)) (node (lf 9224227823600260169882) (lf 2023647) (lf 954868679756480556) (lf 846767996659007526))) (node (node (node (lf 1140973579) (lf 111058459885642) (lf 1140973579) (lf 1140973579)) (lf 15101206735) (lf 3211609) (lf 1004411579695415334)) (node (lf 86441664369572614215221262) (lf 1745053) (lf 9664036880) (lf 765703198936973320)) (node (lf 1071961176664227982) (lf 17181843664) (lf 116558702215196) (lf 103361878130700)) (node (lf 8389107741) (lf 17249050817) (lf 123156980039726) (lf 936842188229836842))) (node (node (lf 82209907429036952849072140) (lf 1744981) (lf 3506535) (lf 114355585286212)) (node (lf 4362346521) (lf 17248821465) (lf 136349106503696) (lf 6979715080)) (node (lf 35737416572945) (lf 16712130743) (lf 123151745122344) (lf 118753161773076)) (node (lf 1581121) (lf 3326221) (lf 119860995244116) (lf 103361341259824))) (node (node (lf 10182981046451145187346) (lf 9076798002144061571222) (lf 3449251) (lf 111057922941002)) (node (lf 12215238823) (lf 1621361843598311464) (lf 12885426200) (lf 7785480200)) (node (lf 135802102669479) (lf 70926889558125) (lf 16643981352) (lf 7248609300)) (node (lf 178126521409602) (lf 3359007) (lf 8043735292514105196622) (lf 7785480240)))) (node (node (node (node (lf 1188972292932182022) (lf 118759604781144) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 43435743043599) (lf 3195205) (lf 4228251668)) (node (lf 18143888187405) (lf 12765696389844703002650) (lf 1080943082922508304) (lf 91262015340552)) (node (lf 59926403964941) (lf 62129856946281) (lf 1135043453861691416) (lf 7248150540)) (node (lf 68723839311931) (lf 8658067577) (lf 14227767340) (lf 91266713714726))) (node (node (node (lf 5301723143) (lf 7785513064) (lf 5301723143) (lf 5301723143)) (lf 15101206673) (lf 3539291) (lf 6375899184)) (node (lf 1564833) (lf 778331) (lf 1134986279256424464) (lf 91264028819464)) (node (lf 62125695688749) (lf 8121131123) (lf 138548935098396) (lf 7785480204)) (node (lf 139101174472861) (lf 17248821441) (lf 131953878499386) (lf 97863514603568))) (node (node (lf 13959831694) (lf 64327403610181) (lf 3244397) (lf 14966128708)) (node (lf 6510092321) (lf 942187) (lf 85764591550488) (lf 97863783038984)) (node (lf 3959873587) (lf 70926621122665) (lf 864786790262095912) (lf 12348588052)) (node (lf 96718788228421268288176160) (lf 3457297) (lf 123159664394326) (lf 118753161936944))) (node (node (lf 5838675991) (lf 53332287348821) (lf 3391869) (lf 114356189388880)) (node (lf 26940786663433) (lf 7315742763) (lf 14227767320) (lf 103358119706636)) (node (lf 136902151184567) (lf 16980598973) (lf 1080987063388209192) (lf 765703203097755686)) (node (lf 47834057990151) (lf 3162407) (lf 8855446078252865290324) (lf 97863783481394)))) (node (node (node (node (lf 5033271307) (lf 103361341325372) (lf 5033271307) (lf 5033271307)) (lf 8781650092566125297806) (lf 3342661) (lf 111057050353684)) (node (lf 10478020867438799962132) (lf 1794261) (lf 79167790317584) (lf 7247855624)) (node (lf 59927477723149) (lf 62129722499121) (lf 864776894657429532) (lf 12348588044)) (node (lf 4362575917) (lf 8658034801) (lf 16912449580) (lf 972870983906361386))) (node (node (lf 1187857) (lf 63228026216531) (lf 3440993) (lf 6980100144)) (node (lf 1826959) (lf 1827035) (lf 8855256889685120040976) (lf 93461709930504)) (node (lf 62126769446959) (lf 8389566549) (lf 8265123215508996046876) (lf 93461709930516)) (node (lf 532543) (lf 3219847) (lf 123158187999296) (lf 12348588080))) (node (node (lf 3422724115) (lf 14564368595) (lf 3457393) (lf 14966227012)) (node (lf 15100813457) (lf 7047274535) (lf 954848888546885656) (lf 103358656905224)) (node (lf 4094058517) (lf 141303956054201) (lf 12214255656) (lf 12348882964)) (node (lf 1153027620231151800) (lf 3408153) (lf 131956025983066) (lf 972888576092618800))) (node (node (lf 48929945346069) (lf 66526426882073) (lf 3506559) (lf 115455701016658)) (node (lf 1400875) (lf 68727060930605) (lf 16107044888) (lf 101166210138124)) (node (lf 16644571321) (lf 1007727) (lf 837765192095219756) (lf 936839987327270950)) (node (lf 14362984647) (lf 3359023) (lf 14966128703) (lf 103366441926716))))) (node (node (node (node (node (lf 155659) (lf 111063023288394) (lf 155659) (lf 155659)) (lf 12175328519692063694914) (lf 3350935) (lf 6375505932)) (node (lf 10330573015638421454856) (lf 12691900407449987498068) (lf 16107044899) (lf 122610042863704)) (node (lf 1425579) (lf 7584211023) (lf 1080980466318344216) (lf 101166478606348)) (node (lf 103916399583387) (lf 2105567) (lf 12482723884) (lf 101166210711590))) (node (node (node (lf 1206988891270258698) (lf 103361878491196) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 62128917192721) (lf 3277139) (lf 14966161428)) (node (lf 221199) (lf 2072801) (lf 783705503087034384) (lf 6979485704)) (node (lf 96218744414351) (lf 140753663541456) (lf 105563585773596) (lf 936852081955274764)) (node (lf 68723839311901) (lf 8657838145) (lf 1135039055815114796) (lf 7674692304856976687146))) (node (node (lf 44533509398541) (lf 119861130461395) (lf 3162467) (lf 122608835559494)) (node (lf 4362346525) (lf 12987084341976450596896) (lf 119856431841296) (lf 4563795976)) (node (lf 35737416605713) (lf 7986798679) (lf 360488) (lf 108856349163540)) (node (lf 1564859) (lf 3211529) (lf 123159127523406) (lf 12348915760))) (node (node (lf 46731190542357) (lf 47834326425623) (lf 3309941) (lf 936859779543466058)) (node (lf 56628540203047) (lf 1621361844068098150) (lf 131948911853592) (lf 103361878130696)) (node (lf 11437512784544503578646) (lf 8389615675) (lf 14227767336) (lf 7785185300)) (node (lf 581699) (lf 3473693) (lf 136355548954736) (lf 118754504278064)))) (node (node (node (node (lf 4764803079) (lf 972892980581695570) (lf 4764803079) (lf 4764803079)) (lf 1712331) (lf 3522881) (lf 114355585286156)) (node (lf 1286173) (lf 136354476007636) (lf 79167790186512) (lf 7785480287)) (node (lf 59926672416811) (lf 16040714415) (lf 1135026961187029016) (lf 103358119936012)) (node (lf 1548349) (lf 1958111) (lf 1080969471201902636) (lf 91266444984358))) (node (node (node (lf 3154255887) (lf 114356994768976) (lf 3154255887) (lf 3154255887)) (lf 16174948559) (lf 3277145) (lf 105014769516586)) (node (lf 1319067) (lf 2072733) (lf 954842291477250064) (lf 91262686642184)) (node (lf 26941189365801) (lf 7852679251) (lf 123155772080156) (lf 7248314380)) (node (lf 68723570745373) (lf 17249018097) (lf 131953073193006) (lf 101167015542832))) (node (node (lf 82209907429036952849072136) (lf 64327135158341) (lf 3211625) (lf 122609505796164)) (node (lf 6509830169) (lf 141302345375905) (lf 138548129792016) (lf 7248150536)) (node (lf 62126769446953) (lf 16577650871) (lf 131948911886376) (lf 6979715092)) (node (lf 11806208975238779502624) (lf 3375377) (lf 123159530176596) (lf 103361878130736))) (node (node (lf 1237015) (lf 9076798002144061472918) (lf 3539321) (lf 111058459811914)) (node (lf 1425575) (lf 7449976939) (lf 954868679756480536) (lf 7785512968)) (node (lf 9076653869361651925142) (lf 68727329366077) (lf 16912449576) (lf 7785480212)) (node (lf 21743837250) (lf 3408159) (lf 8265096221399022469198) (lf 7785513008)))) (node (node (node (node (lf 1188972293469052934) (lf 12348915816) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 114912858300615) (lf 3227973) (lf 6375735316)) (node (lf 33537319477261) (lf 12765696389844702937114) (lf 702640709660016656) (lf 3221323784)) (node (lf 33538393350157) (lf 70926084186217) (lf 85764860084252) (lf 7785021452)) (node (lf 4094124061) (lf 8658067569) (lf 15033172012) (lf 91267250585638))) (node (node (lf 11745239183) (lf 16174948497) (lf 3318163) (lf 122609505796144)) (node (lf 1826977) (lf 778327) (lf 7084333429808762830864) (lf 91266444738568)) (node (lf 35737416622121) (lf 68727597867093) (lf 8265069172313467502620) (lf 7785512972)) (node (lf 105565801365660) (lf 9482761497348356702400) (lf 113262583201856) (lf 97863783039024))) (node (node (lf 114359947894926) (lf 48933972254741) (lf 3285391) (lf 12818677828)) (node (lf 10805813393) (lf 13060808272824844697634) (lf 864776894657298456) (lf 97864319909896)) (node (lf 12483739827) (lf 66528306077785) (lf 11677319208) (lf 111063023042580)) (node (lf 11806492703664705503264) (lf 3490065) (lf 131955757547606) (lf 6979878960))) (node (node (lf 5838921751) (lf 48934106603545) (lf 3416479) (lf 122609505992784)) (node (lf 57727649128487) (lf 7181262891) (lf 14362001432) (lf 6979485708)) (node (lf 12886417590) (lf 17249050813) (lf 1117024657037197352) (lf 801731996492890150)) (node (lf 12027736550504854511682) (lf 3326247) (lf 9150593983432754987092) (lf 97864320352306)))) (node (node (node (node (lf 5033287691) (lf 909830485801779260) (lf 5033287691) (lf 5033287691)) (lf 1712209) (lf 3162439) (lf 122609103093780)) (node (lf 10478020867438799962124) (lf 16980336853) (lf 783705503087001616) (lf 91262015406088)) (node (lf 1433647) (lf 70926084153393) (lf 10469343260) (lf 118759604551692)) (node (lf 4362575901) (lf 8658034785) (lf 1008922871206674476) (lf 93465468076074))) (node (node (lf 9346855575561) (lf 102158438020456222141603906) (lf 3473761) (lf 7248273456)) (node (lf 8191210140627507527822) (lf 1827031) (lf 105562780467216) (lf 93465468026888)) (node (lf 62125695688721) (lf 13724936103172250681428) (lf 9298239962830412316700) (lf 97859890708500)) (node (lf 516155) (lf 3252619) (lf 131954281152576) (lf 108863999754288))) (node (node (lf 5570207763) (lf 14497259730) (lf 3482023) (lf 122608834904134)) (node (lf 15101075617) (lf 108203214782563847118569510) (lf 1008892084880637976) (lf 909830483788398600)) (node (lf 7852236851) (lf 140754200477912) (lf 1080963973643681832) (lf 12348915732)) (node (lf 9445602264933595545760) (lf 3424537) (lf 136354072559706) (lf 111058459639856))) (node (node (lf 48929945346057) (lf 66526963769429) (lf 3539327) (lf 122609640210514)) (node (lf 32438747504683) (lf 1639378441600868458) (lf 16643981336) (lf 846767993437601804)) (node (lf 1531963) (lf 974959) (lf 864786790262095916) (lf 91266713255974)) (node (lf 1687751) (lf 3440943) (lf 12818186248) (lf 103366441992252))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 972891881070067792) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12175256455500754599946) (lf 3408193) (lf 14965440524)) (node (lf 10330573015638421438472) (lf 12691792317210438565912) (lf 16107044931) (lf 118754504335448)) (node (lf 1523883) (lf 7584210991) (lf 1117009263874179096) (lf 846770192460890124)) (node (lf 138001394393259) (lf 2056431) (lf 1080966172666970156) (lf 7674692302657953431590))) (node (node (node (lf 1206988891270283277) (lf 103361878523964) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 1513271053890756686) (lf 3342675) (lf 14966226964)) (node (lf 188431) (lf 1843357) (lf 837748699420786704) (lf 7247921160)) (node (lf 131403384971431) (lf 17181843694) (lf 7822284264148849655836) (lf 103361072824332)) (node (lf 4094009373) (lf 17249050873) (lf 105564793733166) (lf 846770195413827626))) (node (node (lf 82208726765350394861289480) (lf 14631469267) (lf 3260771) (lf 14966784104)) (node (lf 6509830173) (lf 106390194929471083827036192) (lf 123154966773776) (lf 114354578391048)) (node (lf 62126769446957) (lf 7986667575) (lf 116553870049320) (lf 114354578391060)) (node (lf 1564855) (lf 3326217) (lf 131955220676686) (lf 12348981296))) (node (node (lf 5704458261) (lf 103367511432038939215052822) (lf 3252619) (lf 111057654505546)) (node (lf 88859811084653856798556166) (lf 13282196226605860044840) (lf 360472) (lf 6979878920)) (node (lf 101717107957927) (lf 16980598971) (lf 15033172008) (lf 114356189265940)) (node (lf 614467) (lf 3490077) (lf 138554572243056) (lf 118755041148976)))) (node (node (node (node (lf 22541129293831) (lf 118759604682840) (lf 22541129293831) (lf 22541129293831)) (lf 1695823) (lf 3547567) (lf 14966128652)) (node (lf 15944730714125) (lf 1794139) (lf 864770297587499024) (lf 14966227048)) (node (lf 33538124898317) (lf 131957436039342) (lf 1117015860944044056) (lf 118753161773068)) (node (lf 35738222026797) (lf 1958079) (lf 1116998268757737516) (lf 936839989206581286))) (node (node (node (lf 5301739535) (lf 114356994801744) (lf 5301739535) (lf 5301739535)) (lf 14027448465) (lf 3359067) (lf 12819300400)) (node (lf 1319063) (lf 1826911) (lf 1080943082922672144) (lf 801731996492808200)) (node (lf 35737416622125) (lf 7852679219) (lf 131951865233436) (lf 114356457701388)) (node (lf 106115557187741) (lf 17249018049) (lf 105565599039546) (lf 846774590507466800))) (node (node (lf 82209907429036952849055752) (lf 46734814781461) (lf 3309929) (lf 122609640030276)) (node (lf 4362346513) (lf 876647) (lf 8855446040869469945872) (lf 7785021448)) (node (lf 62125695639569) (lf 2039929) (lf 136347495268392) (lf 7248150548)) (node (lf 11806492703664705601584) (lf 3408145) (lf 131955623329876) (lf 114354578554928))) (node (node (lf 1677910023) (lf 9076798001593970114710) (lf 3187075) (lf 945870277333106768)) (node (lf 1491111) (lf 8255283307) (lf 1008911876090232856) (lf 3221389324)) (node (lf 9076653869361651826838) (lf 14020102025499227619388) (lf 1080980466318344232) (lf 7785512980)) (node (lf 178126521409602) (lf 3440927) (lf 8265123242996786741326) (lf 97864320057394)))) (node (node (node (node (lf 1812045835) (lf 12348981352) (lf 1812045835) (lf 1812045835)) (lf 8781650092566125297862) (lf 3260741) (lf 14965669908)) (node (lf 33537050976269) (lf 14698569931) (lf 7084252365015470014480) (lf 103358119641096)) (node (lf 59927477755949) (lf 62129722695761) (lf 10469310492) (lf 97863514603532)) (node (lf 68723570860077) (lf 8658067553) (lf 16107044908) (lf 101166478655530))) (node (node (lf 13892722831) (lf 1080987069898670224) (lf 3375457) (lf 6979838000)) (node (lf 1269903) (lf 778319) (lf 95667175669776) (lf 91266713174024)) (node (lf 26941189333009) (lf 8389599349) (lf 8265096193911231774748) (lf 91262686642196)) (node (lf 138551150198940) (lf 3162371) (lf 116561118134336) (lf 97864319909936))) (node (node (lf 13959954577) (lf 64327403610133) (lf 3375473) (lf 7248535620)) (node (lf 12953329821) (lf 7449944167) (lf 10469212184) (lf 118759604551688)) (node (lf 1491123) (lf 13872528070710259515480) (lf 954858784151683112) (lf 114361557975060)) (node (lf 106115557171361) (lf 3326229) (lf 136353804124246) (lf 7248314416))) (node (node (lf 84023517546404981246148614) (lf 66526963769431) (lf 3539325) (lf 122609506025552)) (node (lf 57727112241161) (lf 62129722712109) (lf 14630469656) (lf 7247921164)) (node (lf 136352328261814) (lf 140754468946108) (lf 1135039055815114792) (lf 846767993437683750)) (node (lf 12027664488512300269574) (lf 3162411) (lf 9298167936022699835476) (lf 97864320385074)))) (node (node (node (node (lf 24740957921293) (lf 936852083566051388) (lf 24740957921293) (lf 24740957921293)) (lf 62128917192783) (lf 3162443) (lf 114355585286164)) (node (lf 270359) (lf 2072795) (lf 864770297587630096) (lf 3221389320)) (node (lf 26941189349415) (lf 62129454063665) (lf 1080949679992438812) (lf 12348882956)) (node (lf 8389140541) (lf 8658034753) (lf 1080980466318344236) (lf 93465736511530))) (node (node (lf 18143082815497) (lf 102158438002440724053245970) (lf 3490145) (lf 7785406512)) (node (lf 1318945) (lf 1827023) (lf 8265006115321614434320) (lf 97859890708488)) (node (lf 35737416605737) (lf 2023543) (lf 95660598984744) (lf 12348424212)) (node (lf 516151) (lf 3285391) (lf 136352327729216) (lf 114361557975088))) (node (node (lf 5570224147) (lf 1761367) (lf 3506545) (lf 108858899685446)) (node (lf 319523) (lf 66528037642343) (lf 1080949679992307736) (lf 936852081955274760)) (node (lf 7852154901) (lf 140754200477880) (lf 954865381221548072) (lf 103358656905236)) (node (lf 1153027620231151776) (lf 3473689) (lf 131956428636256) (lf 114356189265968))) (node (node (lf 48929945329673) (lf 53332287332377) (lf 1008892084880695324) (lf 115455969452114)) (node (lf 90068884478223274941366282) (lf 1639371844329750572) (lf 16912449560) (lf 91266444738572)) (node (lf 33539064487979) (lf 115457138689183988937637950) (lf 11677319212) (lf 91267250126886)) (node (lf 14362984647) (lf 3522863) (lf 122609505796104) (lf 118759604551748))))))
set_option maxRecDepth 524288 in
private def p11912 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4e42a148578032008a401c31905d118a617983ea81e3071c0e480f083cb0b640f245c7803200920bbc34f02ed07e616c800d03f113060e381c302ea18a2111c3071005088611084c10b8a088c26344c1844a087c26042218992171c11085de87030e041c4832690a3002c00a820f03d511261cb844887ab0f540ea447781a2088423b484d835a06642c3446f88de0b0a1d9c4f90766174a232c46509f920d61b184028baf20d42eb828309e920d613b827909f9203e038844a8a17144c13b850a8ba309fc2e8446584fa13ca225c39d019a0a0c2254209833e08221a3c465067901d603a834688f711ec0f6447381a611ca1e6c429107e012a03dc0d1056201341e683d3037a10f403d82c681d3002c074480780c6030404d437186c60dc2401c13d06411c2606687088e3b053c0a4854e8e1309fc224c2c308920dba201c39708050fa6053804c868f0d1c0b2429387d20272147c08b0525090e121828e8daf008c23ec3cb083511ee1758479889a104a23bc02f009511d6163885d010d11c606b83b103bd115e20583bb058d10a61cb81f484cf10a4133444b858e21740424181818e08940a4801f1006060421e80a507a6012a1f6c3e307d90fa61f484768807112c0fa421b81160d8c14a4181818e11c207ec36504360c1c07e84570e3a100c0c0812083a703141d181d287ab0f542054473874a074a238c80308df1b5c04e446b877a07d2231c6d703e90606052818088bb07d422dc3bb08bd11561df841688970dc4224c445087103760e180dc87b310641ec43ef81560fba220c02f009910d61268742881f1c443f481130f3910360f1884c878b045438442c5873a214210dc395101d06ee0dd83c4808f030c02342098376201a095c2b3043502ce059812a83ab06ec0ea41218382048207fc0e101fd07d615882c483cb07940fa41f983ca07e2074c0df01d1039e06f80e68247070409141e783ce082211fc1bb106907460dd81d0839f06ec0e741cd837607320f4c1e9047d07de0f281f6847b07a411e429585660a52202c40f08190ffe20783fe8157110405543e788820f9a1eac44107a901de2028076879710141e543c7880a0f1a1e4c4350791111e22e845a885311ac214444588ea11ca0dec479037910be23c842e880711e4201442d88aa118a215c4550859108e238842a884311c421043eb88de0faa003c46f000d0fc6237842286ff11f41bf43ef88f60dfa16ec44b05b90b5622382d487d7111416a43d988920b52055c3f101550ede1f780aa837b0fac055407787b201da003c3b7000d06060de818085270acc1494267856a099a103c1e7040d08160f38204848307a412042c385620b0a386c0d310ad07860e1870c81bb03740f0480381a2200a1dcc3a507710cae0f1832a84330afc10c4217857e085a0b8c1c702e1062e0e2818a831307140c4426f857a09ba136c2bd04d909ae15e826a82db071c0b6483d838a20f20edc1c303b507760e181dc851f0af4147485f8102217621d83dd88d60f7204cc0c3003e011c052809887db0fb4055440188d6100242dc30b064d119620c846490b3035c0ef485785620e941614855873a09f432d80c70886026c1f4c40f07d12126424849b028e128a424c14502a21532163c2b1058d1a0621d846988d611a232dc2b1018e0b0a313c6270d02093c32d47e38fb21d4412787e28fab13f400884ca82230bcc070811104511c361d581dc87f721241fd470787260cdc1b747038e061c24383810d0e511c2641b81090e111c0e381870d02221c4a3d4c1150f5107ae0f181ea8203038400c810083df044c0f743b384f609e42f041e1876607823e0c73f0d8201fc3e046ff81f203cc37f47798d6e1b3407a86e887ef1de407b87d483df0bcc0f180e1003204041fb81ee883310d420c485388360f5e20283d690a309f4161481383860ecc06e81dc90230c1c0e0813d005a0482407c30705f60c82403c39903a1200e15883a1044a0b123ffc0d903bd07b60f181ec88a70afc15e81fe80af036c229405380ae02c40294165837e0592107c20f08250ee60dd83b88eb3059c077471d88f20fea36bc43907c711d41f14453806a0152228c1c3075e05cc0f0443f8386078210dc08b052900e615f803904350f1615880d307720b141dec40b0777110421f43b981a60752180c03501b20142114c2d508a20c02107c471078905be40787ff02de200c0f3881103da10541de845305e21f0418c82ff02321c720b7c16f03c61ffa0b7c7ff102621440f684130776108420883b90846083c0b78758841f1b5c105820d041e2044403871d00860c5c114485184b21d62228c45108de1112427c2f105fd21360f68301101b1054233c46708a50fde40683f69097060c0ac441f883e20362378410865709640f7428f869a01e4135416f851e0a5c40681e9065a0174120412b816202bc095838902dd0ca6194838306550fd6178830084370c3410d43c187820fd2424c47908ad211e237841e883b0ee420e484588de0fda212c36d06010efe1df8424889b0eec22642d185d60b4419e48438602210620f846f08a104a60e4812887e711bc1f9483f887a0f4e22e83d283bf070c0ef483d835e035c0ef41d38376074a023c01f008d1ea608c810b0f5120ee18f831b102920e60f1825503d520de08d811702221c0a41ac0d303a1) (ReplayFast.packedGroup 6 0x64c07a80f903121ada08ac31f058a15a2084c11502110d1639186fd02fe1a5a198c1a9034e066c29e88590b850b9e23c81ec85230e1c1c18377052105fe16d817e855f0c642cb4115855e0b9c08b8115078a1cb439a86f704f60cac380841101ea0fcc1a780850d350b9e17380f501f21b8c08c870304f61bf2173c38707060ddc1a7834506320464241857709021564381872b0e461bcc17c812706561bf4208841305b61134173833107d50d16394881b104e1d8c3d4832b04f610443c583f306890d3e08e813102660c3c11784a2868b021437142af855e0d141c3838306ee151407a80f90d6e0c642d2834786da1ae21a2c2af0a8a0d0607a80f90d610abe157838707060ddc1a080f9068a0c640c981898eb206221a2c6ed02c21a9a1a0c3830a9a15440d5851510b2150c09d88490a7e00d4174c0d500a10abe1c3838306ee0abc18c854d01f21b9436d86a3041a096443386dc855f206c413876304b20abc162c0f90dc50abe2a8854705460aac14d854b0a2a15240638834852b05342c442918b4a064c0cf81ab0b1a20f428f41938b4a161c14a819310b216320bfc1ed0016104420d841307e60f1c22682e8821304240bf8117022a1cba0bfc72502322082084c109070e0e0c0bf80f50f1e1e1c18c8377055d05fe2a68319104220bc0b08768821305fc13d810882ff0e1c1c1875903120ddc0bf4189870e062413dc127020905fe1c1875904f60b140cc817f024e040a0ccc1df10b20a540a780d9092a129c0cc84b282ff05fc18c85a50b0e064c2c6417f8fe21eac0bf82910b0d0b1607c86de84f715342a8854104f60c6442c88210326150a157c5a506da1e4214ac51f109a1692148c319029a160c3f841098522045c08487aa8523208408687a484f714542a685510a820c640cc882084f3033423a425d8726097213bc3970e1103f60cb80fc84cf0a0c2e840ff822603fa132c3b1087d03a607b80e884c7031c214423f874a08fa07fc01905e603fa12ec27d058905961a18164848305442c4423b857e00dc05e421f818a033c065848a8427084c034806309d9084e26a80670a4d06ee1d281ba84230bec1ca832083bb035c0ee42038116080a104c0c70135080e063809c83ff110c20283b883f7172413c85cc8067017416c82db006607ec0af81ff08a61d6431541ff857a0afc0ff41fb85b207ea0ffc1ff0c8507ee15e82bf03fe19120f9c3f30785017602e860680eb0384314405d80ea01720f3c17d03dd06f620d83cb10ad04ae23e8024810b0b6c00580f701cd01ce06983a503aa0ef4386405d8c3a186400e81ed082a119c31282f107f2185a019c2bd057e07fc33140318226171c010c47d03d50076329868f02561a3c019838505720e2c0f58411082e0fc421681e703f608e4196862300ba07a4104833d00c6008400e827104f209741ae85f480430dac345401d86c600cc0f5841107e207a4039841b0796078c2fd82b9055e0afc0de808500ea19a4307801d003617b42448021040600c400383eb01920edc0f9834504cd06f61b181e30556021403a86690c1e00cc03983cb0bf60ae415782bf003a006c23f8535000e07cc229865c810b0a4403a8668803b0334161843b086e0f7421781bd010a0a5400e803d0041082634781fb0c460ae415e8033069e0cb40f5841107e201740f4827b10d9079e0f381fb90de19f20f3c68f03d610441f8832d04820174311418190be0b0a095c2590c4501d615d82bf041500ce23682b900660da410f86850476092c12d81810c46194c33e868f00ba0cb4195841107e209041b1815f0c8e079c0958431086610bc345860f0802101421b836b012601d410482c309d213bc0b9850e83cf087c342823b0302096c33e868f065a188c02e824b0ca60cac20883f10482022c0198363108e11b42fd82bd055e0afc307868b01260dac0f3821103f61972108c26504c6084c10883ee8477087c34282b9057a0a2210fc21f04e209dc311421f84e221bc12e41818496096c31186530cfa1a3c195805d10a500ce1c68385057e188c11d8033055a060410e83250682087c03484d8843f0ae427c821f09f50d0615c82bf0a06140410f8504830300cc156823b0c461a2c15c82bf0cea0834334860f0ca60bc400d886903d6140c26d85010836105404b83cb08ce0fd417e8181060a21aa019c23b0c4614244348652806300c4019800684770ae415485110556138406382bb0a1a092c236838507161a3c1a0834f06ba096c329867d03d608ec1a343418572144423682bd0a26142c1a0839d058610ec234835884ef1a3c236838505720e2c342835d04ae141c13b850290df0af415d82488a1f144419b850e90db0a2c342486b8742008401180c70232116c0fa485390a601aa211c423082521a612c868e88b7116c191446d857a13d2174c2e908da004a433c2f109810b161588335058a1a041ab447988f20ba2401c0f91005008e00d8022802f005c0034865851a0d2414441e780360bc40f3410185e6044c080486386ce0dda074c2db01d1210e00d82f11086079a430c07f002911b609e80e6889f0e7c1ab81d5080a11b2175c2eb0833113c20c81ea87830f0420d4155838a071c0aa44c183d6203417f424f849e07aa1fcc31902320bfa1e4c3f90792171a078c0f10981160e0bf858290bb10041db41398a7e)) (q (ReplayFast.packedGroup 6 0x334032885f0cb5051e19a836e828710ec21c8469088a0d5c1bc8706827308d4194412f80ce1462010c13906520082096c12f027e04b42d3412f8aaa04bc2b04139828608d40104137873a0b1a09ac231065104c60988137026a04fc09684b4826b12a409a84a4826f04c424d849d025e127a098c1310282052c09b857c826304e40a281310aa5050e010830b0286051c0a0812d096d051e0a18021028e128203cc07902e1051e18581310aa9050e2a284ab00420c2c09b857e8277018c0338538821305cc1af40378212050c01b411d8bca0a042e7410b80e2059206ac3a508d608fa059c3a1058d02c6058813b0b2d02b614185be80af015c2cb409f81160a4c1b84087818e118c1014083810e027c041409b8146026a01bc0d50a89008601b802101b20e0c11d80ad023a10fc06e838906be042c13d80b3031608740a381490946133c2688493097605344074149828207cc27285730aea157408c880f0df61c7c0bf871a828f05240a3811906321c7a0c5c3830476062c0ef410b83261c8408587a2832704640868704831720ec40583191011053607c80f30f05051e40a86d9022e064c3c2412989c6018c28b40ad815a05240998143093902c605881470266050c2a940db81b615a409685ac81b704cc0a1855481b303642b4813f0b7903660a181470ac103560a484a0808b002c0c4403781b60084022803703bd02b605684a3025a12e2056c13102821562022c0db008a02b401040bf84ce1192058c5bd025e16b2056c18d07060e240ef820b015a014c05f80af0162036406a821d02f605d40da835d031609c40b881830252053409f812d0b5105362b9814d0ac5077e26481410ad1075e1ee840108d20594040815f06ad06160eb818481b7011406d802083af0c7c18d876a830b1da418c876681b7050c0998149028e036c0eb820b0941036e1c18389093e154c105830d015e035406d81fd02f606e41ae82a9053e0a24123826e82a30e740668283058d04f6069814c821315140a784aa80af0a542a240378466036c02b80368047061408340218b2e05440228383071200841af8023087e08ec06b82af05420904246849500c61d6a011c02102120c6c0a8813d0076077c40b880110121c7c19c81eb08360f2c011820d1009077e1c4838306be166209ec38907060d7c0ef813d102d008602281510041066642f82c6804306640eb829104160084150c6eb0d4a0cdc0af82a10da206c40ac40218416090424682410416008419c8337095a0aa4150402190521ccc3b6806700c600840134241829e01043998241066e05640d885508523075c10582af02e6055c14882c58da21bac0af86a4855f1c74258429181de055c1208041093603cc1a38739049f057c3c042418e661bd40af871683330e240cc8175015a082c05780d5036a062c0b8884b052204ea0a8c2af021301140848241102904f619c833702a20aa409e4151895a05442c54241906606341c183890ed61cc43748041048202b4029820b043a02fc06c80d501b605ec0da835d04e2062c3c980f30a8605342a5418b870e09ec3ac818a8483126c079815f0f261d643f9420b8416074605c8050821304242cb403780aa00dc187414d874a115c11f410982120e241c1835f03a2053411dc0d9087d05360a682e30a8905362c7814d0a9d083e16d847a83e71b64020872083bf163c0a884b083a30e241c1835f03bd04260848044827715fc09d8588827b16440a884b28213063408481d703a203b408b813c83a307440c681090602077e2a2814f05c612c20e8c18d021205cc07781170a8904f6187853f027a126c01b8050822f03e43bc4109863a0c7c1c183890332042409d814d0a7e00d402880bf01b607440bd854b08160d741dd8271058d04262a180f90dda1a9c3bc815f0eb21b4a022c04503e604240ef81170ff1077e02281f302120e0c1c3838906ee0d7c0ef85a50b46083c16241df8706077c3fc820f86da205a105c38f015a014411d8035061d077e2a882a1029a1ffc2c84199848212a40a6849a82130e1c1c18377021106260098115841e07b2084c1090232045c3934109822a093c0c48109029a0cc20c4c82510321d8412c81890a9a219c2cf8135103a1604186829b0415062618d8151068904561c181df01b20454084819903120d1c1b682a10b490d1e3ca80f30dd5045641288190706077c06c83470f4e09ec3c487270dc203cc08a43478ec20cac20d83cb0e4e1b840208856854315440a784b2849f16342c885430636053c1a2836d105a20a43b6820d0e6620ac01180970796146c20d82ab0542093c1238830868b209440c8761103e0cac20d820d07961c9c011881c852300d409441f3808a208c41981610ed501160f980450522045c08c87188663067c2d2429186320e0c1c3838906ee0d7c2d285a305220b1619b87fc83e707cc0228383070e0ddc0ed87fb0662051c0d4c1a90b8107ce0228383070e0ddc0ed87fb016f16240cf859a815b02b405b80508327002c04281f300250456020849a82130e0c2a8819f0356150c42c8514808b042408a831f070e0e0c1bb8045022e15340c985a501ea03e40c48346808b011408c82c5068a03d437e434582320d12162c27b0e05011618f854d01f208740298697008a12ba08ac31f070e0e0c1bb811506620e1c1c183770a9a) (ReplayFast.packedGroup 6 0x28601680a086171ee43e381610e7d0bfe07b873683b307641da42e784b21f3a15fc0f501f21ae2000c001044d0af61e080e8857705cc14642b989e6159400884c284cf099c17f428981a20c6a137c28903fa09ba13ec03704f9097612e81ea84fb1d3c39d81130ddd09ce01b854484d30bcc2604267901a07b212ec80d05f907ee14185dc806700cc0fd42558b7e0b8c2de4251862e1d3a124c7410f9a057c3d7423b86960d7211bc5450b320b8c2cb42358e9a1fac0af87b284331cfc3e3815f0f59085e0188796842313cc031852a83f707ec279408380c6020a05dc0bb02e907ce01b859683c31f1c39f82590f75053601b840e828305040a641cf806e0842023c037008d06fe06181e0814306fc0504099806e0262080c113020102260448806829b073c0a6859081d70c2c07541658b2605942ca41cf833e067429041a9873e073a0d2c23b0b31068e2c4823f0b29050e271856d0ab6159c2b28071028506463e486c301ee1dda087c10f006e06443814155806e05520d0c0370f2e1f14089870a8137026c263408789ee0e74043414787360d6209ec3ad061902f61d780bc8277158409e8566825b05d413340bb874e02ea084c30b0431036e06881f306f2097204dc499099a124404d84ca81b304ec13e84f2806f00dc06c812d0043008410c40d981b600de01b885b0762042201bc0d9060200da084c1390211051607c82e6827f0e9c1bb4109827e04220a0c141034e14920a0c1a3034214ca001c25500fe20e4142841b00060f1c430413f827e050425e41098ac2051425040d381160d8c10b401d838605ac00e40bd8696042200ec01d04d102ee00e81a8816b00741c8405d803a02f202ac393028d01460d280d2806708d4139827f09e9007600e82bd057600cc12486268067017412882590639007600e838d00a20e14192803301760ae405a82bf00aa088418f83210cee193420c880280a30e341c2832701760ae405a82bf00a208da198c011004d0c7e15c82bf046e0c7a195c043044d0c8605d82b9016a0afc02a82210bfd0c7e1108634863b21bc327431b803e0f32025c0d100950c3e1f1809c83e703440f9430d864e0e241c1835e822b031c08a416d875e05b208cc1190c3d0b1e08c864a8587046433942af82321832150c1190cc90a5608c866e8527046433c4291823219c2032c39d00c90a3e031801101050a1e1c4838306b90a1642981ea83ff031c06280c3097d075e1d281d683c300b41f6809c83bb06bc0ee417f80c605fa0ebc1ff03ad06660668198809b0e640264115872e11ba06ac0d50821005608a801483b7035c0d981e082db05cc0ed40af82e60d2c0b680af08a1052e255814b0b110a06063840284fb04ec03484de84d3061c0ec839084cf0e241c18360849b0eac4314245869209aa10ac2db05cd04de0688136821f063438183c5021d0716010832683371514255801109cd01e61a6807882030f2408041558fda1c5408987a0823f08540fe40a180e22174085404f823e03fa024c0490142013a0a9c3a10336089422d4025812e0092086c1c9021a0714081410d8caa18c43168245021a071c0e48579038a15ec0aa81530c810916078811f0c5903860708019000d089e36b81ec84330ec4193421785260dba0fcc52d00c613e205cc21704320e2405c826e83cb081c20f81ec8233079430486510cae0c5c10e8633065204642cb41e5849a07e415b82b104ce09ec11e81ed0822104c20e8847084207941038227062e19fc32f866b0d0e0a5c134825b0489099e0fc8267049909ee15a82b104a609d61aa81eb08460a12133c2b70562184418b82270842104c12bc32b0c09081e15b82b3040d09360fc8601047a19ec15a82b104ce188412c81eb049a105c12d842b04ae1a0a133c2970cce07b42088847040a1a22126c2b30b9508f615982b5049a0cb40f58455047907e60fc8658840b0adc15982f10409095e03f828683cb0adc15a81e483f31a3415882b703da104c21081f8840f006c10341f9844e0c7c31f40d5883a07e2069c0d301a906a60e3834b0721061e0c38106819f145c00884d6813b030c0d6801f0139013606783d50099066e1d080d1044a0b1a091c30706420fec091413384ce09d412b40b7816e066c0d4409f818606b400f809e81fb04cc07e41df8192077a0dec1bd03d9099e12b825304aa1d42120c26704821f8a13bc3a108ba0c8213ac7e704b21d2a12bc7d90fa6095c3a142678fc6094412c87d0846b174c13a84f883a315ac2b3828309c5063e0c781d10a490826134828883231e6408987ca821f043c41b879e831708d40c5418f831e06840c88584831f14740c78522831706d40c5417f8116082205fc0bf02fe13e2120c4350e9108fe06983a5058e0ef4239423b8b2a0a0c2734235836a032c06284dc84170d8c14741f3866a09f422441df8196030424b41d781a60b1a0bfc0bf02fe0a042e641d1832a16ba0dac0d3018e033426a4081874202020cbc0af03a1064e2eb83b2831713bc0608528806f00dc0ef418180d213720bfc2670bc105261b2819704ed026e141809a80cb0524051806510a905c6038834303ad059613f84e682870e5c0a1409b8726031c04d4143819a09fc0338180813706ac0a1408181820b0c21d843907ba0f8c04d808082870cdc0a182c2829b06ac28d414984fe))) (q (q (ReplayFast.packedGroup 6 0xd6154802880670ab407c40298042024c05b8093046608740148051012606e4361806b00fe033a014c22f012608cc10e813900760ba40cb8029006a0aac0a08033064a08fc0a282fb072a048c36687d70fd2002c07b8188806708cc1388033017e0d240fe826c828305940d140b58bbe09fc1a0406b8466062c10e813902820c84192823f02ae068c03581cf060a02d20abc45f08c20eec20280b303a616ea028c4ff09ae13ac02884f880af019c02b414f80ce06020a6c30507360c8a0a5c0110d3d052607e856881b3036400041458b4e075c2d54143831e0d9c0a0413182620a9c15581b301ae11440a1413188e215a2097c0210d3e1afc0af86ce824b0cec0a440998022069c1478063013101ce09784cd012604942f1828300e504be01085e305060d0c2b64125806e166a08fc28b02dd04661f4844a821f058439e403180620922063c03102be033a052c1c104c60294187843880d706b406382fb00d60dec140404f82d2049402740738bc601cc2e040938272014c18080ed020a0874002854509c609f4087812900ce0ab40d782ab012502263a3808905ce1f82044c7df01121b1c3df81190f9d022604487e0823307ac20883f302ae1d640b180e90ef5045e15e81ea820f041c108410d851a02fc0b740f984260002070c1b503fe14a205dc35b03b1023e05d817a801f003c07040018ea61d7439f875b00021d5c01b820d0eaa0bc418c826680031d4c378875b0d42010c39f803701f2000202bc33b057d00861398021029e015c01b800501da0c04255402183e6008402bc08f0272015a05ec005017a03ba083c06700d2135a07fc17301fb03bc002409987b60f7c1f183d3013103d618f8136818b04bc0624013846202fa006c00d002503ce00681be8157003405540f1801a0dfa05ac22f0b8902a629680690b99003605a80a9001a083430886090c160814423841104ad02d615780a981e2003407a82c701e60a5405a829104b60acc12c80a9052e172a07ac0f1023102d61638253016a0b0a079c23d058d03c607a80f1056e0acc15880fd05520aac14d82a30bf214ec2f7822d045e03cc2d040fd856e0acc07e8299045617aa07ec2b705660ac42f685f1045a0a7c2f985f705f6167207ac0f101ea03f415b820d0c92210c01b863281fb03d400680f1056e0964106861b108600dc30a40f586760032079c2fb003e133a078c657001a03c4343827b0d1103c600682b30562079411e866b0cfe0b2414b85d8816b0ad4158827481530abc15082c704b2081c20f81ea801b1a44149800d0152047c33640a98c7e00dc05483190d1902a61028841109d00363308603056e0ad400681f7083a10440f6865881131ec40af874680eb0654044406b806e0bec13b405d80d602d2027c06b00b901062cb801f0a5d00c60ad815d057d002612a8560800b001401b803100ea010400480f5009e045c18c82690d561a74054884b02be1aba027c005001200c403a8037049a045c0f58417082a10b423380ff0151002602080050012093405481610d49002600280410d6a01d40048031022e07ac2088845009e1af442582c480830014054800501f203cc018800900ea010439c803701e2058412640f183d6106c1e588570ee6041c0c1824e80eb00c400280f101f203cc03a873881e300c400280f100ea1a92078c031000a03d434e807584b202a2018c005006203e4079878c8063001437380f50d65002600486990012001407a869280131bfc002c0f10e2203c43f48009032201d41fb80fd023607ac20d83d707960bfc00280970661002607886370c7601d41fb80fd0fd20bfc018879d029a0022018c0f1109608d2004c009006103c607882fe81ff0db4212830305a60b8c19e40f180ea03dc37c80f100ea0fdc07e80f702c206443be815f0eea212c0ac81e70ee103f617f825901e101d636786cb0d8a0bfc12c82890d9a07ac03a841505a60cbc23386bf02b205f40f786bb1096064408d842480eb1b2c17f86ad0d8a09640f182db03d6104403a86bb02be1afc4258161032103c6367831b0efd033e3af86a30ec61d040a28760818b13cc03484d2804b00940ef821e80d7031431780c501e201ac16d810d038e070c2fe80f702ee11ea035c1c9038601ac31c40c58392070c03540c3859e0b92050c2d705da08a2009c1ed08360f1c20883f305b603dc005808501d20bac42880a1002503060678498812715c42af855701fa15ba047c0370296151202cc24b04820cdc104400980320cac0f182f30126023c206826703da089c1ca8411007a211407f83070646117c055805900120382058c86504dd01ae09881390161009606080c3018a123a002c025012e001403542bf8d521dbc3a882bf0ed900060008188857f05143b2412f80c604ba10bc7f50fde1fdc36a87b7028b0c6401b8145059e099a054c2bf068d028e3e2870b042e1eea03dc0a7014602a403d434380221b221a0c5df00e616f218fc83f009108de0cd82370d95045e08b831e849b0d041264337859204ca0a3c681028d0bfe3a682ff0d3d08fe2de823f0bbd0c962f1823f0b810c86296823f0a490c7e3f486e901e61e4a02bc03700ad0c7615481b8863703dc3f542898d2a03dc37c421f843e1352126c6e101e61e22095c12b03d9070601b8288836306c412641bf838206fa186c01f0e15) (ReplayFast.packedGroup 6 0x1d0a003c74d00060ce400687428007003c001830b002e1f343ac877f00261fac15f87d9006a022438a811b012e04ac00d820d0fb9000e00187a1057e004c17987d90e2a05540038019081a05f40958369011a06da003c7d90e2a07bc034810080070afc425821700b61f1c07d800f0fb21fac15f81e300261b3c001877f01be002c0f68215041e011400a841106260c54064807f00ce0fcc0038117010a00ac0b883fd0241000e00486cf0026063400787d90fd60afc07780ed0eb215a40b58127062e00740448187004601740278025059a000c09d400f80121f6415f8005003e005c10b805b0f8e1b3c007810501de049c0b5801d030e01740128031050a04cc1658375017500c603f817b06b61f9a012c017011a0dd40dc400f8e2a07b420881e302aa1e8400781bc803f00143ac87c6802f0924018810f042d004e3f480170f8a1b3400f87b50eb21df400280130e25005e3e280170eb21ed400fc74f02be1fb200bc7d70d9a1df4002804480270b6c01e803f0086002c06f863d0fae078c23d81ed042a00541cd841107e603a407380710446116422f84010156042c03080168013002400f8009026a0434125803304be0ca411681fd00420132004c009027a05cc009813506220ca407e821d02620092004c3ad064e0ca410e8021026a014400485610ace075c138812c80a30ca410e80510009007e0bc801f0651014600480ea809b00ec3dd87c30f7a03540f5404b82a602cc1be8146808f1b3c0b0869e804b00942b64041830a01043a6401189fe15b4008802e808309440444001800208da01cc001033500be00084cc8053078c1ec81ec802700a40d8810902060ea40e2838106520da4106802f06ba04cc01c82a9002500e618887d30fca1f6c3cd82f504b900be15682c905520aec07e8545018a09f2014c3a9038a037409e82a9051a1f0409984f2803f0874004c0090462007a012c0290942145c2b380a50a89007e00f802500420024014802f0ac212f42dd804109d6004415685c1072e08b42da844107a610f40fa402f805e007c1d88039107a011c084815901da01e2024c5e900e613fa023c0210212064c14587e50e1e044c082879a807300e42ca402f803e035c0b98264803f007c0178029009212ac023851c809305cc0d0816d109602ba023c02f003e05cc0108029008e0c340cd4047805e007c0b9803b80421b0200fc0210052007c2b384c709f200440fc869e803f007c29880290932034401080c109ae054421e83d30231007e0148039003e12442658151050610ec21c83dd07c6020c04d81a700ca05fc15c829d0989007e01c8021003e00ec1388193017e074412181a7008e01241e783e3040607ec27b40478052004404387d4807700e400f8021001200ec02384fd026e10f41e98477045a13c2023c021002215ac0a8839d087a0f4c02580a70252066201dc01f004203d42b5809909f900e6010802909560694273859903360e74225807b04f100be014802501c212f42b08021001213ac008802f088200e2017c02509d614942dd8029097a15841e883cf07a60f741f1843d04c605442e085bf00760a3c0bf827f0b720a742db4025804200a40e58051005e00940238567098e13e4296801100a60f4c204819d039900be0288021001200a40238567098e13e4008822d0b8a00bc02682ad0bc5014e0108441001208b42e24051804206ea023c2310011010606484ea807308b42da402d8082177c01c802d09f6014c06c8047075e00e401685cf03b6077402885e680a700b42e784fb004202d2028c597024a16ca023c047007200b406c40478bca00b401c84fb023a0ab42f3816f051a014440985bd033e011a028c02d09f6047401c816f051a0ab42f385e5031a011c06e85bc808f00b42e7833509f600840d480cb089e101c1bc844500a900e60108041007200b42e780b509f500e601c80510a5d00e604984c9007201042ef818d005a173c15685e7008e036c2f24051805a173c03480930992008427d814b0ad1011e0b98148808300b415285e70b9e015c27d403989f60104297802d0b9e015c01c4041808206740d581950b7a179c0d885b2808300b42e78069019d00e615685e6805b000414d85db055614bc04580510546177c26480d10552179c1cb824b090a121c00482210b2e01040d6809d013e034c08a83e107ca0f9c17c8271085e0f4c10d820b040208e419680390b5a00b4079804700da017c130805300fa07a42ea8427077e02e4122826b00ee0b540f885e5067e0394184835505b9014e03784fa80a30a8c2ef84c901a20a6c2ed82a90bce087421482ab087214bc1f1808b013a165a000c00100a500d618b821480530004004c021011100060008021043a06ec0044001846604e42ef8029046600d402882ad01520002028c09302f6065c0498029053e00d400483a3045e00841198247055a062c0ea840b07ce014404780b1050d0146014809304660d9c0a18373019e053c2d8853700ea140a019c193023d00261198009012616ea004c09309d600a415680090052024c019803b831a050c09f4033806600ec01480930552084c0408524806700cc0048029074e09c411d403b8272024c2de4009812604e42de8093015a033410e80b3087a111c0108093027208bc2df85b500120532019c09302ea00d401480930065)) (q (ReplayFast.packedGroup 3 0x1054216844d08ce003c00582fd0672030a007c0370e86004c17b804100520b6416f82e10e8a0b4402c8132801b13fc008800d0bc60084153853300c61a7a006c011001a003c2b680ff0075003e010802f001208940dd85c0801b0b040068271009100360178009044a17a4068802100960b8c2b64009801200b2005c0090b9d00060048000800f000c0b0818d06161d3400b87590e6e0b6c06f80130dde046c002861306da1d0c00581e303da103410a833306a60d4405081110822106c17780f107e60f2c1ff8047000e02144088026800f000c00b80c7008e05843ac86ef0e6e0254048874d05b6001c002800b88f6) (q (ReplayFast.packedGroup 2 0xe0018007001a001409740038042000c005830b03c2023418e8592801b000c01c400b861608640f0884b014500160b380050013000c2a24007800603f42a240018002000e01b80130006003417d800880070ab4154810706d20aa401b80130006001c13e80cf109608d43a1873d03da038c19784170826) (ReplayFast.packedGroup 0 0x42000400180bd0011)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11912 : (runProg 6 (evenMask 217) (s11912,get4 s11912 0) p11912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h36 h76 h82 h84 h86 h88 h90 h100 h102 h110
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u66 := (R (R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86) u90 90)
  have u114 := (R (R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86) u90 90)
  have u98 := (R u114 (R u102 (R u66 Z1757 66) 102) 114)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u82 Z2571 82) 113) 114)
  have u118 := (R u114 (R u113 (R u82 Z2574 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2576 82) 113) 114)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have good : Claims4 f s11912 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z7649 u28 28) u98 98) u116 116),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1871,Z3575,(R (R Z6019 u68 68) u116 116)⟩,⟨(R Z588 u28 28),Z2258,(R Z4241 u84 84),(R Z6672 u122 122)⟩,⟨Z1048,(R (R Z2778 u38 38) u50 50),(R Z5029 u76 76),(R (R Z6930 u70 70) u118 118)⟩,⟨Z1471,(R u127 Z3249 127),(R Z5324 u86 86),(R Z7329 u116 116)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u38 38),(R Z7716 u118 118),(R (R Z269 u2 2) u38 38),(R (R Z269 u2 2) u38 38)⟩,Z2039,Z3690,(R (R Z6159 u74 74) u116 116)⟩,⟨(R u15 Z728 15),(R u110 (R u102 Z2383 102) 110),(R (R (R Z4774 u36 36) u84 84) u100 100),(R (R (R Z6736 u28 28) u68 68) u74 74)⟩,⟨Z1153,Z2883,(R Z5087 u86 86),(R (R (R Z6980 u28 28) u70 70) u118 118)⟩,⟨Z1514,(R u63 Z3272 63),(R Z5408 u86 86),(R (R Z7410 u88 88) u122 122)⟩⟩,⟨⟨Z365,Z2108,Z3763,(R Z6410 u98 98)⟩,⟨(R u15 Z759 15),Z2454,(R (R Z4860 u36 36) u100 100),(R (R (R Z6794 u28 28) u68 68) u88 88)⟩,⟨Z1194,(R u63 Z3024 63),(R (R Z5196 u84 84) u86 86),(R (R Z7084 u74 74) u88 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3328,(R (R Z5716 u36 36) u100 100),(R (R Z7507 u28 28) u88 88)⟩⟩,⟨⟨(R u1 Z423 1),Z2193,Z3832,(R Z6599 u122 122)⟩,⟨(R u49 (R u1 Z830 1) 49),Z2654,(R Z4920 u76 76),(R (R Z6836 u68 68) u116 116)⟩,⟨(R u26 Z1307 26),(R Z3122 u116 116),(R (R (R Z5258 u36 36) u84 84) u100 100),(R (R Z7125 u74 74) u116 116)⟩,⟨(R Z1657 u88 88),Z3451,(R (R Z5784 u36 36) u100 100),(R (R Z7551 u88 88) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R (R Z7670 u28 28) u116 116),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1894 u38 38),Z3617,(R (R Z6063 u70 70) u98 98)⟩,⟨(R u15 Z621 15),(R (R Z2290 u76 76) u100 100),Z4657,(R (R Z6703 u116 116) u118 118)⟩,⟨Z1078,(R u63 Z2824 63),(R Z5041 u76 76),(R (R Z6944 u70 70) u118 118)⟩,⟨Z1495,(R u127 Z3257 127),(R (R (R Z5363 u36 36) u86 86) u100 100),(R Z7350 u116 116)⟩⟩,⟨⟨⟨Z300,(R (R (R Z7767 u98 98) u116 116) u122 122),Z300,Z300⟩,(R (R Z2053 u36 36) u38 38),Z3719,(R Z6246 u28 28)⟩,⟨(R u15 Z736 15),(R u110 (R u102 Z2391 102) 110),(R Z4788 u86 86),(R (R (R Z6747 u68 68) u74 74) u122 122)⟩,⟨(R Z1176 u88 88),(R (R (R Z2908 u88 88) u116 116) u118 118),Z5144,(R (R Z6990 u70 70) u118 118)⟩,⟨(R u26 Z1518 26),(R u127 Z3292 127),Z5461,(R Z7442 u118 118)⟩⟩,⟨⟨Z376,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3773,(R Z6539 u98 98)⟩,⟨(R u15 Z763 15),(R u110 Z2491 110),(R (R Z4865 u36 36) u100 100),(R (R Z6801 u68 68) u88 88)⟩,⟨Z1198,(R u127 Z3050 127),(R (R Z5203 u84 84) u86 86),(R (R Z7089 u74 74) u88 88)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z3378,(R (R Z5768 u36 36) u100 100),(R (R Z7519 u88 88) u116 116)⟩⟩,⟨⟨(R u26 Z478 26),Z2217,Z3860,(R Z6620 u116 116)⟩,⟨Z941,(R (R Z2670 u36 36) u50 50),(R Z4987 u76 76),(R (R (R Z6881 u68 68) u116 116) u118 118)⟩,⟨Z1375,Z3177,(R (R (R Z5274 u36 36) u84 84) u100 100),(R (R Z7156 u74 74) u118 118)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3458,(R (R Z5788 u36 36) u100 100),(R (R (R Z7564 u88 88) u116 116) u118 118)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z7680 u28 28) u118 118),Z158,Z158⟩,Z1989,Z3632,(R (R Z6095 u70 70) u118 118)⟩,⟨Z679,Z2313,(R (R (R Z4741 u36 36) u76 76) u100 100),(R (R Z6711 u118 118) u122 122)⟩,⟨Z1085,Z2859,(R Z5053 u76 76),(R (R (R Z6956 u70 70) u88 88) u116 116)⟩,⟨Z1503,(R u127 Z3263 127),(R Z5372 u86 86),(R Z7382 u122 122)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R (R Z7841 u116 116) u122 122),(R u15 Z315 15),(R u15 Z315 15)⟩,(R u102 Z2070 102),Z3737,(R (R Z6362 u88 88) u98 98)⟩,⟨(R u79 Z744 79),(R u63 (R u15 Z2411 15) 63),(R Z4797 u86 86),(R Z6768 u68 68)⟩,⟨Z1185,Z2966,(R (R Z5155 u36 36) u100 100),(R (R (R Z7034 u70 70) u116 116) u118 118)⟩,⟨Z1530,(R u127 Z3299 127),(R (R Z5668 u36 36) u100 100),(R Z7494 u88 88)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),Z2146,Z3810,(R (R Z6559 u98 98) u116 116)⟩,⟨(R u15 Z767 15),(R u49 Z2515 49),Z4901,(R (R Z6815 u68 68) u116 116)⟩,⟨Z1202,Z3073,(R (R Z5207 u84 84) u86 86),(R (R (R Z7094 u74 74) u88 88) u122 122)⟩,⟨(R Z1629 u28 28),Z3394,(R (R Z5772 u36 36) u100 100),(R (R Z7525 u88 88) u98 98)⟩⟩,⟨⟨(R u15 Z518 15),Z2242,Z3868,Z6635⟩,⟨(R (R (R Z969 u67 67) u81 81) u115 115),(R u49 Z2706 49),(R (R (R Z5013 u36 36) u76 76) u100 100),(R (R (R Z6889 u28 28) u70 70) u74 74)⟩,⟨Z1393,(R Z3201 u46 46),(R Z5297 u84 84),(R Z7293 u88 88)⟩,⟨Z1765,Z3465,Z5843,(R Z7616 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),(R (R Z7694 u98 98) u116 116),(R u1 Z200 1),(R u1 Z200 1)⟩,Z2025,Z3639,(R (R Z6132 u74 74) u98 98)⟩,⟨Z692,(R u110 (R u102 Z2376 102) 110),(R (R Z4758 u36 36) u100 100),(R (R (R Z6728 u68 68) u70 70) u116 116)⟩,⟨Z1092,Z2872,(R Z5066 u84 84),(R (R Z6971 u28 28) u70 70)⟩,⟨Z1510,(R u63 Z3268 63),(R (R (R Z5380 u36 36) u86 86) u100 100),(R Z7400 u88 88)⟩⟩,⟨⟨(R u79 Z346 79),Z2083,Z3759,(R (R Z6390 u88 88) u116 116)⟩,⟨(R u79 Z751 79),(R u127 (R u79 Z2437 79) 127),Z4810,(R (R Z6778 u68 68) u122 122)⟩,⟨Z1190,(R u26 Z2981 26),Z5175,(R (R Z7065 u74 74) u116 116)⟩,⟨(R (R Z1552 u86 86) u90 90),Z3318,(R (R Z5712 u36 36) u100 100),(R (R Z7501 u28 28) u88 88)⟩⟩,⟨⟨(R u1 Z408 1),Z2156,Z3828,(R (R Z6567 u98 98) u122 122)⟩,⟨(R u79 Z792 79),(R u49 Z2597 49),(R Z4913 u76 76),(R (R (R Z6827 u28 28) u68 68) u118 118)⟩,⟨(R (R (R (R Z1286 u73 73) u81 81) u90 90) u121 121),(R Z3096 u28 28),(R Z5219 u84 84),(R (R Z7113 u28 28) u74 74)⟩,⟨Z1645,Z3430,(R (R Z5779 u36 36) u100 100),(R (R (R Z7530 u88 88) u98 98) u122 122)⟩⟩,⟨⟨(R u79 Z557 79),Z2249,Z3881,(R Z6651 u122 122)⟩,⟨Z989,Z2762,(R (R (R Z5017 u36 36) u76 76) u100 100),(R (R Z6918 u70 70) u88 88)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R u63 Z3237 63),(R Z5314 u86 86),(R (R Z7310 u88 88) u98 98)⟩,⟨(R Z1789 u36 36),Z3524,Z5865,(R (R Z7640 u28 28) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7662 u28 28),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1885,Z3589,(R (R Z6027 u68 68) u122 122)⟩,⟨(R Z589 u28 28),Z2261,(R Z4243 u84 84),(R Z6679 u116 116)⟩,⟨(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R Z2779 u38 38) u50 50),(R Z5038 u76 76),(R (R Z6932 u70 70) u88 88)⟩,⟨Z1478,(R u127 Z3250 127),(R Z5352 u86 86),(R (R Z7340 u28 28) u116 116)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u38 38),(R (R Z7730 u116 116) u118 118),(R (R Z270 u2 2) u38 38),(R (R Z270 u2 2) u38 38)⟩,Z2040,Z3697,(R (R Z6160 u74 74) u116 116)⟩,⟨(R u15 Z731 15),(R u110 (R u102 Z2385 102) 110),(R Z4781 u84 84),(R (R Z6737 u68 68) u74 74)⟩,⟨Z1154,Z2884,(R (R Z5128 u36 36) u100 100),(R (R Z6982 u70 70) u98 98)⟩,⟨Z1515,(R u63 Z3273 63),(R Z5415 u86 86),(R (R Z7432 u28 28) u118 118)⟩⟩,⟨⟨Z366,Z2110,Z3764,Z6416⟩,⟨(R u15 Z760 15),(R Z2477 u46 46),(R (R Z4861 u36 36) u100 100),(R (R Z6795 u68 68) u88 88)⟩,⟨Z1195,(R u63 Z3025 63),(R (R Z5197 u84 84) u86 86),(R (R (R Z7085 u74 74) u88 88) u98 98)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z3351,Z5751,(R (R (R Z7509 u28 28) u88 88) u116 116)⟩⟩,⟨⟨(R u26 Z471 26),Z2203,Z3847,(R Z6600 u122 122)⟩,⟨(R u49 (R u1 Z831 1) 49),Z2665,(R (R (R (R Z4927 u36 36) u76 76) u84 84) u100 100),(R (R Z6837 u68 68) u118 118)⟩,⟨Z1341,(R u63 Z3127 63),(R Z5265 u84 84),(R (R Z7126 u74 74) u118 118)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3452,(R (R Z5785 u36 36) u100 100),(R (R Z7556 u88 88) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z7671 u28 28) u118 118),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),Z3618,(R Z6071 u70 70)⟩,⟨(R u15 Z622 15),(R (R Z2293 u76 76) u100 100),(R Z4733 u76 76),(R (R Z6704 u116 116) u118 118)⟩,⟨Z1079,(R u127 Z2841 127),(R Z5046 u76 76),(R (R (R Z6947 u28 28) u70 70) u88 88)⟩,⟨Z1499,(R u127 Z3258 127),(R Z5366 u86 86),(R Z7351 u118 118)⟩⟩,⟨⟨⟨(R u15 Z302 15),(R (R Z7816 u116 116) u122 122),(R u15 Z302 15),(R u15 Z302 15)⟩,(R u102 Z2058 102),Z3726,Z6260⟩,⟨(R u15 Z741 15),(R u110 (R u102 Z2392 102) 110),(R (R (R Z4789 u36 36) u86 86) u100 100),(R Z6764 u68 68)⟩,⟨(R Z1180 u88 88),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R Z5150 u36 36) u100 100),(R (R Z6991 u70 70) u122 122)⟩,⟨(R u26 Z1519 26),(R u127 Z3294 127),(R (R Z5469 u36 36) u100 100),(R Z7472 u118 118)⟩⟩,⟨⟨Z377,Z2136,Z3791,(R Z6543 u98 98)⟩,⟨(R u15 Z764 15),(R u110 Z2492 110),(R (R Z4866 u36 36) u100 100),(R (R (R Z6803 u68 68) u88 88) u116 116)⟩,⟨Z1199,(R u127 Z3051 127),(R (R Z5204 u84 84) u86 86),(R (R Z7090 u74 74) u88 88)⟩,⟨Z1606,Z3380,(R (R Z5769 u36 36) u100 100),(R (R Z7520 u88 88) u118 118)⟩⟩,⟨⟨(R Z481 u2 2),Z2238,Z3861,(R Z6623 u118 118)⟩,⟨(R (R (R Z965 u81 81) u84 84) u115 115),(R (R Z2671 u36 36) u50 50),(R (R (R Z5002 u36 36) u76 76) u100 100),(R (R (R Z6882 u68 68) u116 116) u122 122)⟩,⟨Z1376,Z3188,(R (R (R Z5275 u36 36) u84 84) u100 100),(R (R (R Z7170 u74 74) u116 116) u118 118)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z3460,Z5818,(R (R (R Z7565 u88 88) u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u36 36),(R (R Z7681 u28 28) u122 122),(R (R Z164 u2 2) u36 36),(R (R Z164 u2 2) u36 36)⟩,Z1990,Z3633,(R (R Z6113 u74 74) u88 88)⟩,⟨Z682,(R Z2318 u46 46),(R Z4748 u76 76),(R (R Z6715 u68 68) u70 70)⟩,⟨Z1086,Z2860,(R Z5056 u76 76),(R (R (R Z6957 u70 70) u88 88) u118 118)⟩,⟨Z1504,(R u63 Z3265 63),(R (R (R Z5375 u36 36) u86 86) u100 100),(R (R Z7395 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u15 Z318 15),(R (R (R Z7852 u116 116) u118 118) u122 122),(R u15 Z318 15),(R u15 Z318 15)⟩,(R u102 Z2071 102),Z3741,(R (R Z6363 u88 88) u98 98)⟩,⟨(R u79 Z745 79),(R u63 (R u15 Z2417 15) 63),(R Z4798 u86 86),(R (R Z6769 u68 68) u98 98)⟩,⟨Z1186,(R u26 Z2969 26),(R (R Z5156 u36 36) u100 100),(R (R (R Z7035 u70 70) u116 116) u122 122)⟩,⟨Z1542,(R u127 Z3300 127),(R (R Z5669 u36 36) u100 100),(R (R Z7498 u88 88) u116 116)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u70 70) u88 88),Z2150,Z3813,(R (R Z6560 u98 98) u116 116)⟩,⟨(R u15 Z768 15),(R u49 Z2518 49),(R (R Z4904 u76 76) u84 84),(R (R Z6816 u68 68) u118 118)⟩,⟨(R u26 Z1236 26),Z3082,(R Z5211 u84 84),(R (R (R Z7108 u28 28) u74 74) u98 98)⟩,⟨Z1630,Z3395,(R (R Z5775 u36 36) u100 100),(R (R Z7526 u88 88) u98 98)⟩⟩,⟨⟨(R u15 Z519 15),Z2243,Z3874,(R Z6643 u116 116)⟩,⟨Z976,(R u49 Z2707 49),(R (R (R Z5014 u36 36) u76 76) u100 100),(R (R Z6890 u70 70) u74 74)⟩,⟨Z1427,(R u110 Z3213 110),(R Z5307 u84 84),(R Z7304 u116 116)⟩,⟨Z1783,Z3498,Z5847,(R (R Z7630 u116 116) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),(R (R Z7695 u98 98) u118 118),(R u1 Z201 1),(R u1 Z201 1)⟩,Z2027,Z3641,(R Z6139 u74 74)⟩,⟨(R Z694 u46 46),(R u110 (R u102 Z2379 102) 110),(R (R Z4768 u84 84) u86 86),(R (R (R Z6729 u68 68) u70 70) u118 118)⟩,⟨Z1096,Z2875,(R Z5077 u86 86),(R (R (R Z6972 u28 28) u70 70) u98 98)⟩,⟨(R u26 Z1511 26),(R u63 Z3269 63),(R (R (R Z5381 u36 36) u86 86) u100 100),(R Z7406 u88 88)⟩⟩,⟨⟨Z353,Z2095,Z3760,(R (R Z6391 u88 88) u116 116)⟩,⟨(R u79 Z755 79),(R u127 (R u79 Z2443 79) 127),Z4835,(R (R Z6779 u68 68) u88 88)⟩,⟨Z1191,(R u26 Z2984 26),Z5183,(R (R Z7068 u74 74) u88 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z3320,(R (R Z5713 u36 36) u100 100),(R (R (R Z7502 u28 28) u88 88) u98 98)⟩⟩,⟨⟨(R u1 Z414 1),(R u110 Z2163 110),Z3829,(R (R Z6568 u98 98) u122 122)⟩,⟨(R u79 Z793 79),(R u49 Z2598 49),(R Z4914 u76 76),(R (R Z6829 u68 68) u98 98)⟩,⟨(R u26 Z1294 26),Z3116,(R (R (R Z5237 u36 36) u84 84) u100 100),(R (R (R Z7115 u28 28) u74 74) u116 116)⟩,⟨(R Z1654 u88 88),Z3433,(R (R Z5780 u36 36) u100 100),(R Z7541 u88 88)⟩⟩,⟨⟨Z569,Z2252,Z3885,(R Z6663 u116 116)⟩,⟨Z1023,Z2768,(R (R (R Z5018 u36 36) u76 76) u100 100),(R (R Z6920 u28 28) u70 70)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R u63 Z3238 63),(R Z5315 u86 86),(R Z7313 u88 88)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z3536,(R Z5942 u116 116),(R (R Z7641 u28 28) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z7664 u28 28) u116 116),(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1892 u38 38),Z3613,(R (R Z6031 u70 70) u74 74)⟩,⟨(R Z590 u28 28),(R Z2263 u36 36),(R (R Z4577 u36 36) u100 100),(R Z6680 u116 116)⟩,⟨(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117),(R u63 Z2814 63),(R Z5039 u76 76),(R (R Z6934 u28 28) u70 70)⟩,⟨Z1481,(R u127 Z3251 127),(R (R (R Z5353 u36 36) u86 86) u100 100),(R (R Z7341 u28 28) u118 118)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),(R (R Z7731 u116 116) u122 122),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,Z2050,Z3703,(R (R Z6164 u74 74) u118 118)⟩,⟨(R u15 Z732 15),(R u110 (R u102 Z2388 102) 110),(R Z4784 u86 86),(R (R (R Z6745 u68 68) u74 74) u116 116)⟩,⟨Z1167,(R (R Z2906 u116 116) u118 118),(R (R Z5138 u36 36) u100 100),(R Z6985 u70 70)⟩,⟨Z1516,(R u63 Z3274 63),(R Z5416 u86 86),Z7437⟩⟩,⟨⟨Z369,(R (R Z2130 u97 97) u121 121),Z3765,(R Z6460 u28 28)⟩,⟨(R u15 Z761 15),(R Z2478 u46 46),(R (R Z4863 u36 36) u100 100),(R (R (R Z6796 u68 68) u88 88) u98 98)⟩,⟨Z1196,(R u63 Z3035 63),(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),(R (R Z7086 u74 74) u88 88)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3352,(R (R Z5764 u36 36) u100 100),(R (R (R Z7510 u28 28) u88 88) u118 118)⟩⟩,⟨⟨Z472,Z2204,Z3848,Z6603⟩,⟨Z935,(R (R Z2668 u36 36) u50 50),(R (R Z4934 u76 76) u84 84),(R (R Z6838 u68 68) u122 122)⟩,⟨(R Z1364 u28 28),(R u63 Z3128 63),(R (R (R Z5270 u36 36) u84 84) u100 100),(R (R (R Z7136 u74 74) u98 98) u122 122)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3455,(R (R Z5786 u36 36) u100 100),(R (R Z7559 u88 88) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z7673 u28 28),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u110 (R u102 Z1952 102) 110),Z3619,(R Z6075 u70 70)⟩,⟨Z671,(R (R Z2294 u76 76) u100 100),(R (R Z4735 u76 76) u86 86),(R (R Z6707 u116 116) u122 122)⟩,⟨Z1080,(R u127 Z2852 127),(R Z5050 u76 76),(R (R Z6948 u70 70) u88 88)⟩,⟨Z1500,(R u127 Z3260 127),(R Z5370 u86 86),(R (R Z7359 u98 98) u116 116)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z7831 u116 116) u122 122),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u102 Z2059 102),Z3729,(R Z6310 u98 98)⟩,⟨(R u79 Z742 79),(R u110 (R u102 Z2394 102) 110),(R Z4792 u86 86),(R (R Z6765 u68 68) u88 88)⟩,⟨Z1183,(R u49 Z2920 49),(R (R Z5153 u36 36) u100 100),(R (R (R Z6999 u70 70) u98 98) u118 118)⟩,⟨Z1520,(R u127 Z3295 127),(R (R Z5470 u36 36) u100 100),(R (R Z7489 u28 28) u88 88)⟩⟩,⟨⟨Z378,Z2144,Z3794,(R Z6544 u98 98)⟩,⟨(R u15 Z765 15),Z2500,(R (R Z4867 u36 36) u100 100),(R (R (R Z6804 u68 68) u88 88) u118 118)⟩,⟨Z1200,(R u127 Z3063 127),(R (R Z5205 u84 84) u86 86),(R (R (R Z7092 u74 74) u88 88) u116 116)⟩,⟨(R Z1627 u28 28),Z3392,(R (R Z5770 u36 36) u100 100),(R (R Z7521 u88 88) u122 122)⟩⟩,⟨⟨Z512,Z2240,Z3864,(R Z6627 u122 122)⟩,⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115),(R u49 Z2701 49),(R Z5005 u76 76),(R (R (R Z6883 u68 68) u118 118) u122 122)⟩,⟨Z1390,Z3195,(R (R (R Z5276 u36 36) u84 84) u100 100),(R (R (R Z7171 u74 74) u116 116) u122 122)⟩,⟨(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50),Z3462,Z5819,(R (R (R Z7566 u88 88) u118 118) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u36 36),(R (R (R Z7685 u28 28) u116 116) u118 118),(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,Z2004,Z3635,(R (R Z6115 u74 74) u88 88)⟩,⟨Z685,(R Z2319 u46 46),(R Z4752 u86 86),(R (R (R Z6717 u68 68) u70 70) u88 88)⟩,⟨Z1090,Z2870,(R (R Z5057 u84 84) u86 86),(R (R (R Z6958 u70 70) u88 88) u122 122)⟩,⟨(R u26 Z1506 26),(R u63 Z3266 63),(R (R (R Z5378 u36 36) u86 86) u100 100),(R (R Z7396 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z334 79),(R u102 Z2072 102),Z3756,(R Z6376 u88 88)⟩,⟨(R u79 Z746 79),(R u63 (R u15 Z2420 15) 63),Z4802,(R (R Z6776 u68 68) u116 116)⟩,⟨Z1187,Z2977,Z5168,(R (R (R Z7036 u70 70) u118 118) u122 122)⟩,⟨(R (R Z1547 u86 86) u90 90),Z3316,(R (R Z5709 u36 36) u100 100),(R (R Z7499 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z2151,Z3823,(R (R Z6562 u98 98) u118 118)⟩,⟨(R u79 Z786 79),(R (R u49 Z2524 49) u50 50),(R Z4910 u76 76),(R (R Z6817 u68 68) u122 122)⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),Z3085,(R (R (R Z5212 u36 36) u84 84) u100 100),(R (R Z7110 u28 28) u74 74)⟩,⟨(R Z1631 u28 28),Z3397,(R (R Z5776 u36 36) u100 100),(R (R (R Z7528 u88 88) u98 98) u116 116)⟩⟩,⟨⟨(R u15 Z531 15),Z2246,Z3875,(R Z6644 u116 116)⟩,⟨Z977,(R u49 Z2719 49),(R (R (R Z5015 u36 36) u76 76) u100 100),(R (R (R Z6898 u70 70) u74 74) u116 116)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R u110 Z3219 110),(R Z5310 u84 84),(R Z7307 u88 88)⟩,⟨(R Z1786 u36 36),Z3506,Z5848,(R (R Z7631 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),(R Z7709 u116 116),(R u1 Z207 1),(R u1 Z207 1)⟩,Z2030,Z3642,(R Z6140 u74 74)⟩,⟨(R Z695 u46 46),(R u110 Z2380 110),(R Z4769 u84 84),(R (R Z6732 u68 68) u74 74)⟩,⟨Z1129,Z2877,(R (R (R Z5078 u36 36) u86 86) u100 100),(R (R Z6977 u28 28) u70 70)⟩,⟨(R u26 Z1512 26),(R u63 Z3270 63),(R Z5399 u86 86),(R (R Z7408 u88 88) u116 116)⟩⟩,⟨⟨Z354,Z2104,Z3761,(R (R Z6393 u88 88) u118 118)⟩,⟨(R u79 Z757 79),(R u127 (R u79 Z2446 79) 127),(R (R Z4849 u36 36) u100 100),(R (R Z6790 u68 68) u116 116)⟩,⟨Z1192,(R Z2986 u50 50),Z5191,(R (R Z7082 u74 74) u88 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3322,(R (R Z5714 u36 36) u100 100),(R (R Z7503 u28 28) u88 88)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z2186 u74 74) u98 98) u122 122),Z3830,(R Z6592 u116 116)⟩,⟨(R u79 Z794 79),Z2619,(R Z4917 u76 76),(R Z6831 u68 68)⟩,⟨(R u26 Z1295 26),(R (R Z3118 u116 116) u122 122),(R Z5244 u84 84),(R (R (R Z7116 u28 28) u74 74) u118 118)⟩,⟨Z1655,Z3434,(R (R Z5781 u36 36) u100 100),(R (R Z7545 u88 88) u122 122)⟩⟩,⟨⟨Z574,Z2254,Z3886,(R Z6664 u116 116)⟩,⟨Z1025,(R (R Z2774 u38 38) u50 50),(R (R (R Z5019 u36 36) u76 76) u100 100),(R Z6921 u70 70)⟩,⟨Z1447,(R u63 Z3241 63),(R Z5316 u86 86),(R (R Z7318 u88 88) u118 118)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),Z3539,(R (R Z5974 u68 68) u88 88),(R (R Z7642 u28 28) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z7668 u28 28),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1893 u38 38),Z3615,(R (R Z6032 u70 70) u74 74)⟩,⟨(R Z591 u28 28),(R Z2264 u36 36),(R (R Z4579 u36 36) u100 100),(R Z6683 u118 118)⟩,⟨(R (R (R (R Z1074 u69 69) u81 81) u86 86) u117 117),(R u63 Z2815 63),(R Z5040 u76 76),(R Z6935 u70 70)⟩,⟨Z1482,(R u127 Z3254 127),(R Z5360 u86 86),Z7346⟩⟩,⟨⟨⟨(R (R Z273 u2 2) u38 38),(R (R Z7732 u118 118) u122 122),(R (R Z273 u2 2) u38 38),(R (R Z273 u2 2) u38 38)⟩,(R (R Z2051 u36 36) u38 38),Z3706,(R (R Z6168 u74 74) u122 122)⟩,⟨(R u15 Z735 15),(R u110 (R u102 Z2389 102) 110),(R Z4787 u86 86),(R (R (R Z6746 u68 68) u74 74) u118 118)⟩,⟨Z1168,(R (R (R Z2907 u88 88) u116 116) u118 118),Z5141,(R (R Z6989 u70 70) u116 116)⟩,⟨(R u26 Z1517 26),(R u127 Z3291 127),(R (R Z5454 u36 36) u100 100),(R Z7441 u116 116)⟩⟩,⟨⟨Z374,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3771,(R (R Z6484 u28 28) u116 116)⟩,⟨(R u15 Z762 15),Z2479,(R (R Z4864 u36 36) u100 100),(R (R Z6799 u68 68) u88 88)⟩,⟨Z1197,(R u63 Z3037 63),(R (R Z5201 u84 84) u86 86),(R (R Z7088 u74 74) u88 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z3359,(R (R Z5765 u36 36) u100 100),(R (R (R Z7511 u28 28) u88 88) u122 122)⟩⟩,⟨⟨(R u26 Z475 26),Z2214,Z3854,(R Z6619 u116 116)⟩,⟨Z940,(R Z2669 u50 50),(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),(R (R (R Z6845 u68 68) u98 98) u116 116)⟩,⟨Z1369,(R u127 Z3154 127),(R (R (R Z5273 u36 36) u84 84) u100 100),(R (R Z7155 u74 74) u116 116)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3456,(R (R Z5787 u36 36) u100 100),(R (R Z7560 u88 88) u122 122)⟩⟩⟩,⟨⟨⟨⟨Z147,(R (R Z7679 u28 28) u116 116),Z147,Z147⟩,Z1977,Z3620,(R (R Z6092 u70 70) u116 116)⟩,⟨Z676,Z2295,(R Z4740 u76 76),(R (R Z6708 u116 116) u122 122)⟩,⟨Z1084,(R (R Z2855 u115 115) u117 117),(R Z5052 u76 76),(R (R Z6954 u70 70) u88 88)⟩,⟨Z1502,(R u127 Z3261 127),(R Z5371 u86 86),(R Z7381 u118 118)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z7832 u118 118) u122 122),(R u15 Z309 15),(R u15 Z309 15)⟩,(R u102 Z2060 102),Z3733,(R (R Z6354 u28 28) u88 88)⟩,⟨(R u79 Z743 79),Z2401,(R Z4796 u86 86),(R Z6766 u68 68)⟩,⟨Z1184,(R u49 Z2921 49),(R (R Z5154 u36 36) u100 100),(R (R Z7020 u70 70) u118 118)⟩,⟨Z1529,(R u127 Z3297 127),(R (R Z5653 u36 36) u100 100),(R Z7490 u88 88)⟩⟩,⟨⟨Z379,Z2145,Z3799,(R Z6548 u98 98)⟩,⟨(R u15 Z766 15),(R u49 Z2514 49),Z4898,(R (R (R Z6805 u68 68) u88 88) u122 122)⟩,⟨Z1201,Z3071,(R (R Z5206 u84 84) u86 86),(R (R (R Z7093 u74 74) u88 88) u118 118)⟩,⟨(R Z1628 u28 28),Z3393,(R (R Z5771 u36 36) u100 100),(R (R Z7524 u88 88) u98 98)⟩⟩,⟨⟨(R u15 Z517 15),Z2241,Z3866,Z6631⟩,⟨(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115),(R u49 Z2705 49),(R Z5008 u76 76),(R (R (R Z6887 u70 70) u74 74) u88 88)⟩,⟨Z1392,(R Z3200 u46 46),(R Z5295 u84 84),(R (R (R Z7172 u74 74) u118 118) u122 122)⟩,⟨(R (R (R Z1737 u2 2) u38 38) u50 50),Z3463,Z5828,(R (R Z7596 u98 98) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),(R (R (R Z7686 u28 28) u116 116) u122 122),(R u1 Z199 1),(R u1 Z199 1)⟩,Z2024,Z3637,(R (R Z6116 u74 74) u88 88)⟩,⟨Z688,(R u110 Z2326 110),Z4757,(R (R Z6720 u68 68) u70 70)⟩,⟨Z1091,Z2871,(R (R (R Z5063 u36 36) u84 84) u100 100),(R (R Z6968 u70 70) u116 116)⟩,⟨Z1509,(R u63 Z3267 63),(R (R (R Z5379 u36 36) u86 86) u100 100),(R (R Z7399 u28 28) u88 88)⟩⟩,⟨⟨(R u79 Z335 79),(R Z2081 u100 100),Z3758,(R (R Z6389 u88 88) u116 116)⟩,⟨(R u79 Z748 79),(R u63 (R u15 Z2421 15) 63),(R (R Z4803 u36 36) u100 100),(R (R Z6777 u68 68) u118 118)⟩,⟨Z1188,(R u26 Z2978 26),Z5174,(R (R Z7054 u74 74) u88 88)⟩,⟨(R (R Z1551 u86 86) u90 90),Z3317,(R (R Z5710 u36 36) u100 100),(R (R Z7500 u88 88) u122 122)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u70 70) u88 88),Z2152,Z3826,(R (R Z6563 u98 98) u118 118)⟩,⟨(R u79 Z787 79),(R u49 Z2595 49),(R (R (R Z4911 u36 36) u76 76) u100 100),(R (R Z6824 u28 28) u68 68)⟩,⟨(R (R (R (R Z1285 u73 73) u81 81) u90 90) u121 121),(R Z3094 u28 28),(R Z5215 u84 84),(R (R Z7111 u28 28) u74 74)⟩,⟨Z1644,Z3420,(R (R Z5777 u36 36) u100 100),(R (R (R Z7529 u88 88) u98 98) u118 118)⟩⟩,⟨⟨Z536,Z2248,Z3879,(R Z6648 u118 118)⟩,⟨Z980,Z2757,(R (R (R Z5016 u36 36) u76 76) u100 100),(R (R (R Z6899 u70 70) u74 74) u118 118)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z3225 u118 118) u122 122),(R Z5311 u84 84),(R Z7309 u88 88)⟩,⟨(R Z1787 u36 36),Z3517,Z5849,(R (R Z7632 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨⟨Z261,(R Z7715 u116 116),Z261,Z261⟩,Z2038,Z3661,(R Z6143 u74 74)⟩,⟨(R u15 Z727 15),(R u110 (R u102 Z2382 102) 110),(R Z4773 u84 84),(R (R (R Z6734 u68 68) u74 74) u88 88)⟩,⟨Z1130,Z2878,(R Z5085 u86 86),(R (R (R Z6979 u28 28) u70 70) u116 116)⟩,⟨(R u26 Z1513 26),(R u63 Z3271 63),(R Z5400 u86 86),(R (R Z7409 u88 88) u118 118)⟩⟩,⟨⟨Z364,Z2107,Z3762,(R (R Z6399 u88 88) u122 122)⟩,⟨Z758,(R u127 (R u79 Z2447 79) 127),Z4855,(R (R Z6793 u68 68) u88 88)⟩,⟨Z1193,Z3018,(R (R Z5193 u84 84) u86 86),(R (R (R Z7083 u28 28) u74 74) u88 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3324,(R (R Z5715 u36 36) u100 100),(R (R Z7505 u28 28) u88 88)⟩⟩,⟨⟨(R u1 Z421 1),Z2189,Z3831,(R Z6595 u118 118)⟩,⟨(R u49 (R u1 Z827 1) 49),Z2652,(R Z4918 u76 76),(R Z6832 u68 68)⟩,⟨(R u26 Z1298 26),(R (R Z3119 u116 116) u122 122),(R Z5251 u84 84),(R (R Z7118 u74 74) u98 98)⟩,⟨(R Z1656 u88 88),Z3436,(R (R Z5783 u36 36) u100 100),(R (R Z7549 u88 88) u116 116)⟩⟩,⟨⟨Z580,Z2255,Z4173,(R Z6667 u118 118)⟩,⟨Z1046,(R (R Z2776 u38 38) u50 50),(R (R (R Z5020 u36 36) u76 76) u100 100),(R (R Z6929 u70 70) u116 116)⟩,⟨Z1452,(R u63 Z3247 63),(R (R (R Z5317 u36 36) u86 86) u100 100),(R (R Z7319 u88 88) u122 122)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z3543,(R Z6004 u68 68),(R (R Z7647 u28 28) u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p11912 ok11912)
