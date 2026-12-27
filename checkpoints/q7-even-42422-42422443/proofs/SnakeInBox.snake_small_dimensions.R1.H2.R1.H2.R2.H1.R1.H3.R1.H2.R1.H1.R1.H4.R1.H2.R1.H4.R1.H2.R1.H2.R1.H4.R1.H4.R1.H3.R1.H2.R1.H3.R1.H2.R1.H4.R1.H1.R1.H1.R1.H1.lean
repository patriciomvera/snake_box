import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s37151 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 8707836055084459556872) (lf 57349)) (node (lf 14832378013) (lf 5100634147) (lf 14832378013) (lf 14832378013)) (node (lf 1777863) (lf 9298122867041077215256) (lf 1777863) (lf 1777863)) (node (lf 16040960235) (lf 12482871354) (lf 16040960235) (lf 16040960235))) (node (node (lf 84122371432583) (lf 3359035) (lf 91269397528596) (lf 84122371432583)) (node (lf 1035927981531652258) (lf 113262784528460) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1974417) (lf 360488) (lf 1974417) (lf 1974417)) (node (lf 1974509) (lf 138555109113976) (lf 1974509) (lf 1974509))) (node (node (lf 9731956877) (lf 3195235) (lf 118760409858116) (lf 9731956877)) (node (lf 1089971177395601554) (lf 864770297587630096) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 120410684874907) (lf 15033172008) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445950812216) (lf 945837291984273428) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 48932092846089) (lf 1008913528579162128) (lf 8707836088069808390212) (lf 48932092846089)) (node (lf 11585104751532957843482) (lf 963853888912687128) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990885) (lf 102266258800686) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131228) (lf 909835982755938374) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597575) (lf 3424537) (lf 111060070252556) (lf 1597575)) (node (lf 86441664369572614215221262) (lf 131954482479148) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081294923) (lf 1080949679992406044) (lf 50033081294923) (lf 50033081294923)) (node (lf 68726792233005) (lf 8855446067257749012544) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624270987) (lf 3227973) (lf 8707691946493453205524) (lf 13624270987)) (node (lf 90068884532266470469812234) (lf 14362894422) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206034056095482002) (lf 105557411659816) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 1004384089891045384) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 3457393) (lf 129756465823826) (lf 10403094675)) (node (lf 101717107957911) (lf 837748699420852240) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555702301) (lf 1135002771930857516) (lf 53332555702301) (lf 53332555702301)) (node (lf 141303956185305) (lf 13154115652) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 101715094446217) (lf 927848735823216664) (lf 9003074078436385194076) (lf 101715094446217)) (node (lf 16912957596) (lf 1116976278525018136) (lf 16912957596) (lf 16912957596)) (node (lf 7852597349) (lf 1080963973643681844) (lf 7852597349) (lf 7852597349)) (node (lf 2105567) (lf 1099000918181838922) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 7969822179145682452492) (lf 13221568645)) (node (lf 2214830097) (lf 102265520603188) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 927827290380402716) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 1008926169741606988) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321394720907) (lf 3457359) (lf 129753513033766) (lf 86321394720907)) (node (lf 11142328850567594852366) (lf 1080983768276009050) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061472918) (lf 1116992771199516712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 138555110105330) (lf 1099000913752653832) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 702645114753925252) (lf 3187075) (lf 8707836071577133973542) (lf 702645114753925252)) (node (lf 31339772813337) (lf 9664299024) (lf 31339772813337) (lf 31339772813337)) (node (lf 138553297944732) (lf 12482723884) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980599019) (lf 16376389748) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959644179) (lf 819744752848519196) (lf 3959644179) (lf 3959644179)) (node (lf 1581217) (lf 7084369463003828371480) (lf 1581217) (lf 1581217)) (node (lf 7986798663) (lf 138546787221556) (lf 7986798663) (lf 7986798663)) (node (lf 8658034801) (lf 5460866824533992112136) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355835527) (lf 3440943) (lf 7969903243938975268876) (lf 13355835527)) (node (lf 12953329809) (lf 1008906383028650038) (lf 12953329809) (lf 12953329809)) (node (lf 12322920488879339945998) (lf 136349911810076) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 70926084186217) (lf 8855419053356566134862) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892722831) (lf 3473755) (lf 120958225186866) (lf 13892722831)) (node (lf 12886327440) (lf 83572547584016) (lf 12886327440) (lf 12886327440)) (node (lf 14564384921) (lf 1135012667535654952) (lf 14564384921) (lf 14564384921)) (node (lf 16577880247) (lf 1004423672578670604) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 89619861667856) (lf 8117477220718175928376) (lf 12282159251)) (node (lf 66524816023577) (lf 702645107438092312) (lf 66524816023577) (lf 66524816023577)) (node (lf 12987084341976450695200) (lf 14630469676) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 14020102025499227553884) (lf 990893079467360312) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10477894764999764770828) (lf 105564055535656) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11953940561512599404548) (lf 10201169944) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196222757368004648) (lf 102266795671606) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162371) (lf 107761266884616) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 90119) (lf 3408145) (lf 6124985642184786214924) (lf 90119)) (node (lf 14832345229) (lf 113260637044780) (lf 14832345229) (lf 14832345229)) (node (lf 14564253833) (lf 9150593950447406153752) (lf 14564253833) (lf 14564253833)) (node (lf 16040943819) (lf 12885524544) (lf 16040943819) (lf 16040943819))) (node (node (lf 684626317392527492) (lf 3506491) (lf 107762072190996) (lf 684626317392527492)) (node (lf 31338833174537) (lf 117660831105100) (lf 31338833174537) (lf 31338833174537)) (node (lf 63228026216531) (lf 131948911886376) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990771) (lf 9298167937122211463254) (lf 1990771) (lf 1990771))) (node (node (lf 9731940489) (lf 3342691) (lf 134153572876356) (lf 9731940489)) (node (lf 64325255864371) (lf 1116971880478474256) (lf 64325255864371) (lf 64325255864371)) (node (lf 8191345281055680184474) (lf 1135024762163740712) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554793) (lf 990873288258060308) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 84628054252196339615170568) (lf 878287699444989976) (lf 8707908145663846449220) (lf 84628054252196339615170568)) (node (lf 12550758555) (lf 1134990677302902808) (lf 12550758555) (lf 12550758555)) (node (lf 1990887) (lf 113261375242286) (lf 1990887) (lf 1990887)) (node (lf 1056863) (lf 990900776048754758) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1335443) (lf 3391773) (lf 127552744914956) (lf 1335443)) (node (lf 1564833) (lf 878301994572759086) (lf 1564833) (lf 1564833)) (node (lf 50033081278475) (lf 10469343260) (lf 50033081278475) (lf 50033081278475)) (node (lf 110016824868412175078228012) (lf 963883575726948428) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 8560262109091584475156) (lf 7453250302387237781643)) (node (lf 837765199679471754) (lf 15033983072) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 47834326425623) (lf 117653515960360) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727597867123) (lf 1004403881100640264) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161207443) (lf 3178869) (lf 134154915053656) (lf 14161207443)) (node (lf 100617327796375) (lf 963849490866274320) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839366271999406604316) (lf 426028) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 9445854497302812360920) (lf 14966931530) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 119307817394313) (lf 963877532842246168) (lf 119307817394313) (lf 119307817394313)) (node (lf 516151) (lf 7895990173451506008088) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 1080966172666970164) (lf 7852564549) (lf 7852564549)) (node (lf 2056415) (lf 1044950569250971730) (lf 2056415) (lf 2056415)))) (node (node (node (lf 882786900221427845) (lf 3457321) (lf 9002839847275296391180) (lf 882786900221427845)) (node (lf 4362346521) (lf 1597492) (lf 4362346521) (lf 4362346521)) (node (lf 59929625469003) (lf 1008892084881031196) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194347) (lf 1117024657037197388) (lf 16175194347) (lf 16175194347))) (node (node (lf 79174300680324) (lf 3195219) (lf 107763548586026) (lf 79174300680324)) (node (lf 16040452267) (lf 1117015863829921888) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348761) (lf 963872580610506792) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023543) (lf 828739303625916428) (lf 2023543) (lf 2023543))) (node (node (lf 85771907383428) (lf 3416479) (lf 7231952432688632627242) (lf 85771907383428)) (node (lf 66524816023607) (lf 7896134284241535614992) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 1135012667535654956) (lf 778331) (lf 778331)) (node (lf 16846315707) (lf 891806191083634730) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550643867) (lf 927848736091652124) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 8264961083723387158552) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 14362001460) (lf 15638257863) (lf 15638257863)) (node (lf 8657969217) (lf 7231754255613330292744) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 7305658333200028598407) (lf 3162419) (lf 8707809035685718540300) (lf 7305658333200028598407)) (node (lf 352291) (lf 1135007172595253302) (lf 352291) (lf 352291)) (node (lf 13893197967) (lf 9150593952646429409308) (lf 13893197967) (lf 13893197967)) (node (lf 1657395039200723052) (lf 131955757547606) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892706439) (lf 3244381) (lf 107764488110136) (lf 13892706439)) (node (lf 131954281660560) (lf 702640709391581200) (lf 131954281660560) (lf 131954281660560)) (node (lf 136904298930329) (lf 119852807847976) (lf 136904298930329) (lf 136904298930329)) (node (lf 9150697582724241866934) (lf 1062972117002059788) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429905047) (lf 89619861766160) (lf 8707908139066776682552) (lf 14429905047)) (node (lf 136901614297241) (lf 8264843990133075312664) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101304993) (lf 16912449580) (lf 15101304993) (lf 15101304993)) (node (lf 16980599029) (lf 909834883244310596) (lf 16980599029) (lf 16980599029))) (node (node (lf 10478164980977407000588) (lf 1597480) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 47834057990151) (lf 113259898847256) (lf 47834057990151) (lf 47834057990151)) (node (lf 16712016103) (lf 9150449851752004452406) (lf 16712016103) (lf 16712016103)) (node (lf 3285391) (lf 120955406614536) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3522833) (lf 7969660049559096819724) (lf 1106053)) (node (lf 270351) (lf 548908) (lf 270351) (lf 270351)) (node (lf 1613961) (lf 85764860084252) (lf 1613961) (lf 1613961)) (node (lf 15772246187) (lf 9150512907644345892928) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885804043) (lf 3408193) (lf 127553281785876) (lf 2885804043)) (node (lf 1333096278779019272) (lf 131952334995532) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 12470512451469747699730) (lf 95662612267048) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7718199347) (lf 9150666047623862812768) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187977) (lf 3178861) (lf 134153707094086) (lf 1187977)) (node (lf 1387172460663054386) (lf 79169937834000) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1810525) (lf 1135030259721961512) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 1062972117538930708) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101715094462613) (lf 878297595049787416) (lf 8117540281008563880010) (lf 101715094462613)) (node (lf 12953542813) (lf 864774695634173976) (lf 12953542813) (lf 12953542813)) (node (lf 1925315) (lf 131953073193006) (lf 1925315) (lf 1925315)) (node (lf 974959) (lf 1099000917913403462) (lf 974959) (lf 974959)))) (node (node (node (lf 872488965) (lf 3359007) (lf 8117315066942334484492) (lf 872488965)) (node (lf 1564827) (lf 11678277678) (lf 1564827) (lf 1564827)) (node (lf 99740291233316286277107722) (lf 927827290380206108) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 131957302051044) (lf 14630469708) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 24740152582149) (lf 3293511) (lf 97867675353126) (lf 24740152582149)) (node (lf 8633913991695749628042) (lf 16913031292) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 135804250415315) (lf 138546787024936) (lf 135804250415315) (lf 135804250415315)) (node (lf 13724936103172250681444) (lf 1004413776705437704) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 129757942218856) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 100065222246416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839492374438441746460) (lf 864791188308672556) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 9445854497302006923448) (lf 14967046232) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 7969714099905612644488) (lf 1116982327987077144) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564855) (lf 864774695634239512) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 1008911876090232884) (lf 16443613413) (lf 16443613413)) (node (lf 1958111) (lf 990910671653404760) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617368583) (lf 3326251) (lf 7969876222341210996748) (lf 2617368583)) (node (lf 6510092321) (lf 131954482479156) (lf 6510092321) (lf 6510092321)) (node (lf 51132458639373) (lf 8265069172313467502620) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943823) (lf 119860592590926) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 3359063) (lf 120957688315946) (lf 1171471)) (node (lf 96218744414351) (lf 1117024662070427760) (lf 96218744414351) (lf 96218744414351)) (node (lf 1549291054346977304) (lf 1116994970222805032) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 7986896951) (lf 891789698409218060) (lf 7986896951) (lf 7986896951))) (node (node (lf 5838675991) (lf 3539325) (lf 9002839863767970807850) (lf 5838675991)) (node (lf 35737953542185) (lf 131951059927056) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827035) (lf 131948912148524) (lf 1827035) (lf 1827035)) (node (lf 9298289549712696230074) (lf 882803389875388466) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627467) (lf 1008895937198424092) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 102264782405656) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 16643981364) (lf 16577781959) (lf 16577781959)) (node (lf 17249050849) (lf 8707493781512778776584) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 22541129293829) (lf 3424565) (lf 8707836057283482812428) (lf 22541129293829)) (node (lf 1466531) (lf 1008913531397734458) (lf 1466531) (lf 1466531)) (node (lf 1843407) (lf 9298275991627431346204) (lf 1843407) (lf 1843407)) (node (lf 16175194349) (lf 131956025983066) (lf 16175194349) (lf 16175194349))) (node (node (lf 9346855575561) (lf 3375457) (lf 118759604551736) (lf 9346855575561)) (node (lf 63225878470707) (lf 85771570872336) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133398278219) (lf 138546787221544) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926621122665) (lf 801722103908155412) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 31337759301641) (lf 837759150552727568) (lf 8707755023276515573828) (lf 31337759301641)) (node (lf 1116998273120780440) (lf 783709901133512728) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 876645) (lf 1080987063388209196) (lf 876645) (lf 876645)) (node (lf 141304224719069) (lf 972885278027612228) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230805) (lf 131952334995496) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736550504384708614) (lf 117657945423896) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712081641) (lf 117659958689846) (lf 16712081641) (lf 16712081641)) (node (lf 3383707) (lf 8117315064743311228936) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 97865930522636) (lf 1597573)) (node (lf 188431) (lf 119859854393388) (lf 188431) (lf 188431)) (node (lf 1908873) (lf 85767007567900) (lf 1908873) (lf 1908873)) (node (lf 68727060930661) (lf 131954281152576) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10403029131) (lf 3522881) (lf 8707610881700160389140) (lf 10403029131)) (node (lf 1400875) (lf 963883583041880142) (lf 1400875) (lf 1400875)) (node (lf 1089990970954113218) (lf 1080959575597105192) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662515) (lf 1826879) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570207763) (lf 3285391) (lf 129755928952906) (lf 5570207763)) (node (lf 93696104730989123407855654) (lf 1116971880478507024) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605901) (lf 95662612267052) (lf 68725718605901) (lf 68725718605901)) (node (lf 141303956283577) (lf 14966734898) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 119309428007063) (lf 837759151089598488) (lf 8707908148962381332554) (lf 119309428007063)) (node (lf 12886425756) (lf 963853888912719896) (lf 12886425756) (lf 12886425756)) (node (lf 1597603) (lf 100060658843700) (lf 1597603) (lf 1597603)) (node (lf 115457138689183988937637950) (lf 990902975072010314) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 8117369110137863028748) (lf 4630618117)) (node (lf 1826967) (lf 1008913530592428078) (lf 1826967) (lf 1826967)) (node (lf 1053962173398212802) (lf 100066027552796) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 16912449612) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 3375437) (lf 111061815083046) (lf 42334217805837)) (node (lf 164933992292364) (lf 1080981571400237142) (lf 164933992292364) (lf 164933992292364)) (node (lf 135804116066455) (lf 12214255656) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028083) (lf 990866691188293640) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182836929063844724740) (lf 3449251) (lf 7231952430489609371686) (lf 10182836929063844724740)) (node (lf 9076653868811560468630) (lf 105562780467216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218653) (lf 1080963973643681836) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615707) (lf 15571083368) (lf 8389615707) (lf 8389615707))) (node (node (lf 7969822190145161560200) (lf 89620667007004) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1441222253865320504) (lf 1008889885857579032) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1892455) (lf 117653516156980) (lf 1892455) (lf 1892455)) (node (lf 8658067577) (lf 1099000919121363032) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9597689991) (lf 3506477) (lf 9002893890470824935436) (lf 9597689991)) (node (lf 15100813469) (lf 927848737836482614) (lf 15100813469) (lf 15100813469)) (node (lf 12249124504285601153036) (lf 117658213859356) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040714415) (lf 138552290541646) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301985295) (lf 3277145) (lf 107764085456946) (lf 5301985295)) (node (lf 12953444497) (lf 684626311150501904) (lf 12953444497) (lf 12953444497)) (node (lf 15101272279) (lf 12885426216) (lf 15101272279) (lf 15101272279)) (node (lf 16712130791) (lf 1004418175020449804) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893331) (lf 3506559) (lf 8117450199120411656248) (lf 10268893331)) (node (lf 66524279119913) (lf 8265123208911926280208) (lf 66524279119913) (lf 66524279119913)) (node (lf 70925010313305) (lf 981897974504865836) (lf 70925010313305) (lf 70925010313305)) (node (lf 68727329366109) (lf 1099000916571226162) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 1116999920441557020) (lf 1286173) (lf 1286173)) (node (lf 1459221259950268482) (lf 7896071238244798824472) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 1908841) (lf 1080981565829988404) (lf 1908841) (lf 1908841)) (node (lf 17249018049) (lf 91268592222216) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9740061023700435124228) (lf 3424567) (lf 9003001976861882023948) (lf 9740061023700435124228)) (node (lf 88859811120682653817520134) (lf 12886237248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15101190289) (lf 102258474057768) (lf 15101190289) (lf 15101190289)) (node (lf 16175177961) (lf 136354475212896) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224988445433233416) (lf 3490145) (lf 134152767569976) (lf 1224988445433233416)) (node (lf 102816619585683) (lf 9297861653864642740240) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139091) (lf 1117005965339246632) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528305946681) (lf 891794096455729172) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 48929945329673) (lf 10939924496) (lf 8707773037675025088580) (lf 48929945329673)) (node (lf 1531963) (lf 864774695634141208) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 1135043453861691436) (lf 942187) (lf 942187)) (node (lf 139104664527069) (lf 1044942872669577284) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10805813397) (lf 10939170860) (lf 10805813397) (lf 10805813397)) (node (lf 127008023109831) (lf 136349643374616) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 138550679928886) (lf 7315742763) (lf 7315742763)) (node (lf 3260681) (lf 9002839845076273135624) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 90117) (lf 3244301) (lf 8560280116893024223240) (lf 90117)) (node (lf 10537312397) (lf 10939367468) (lf 10537312397) (lf 10537312397)) (node (lf 1908935) (lf 8265123213309972791320) (lf 1908935) (lf 1908935)) (node (lf 16846266603) (lf 123157785346106) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268778631) (lf 3391803) (lf 93468420816916) (lf 10268778631)) (node (lf 1035923583015338118) (lf 622627) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16175079569) (lf 117653515894824) (lf 16175079569) (lf 16175079569)) (node (lf 17248952553) (lf 8265123247394833252438) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956873) (lf 3228003) (lf 120959433146436) (lf 9731956873)) (node (lf 1089973376418857106) (lf 79169937801232) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003407855771) (lf 16107044904) (lf 138003407855771) (lf 138003407855771)) (node (lf 113643491687329514818043960) (lf 1004418175557320724) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 84626873552489231146975240) (lf 1080953530431176720) (lf 8560280149878373056580) (lf 84626873552489231146975240)) (node (lf 12550824107) (lf 1008889885857480728) (lf 12550824107) (lf 12550824107)) (node (lf 1876163) (lf 105564793733166) (lf 1876163) (lf 1876163)) (node (lf 1056891) (lf 1004413780866187334) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1204363) (lf 3473689) (lf 115458116829196) (lf 1204363)) (node (lf 1319067) (lf 138549404860460) (lf 1319067) (lf 1319067)) (node (lf 58829174317131) (lf 1116978477548240924) (lf 58829174317131) (lf 58829174317131)) (node (lf 110016824881924623630630988) (lf 9150593972437638709312) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476885643) (lf 3260741) (lf 7453367392674450538516) (lf 11476885643)) (node (lf 102816082649227) (lf 14631067738) (lf 102816082649227) (lf 102816082649227)) (node (lf 1761367) (lf 5100699688) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 9127583752) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 3482023) (lf 120960775323736) (lf 12013707411)) (node (lf 135802102669491) (lf 864770297587728400) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057693) (lf 100059182432300) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956185273) (lf 14966882372) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 119307280490633) (lf 10939990040) (lf 9003074085033454960744) (lf 119307280490633)) (node (lf 16913006748) (lf 1134990677302935576) (lf 16913006748) (lf 16913006748)) (node (lf 7047258181) (lf 1116992771199516724) (lf 7047258181) (lf 7047258181)) (node (lf 2105535) (lf 972892974609006674) (lf 2105535) (lf 2105535)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 8117396131735627300876) (lf 10000375941)) (node (lf 4362346525) (lf 5100699683) (lf 4362346525) (lf 4362346525)) (node (lf 51132458688581) (lf 10469605404) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449960527) (lf 1080987063388209228) (lf 7449960527) (lf 7449960527))) (node (node (lf 86321394720901) (lf 3490127) (lf 134151559610406) (lf 86321394720901)) (node (lf 11142328850567594819598) (lf 1080983770423492698) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798001593970114710) (lf 1135007169977434152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136355885498596) (lf 9396019212) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 702645114753925252) (lf 3219847) (lf 8560280133385698639910) (lf 702645114753925252)) (node (lf 66524279136309) (lf 1008885487811264528) (lf 66524279136309) (lf 66524279136309)) (node (lf 138553499295900) (lf 105558217064492) (lf 138553499295900) (lf 138553499295900)) (node (lf 16980599003) (lf 1062940778773078054) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 878301993364799516) (lf 6107389979) (lf 6107389979)) (node (lf 2105537) (lf 819738700165857304) (lf 2105537) (lf 2105537)) (node (lf 6912794663) (lf 13825065012) (lf 6912794663) (lf 6912794663)) (node (lf 8658034785) (lf 76974940848136) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208417415) (lf 3457327) (lf 8117477196528920117260) (lf 11208417415)) (node (lf 15100813457) (lf 1008913531129298998) (lf 15100813457) (lf 15100813457)) (node (lf 12322920488879339913230) (lf 138548935098396) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13577380161132323242088) (lf 9298140911126400680014) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222795) (lf 3490139) (lf 127555295051826) (lf 11745222795)) (node (lf 16107700398) (lf 7895891089861657165840) (lf 16107700398) (lf 16107700398)) (node (lf 136903762043033) (lf 113254932774952) (lf 136903762043033) (lf 136903762043033)) (node (lf 16577781975) (lf 1044912086343999500) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 89619861700624) (lf 8707773031077955321912) (lf 14429642899)) (node (lf 66524279021593) (lf 85772107743256) (lf 66524279021593) (lf 66524279021593)) (node (lf 12987084341976450662432) (lf 15033172012) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 14020102025498824900700) (lf 1044936275599810616) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 85837127537679366701088780) (lf 10939367464) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15369543813) (lf 963853888912982040) (lf 15369543813) (lf 15369543813)) (node (lf 13282196226605860044840) (lf 864791189114060854) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3187075) (lf 108860778528776) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155655) (lf 3440913) (lf 6789068428839538032652) (lf 155655)) (node (lf 8117288054694580748428) (lf 113262784528428) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15637995657) (lf 9298167903037351002136) (lf 15637995657) (lf 15637995657)) (node (lf 16040943787) (lf 1008911876090331200) (lf 16040943787) (lf 16040943787))) (node (node (lf 1138699) (lf 3522875) (lf 108861583835156) (lf 1138699)) (node (lf 57728185999399) (lf 119859854393420) (lf 57728185999399) (lf 57728185999399)) (node (lf 50033618214931) (lf 136347495268392) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679251) (lf 9298276023513268551766) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715085) (lf 3178857) (lf 120959567364166) (lf 10805715085)) (node (lf 64324987412501) (lf 1134986279256391696) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029675162) (lf 1008926169741606952) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775554777) (lf 1004423673115541524) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 84628054252200188107210760) (lf 107212584583192) (lf 9003074065242245660740) (lf 84628054252200188107210760)) (node (lf 16845856939) (lf 783709901133545496) (lf 16845856939) (lf 16845856939)) (node (lf 1892547) (lf 117659421818926) (lf 1892547) (lf 1892547)) (node (lf 1007735) (lf 1004423676470984774) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1597587) (lf 3473693) (lf 129751768203276) (lf 1597587)) (node (lf 1826977) (lf 107214061273134) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385855918146) (lf 1008892084880769052) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 110016824881924623227781164) (lf 981897974504865868) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1155085) (lf 3211591) (lf 8707836061681529323540) (lf 1155085)) (node (lf 1053944579064422562) (lf 16107462768) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 65426780905495) (lf 119852807651368) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415221) (lf 882780300131205128) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12013756563) (lf 3195253) (lf 127558113624156) (lf 12013756563)) (node (lf 135801968418983) (lf 1008885487811067920) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839492374438441861148) (lf 123151745187884) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445854497302812360888) (lf 14093639762) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 119309428072601) (lf 1008895936929988632) (lf 119309428072601) (lf 119309428072601)) (node (lf 516143) (lf 8264925054926368129048) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 105558217064500) (lf 15906709733) (lf 15906709733)) (node (lf 2023663) (lf 1062964968028889170) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1105927) (lf 3522857) (lf 7305793435686459179020) (lf 1105927)) (node (lf 6509830169) (lf 117660831105076) (lf 6509830169) (lf 6509830169)) (node (lf 51132458688525) (lf 1116978477548535836) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194343) (lf 1135039055815114828) (lf 16175194343) (lf 16175194343))) (node (node (lf 85771571798154) (lf 3227987) (lf 108863060230186) (lf 85771571798154)) (node (lf 11745419407) (lf 1117015865977405536) (lf 11745419407) (lf 11745419407)) (node (lf 66526426882073) (lf 981886979388424232) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147479) (lf 1004403881369075724) (lf 8121147479) (lf 8121147479))) (node (node (lf 85772108734596) (lf 3441021) (lf 7305739408983605051434) (lf 85772108734596)) (node (lf 31339772715033) (lf 8265069165716397735952) (lf 31339772715033) (lf 31339772715033)) (node (lf 778327) (lf 113254932774956) (lf 778327) (lf 778327)) (node (lf 16846250203) (lf 972870984376451114) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698127515) (lf 10940022812) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 8855256894083166552088) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 14630469684) (lf 15638257831) (lf 15638257831)) (node (lf 8657838145) (lf 7453115184498247565320) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1122313) (lf 3277107) (lf 9002956940865608237068) (lf 1122313)) (node (lf 417827) (lf 1135014320695902262) (lf 417827) (lf 417827)) (node (lf 16040714439) (lf 9298167905236374257692) (lf 16040714439) (lf 16040714439)) (node (lf 1657395039200723048) (lf 136353804124246) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892968591) (lf 3277149) (lf 108863999754296) (lf 13892968591)) (node (lf 16107700368) (lf 702640710196887568) (lf 16107700368) (lf 16107700368)) (node (lf 16711884953) (lf 123151745384488) (lf 16711884953) (lf 16711884953)) (node (lf 2039929) (lf 9932890132) (lf 2039929) (lf 2039929))) (node (node (lf 7896026202252887867526) (lf 107212047810576) (lf 9003056044246666379320) (lf 7896026202252887867526)) (node (lf 136902151184537) (lf 9150287705672744402968) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101272225) (lf 1008923970718318636) (lf 15101272225) (lf 15101272225)) (node (lf 16980599021) (lf 1004413780731969604) (lf 16980599021) (lf 16980599021))) (node (node (lf 10478164982626875768844) (lf 119859854393384) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12027736550504854511682) (lf 7896134288639582126104) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136905372803301) (lf 12214435894) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326211) (lf 127552476479496) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 8707529812508821061644) (lf 1138821)) (node (lf 778273) (lf 1597484) (lf 778273) (lf 778273)) (node (lf 15638143173) (lf 85765396955164) (lf 15638143173) (lf 15638143173)) (node (lf 9224444023324234301610) (lf 117660629778496) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033517067) (lf 3440961) (lf 129752305074196) (lf 5033517067)) (node (lf 1333122668064743462) (lf 131954482479180) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 12470512453668770955282) (lf 927837185984806952) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577896691) (lf 9298240000213807661152) (lf 16577896691) (lf 16577896691))) (node (node (lf 1319057) (lf 3244397) (lf 118760812511306) (lf 1319057)) (node (lf 11363716797751741530132) (lf 927820693310373904) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332555817037) (lf 1117024657037197352) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905775325369) (lf 1099000914557960212) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 119307280507029) (lf 107212584681496) (lf 8707836091368343273546) (lf 119307280507029)) (node (lf 16980123835) (lf 83567984345112) (lf 16980123835) (lf 16980123835)) (node (lf 1925283) (lf 136351119769646) (lf 1925283) (lf 1925283)) (node (lf 974943) (lf 1004418179181199434) (lf 974943) (lf 974943)))) (node (node (node (lf 1409359877) (lf 3408159) (lf 8560036924712169029644) (lf 1409359877)) (node (lf 1826971) (lf 11677491246) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 10469408796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554573168874) (lf 15033172044) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 24740957921293) (lf 3342663) (lf 101166210285606) (lf 24740957921293)) (node (lf 59926403964941) (lf 981902379597906006) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804250415303) (lf 864791188308672552) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724918087124272316468) (lf 945830694914506760) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1220629) (lf 3375481) (lf 134155988795496) (lf 1220629)) (node (lf 9076653869361651925158) (lf 7896026197850478526480) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218715) (lf 100060658843692) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445854496202495295672) (lf 14764728412) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 7969822190145161576596) (lf 1135014318682636312) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564847) (lf 83567984410648) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 1116998268757737524) (lf 15906676933) (lf 15906676933)) (node (lf 1958079) (lf 1004423677678944344) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4764852231) (lf 3375405) (lf 8117450174931155845132) (lf 4764852231)) (node (lf 10805813401) (lf 138551552344116) (lf 10805813401) (lf 10805813401)) (node (lf 59928551661581) (lf 8855364982673246896156) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943791) (lf 123159127523406) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140973579) (lf 3490135) (lf 127554758180906) (lf 1140973579)) (node (lf 131403384971407) (lf 1135039058432458864) (lf 131403384971407) (lf 131403384971407)) (node (lf 1549304248486510616) (lf 1135009369000722472) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 7986798647) (lf 909804096918732812) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691175955) (lf 3359103) (lf 9003001993354556440618) (lf 3691175955)) (node (lf 35737953542169) (lf 136349106503696) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827031) (lf 136347495530540) (lf 1827031) (lf 1827031)) (node (lf 2072701) (lf 1004410480989077554) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 1008913529384468508) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 864774696439644184) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 16912449588) (lf 16577781927) (lf 16577781927)) (node (lf 17249050817) (lf 81372987424776) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 22541666164741) (lf 3506485) (lf 9002983962463372509196) (lf 22541666164741)) (node (lf 1368103) (lf 1080971125435793466) (lf 1368103) (lf 1368103)) (node (lf 1974479) (lf 95660598984744) (lf 1974479) (lf 1974479)) (node (lf 16175194345) (lf 136354072559706) (lf 16175194345) (lf 16175194345))) (node (node (lf 18143082815497) (lf 3408225) (lf 120958627840056) (lf 18143082815497)) (node (lf 92487031319406406334308386) (lf 8264843985735028801552) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 104576584825608357357961242) (lf 13825065000) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926621122649) (lf 828743701672427540) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 48929945346057) (lf 89619861962768) (lf 7748542345840383574084) (lf 48929945346057)) (node (lf 136351858475160) (lf 83566373699608) (lf 136351858475160) (lf 136351858475160)) (node (lf 942181) (lf 1117015860944044076) (lf 942181) (lf 942181)) (node (lf 17249050869) (lf 1004421477313478724) (lf 17249050869) (lf 17249050869))) (node (node (lf 10537361549) (lf 131954482479144) (lf 10537361549) (lf 10537361549)) (node (lf 98531217821735768159698950) (lf 119856968712216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664621465828) (lf 123157516910646) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178761) (lf 8707610875103090622472) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 101164465455116) (lf 1138823)) (node (lf 516119) (lf 123156241842220) (lf 516119) (lf 516119)) (node (lf 15638143113) (lf 927827290380107804) (lf 15638143113) (lf 15638143113)) (node (lf 68727060930637) (lf 136352327729216) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476770955) (lf 3547567) (lf 7231952420594004721684) (lf 11476770955)) (node (lf 32438747504683) (lf 1008919577168183374) (lf 32438747504683) (lf 32438747504683)) (node (lf 981902380672499858) (lf 1135002771930857512) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880275) (lf 134155384815679) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570256915) (lf 3375473) (lf 134153975529546) (lf 5570256915)) (node (lf 93696104730989123407855638) (lf 1134986279256424464) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398229021) (lf 927837185984806956) (lf 51133398229021) (lf 51133398229021)) (node (lf 136905641238745) (lf 12348547128) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88520954912905) (lf 878304192119652376) (lf 9003074068540780544074) (lf 88520954912905)) (node (lf 16913006778) (lf 981868287690637336) (lf 16913006778) (lf 16913006778)) (node (lf 8929278100447367282850) (lf 12214255668) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105595) (lf 1044946171204460618) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 8707664920497642422284) (lf 4630683653)) (node (lf 1564815) (lf 1080971124630487086) (lf 1564815) (lf 1564815)) (node (lf 981897982089117834) (lf 9150404801462079504412) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211051) (lf 981902372551442508) (lf 7584211051) (lf 7584211051))) (node (node (lf 81000833945388945089052676) (lf 3457357) (lf 118758396592166) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 1117010366271782998) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571270) (lf 963870381587218472) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104933028069) (lf 1004423672310235144) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182836931262867980292) (lf 3473785) (lf 8707691956389057855526) (lf 10182836931262867980292)) (node (lf 1515577) (lf 7896071233846752313360) (lf 1515577) (lf 1515577)) (node (lf 138553499295962) (lf 1116992771199516716) (lf 138553499295962) (lf 138553499295962)) (node (lf 8389615675) (lf 15838576735) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 107212853051420) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705568800) (lf 1080947480969248792) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 119852807847988) (lf 7047274567) (lf 7047274567)) (node (lf 8658067569) (lf 1044956066809110620) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10134560903) (lf 3522861) (lf 7453376395475658784780) (lf 10134560903)) (node (lf 10805780625) (lf 13087719478) (lf 10805780625) (lf 10805780625)) (node (lf 1695823) (lf 119857237147676) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 8043744299713359953998) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956875) (lf 3359067) (lf 108863597101106) (lf 9731956875)) (node (lf 16174817455) (lf 684626311687372816) (lf 16174817455) (lf 16174817455)) (node (lf 136904298930391) (lf 963875879145439272) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130775) (lf 972854491702034444) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893319) (lf 3539327) (lf 8560172056890246201400) (lf 10268893319)) (node (lf 66524279119897) (lf 8855446040869469945872) (lf 66524279119897) (lf 66524279119897)) (node (lf 12987084341976450695256) (lf 1008919572671741996) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 114852675792889672658419804) (lf 882806688410271800) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 18143888187405) (lf 10939105320) (lf 18143888187405) (lf 18143888187405)) (node (lf 1459208065340948484) (lf 8265006119719660945432) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 66528037642281) (lf 1135024762163740724) (lf 66528037642281) (lf 66528037642281)) (node (lf 17248952545) (lf 93467615510536) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9740061028098481635332) (lf 3473719) (lf 8707908114877520871436) (lf 9740061028098481635332)) (node (lf 100617059360903) (lf 13087801408) (lf 100617059360903) (lf 100617059360903)) (node (lf 16174932113) (lf 105557411594280) (lf 16174932113) (lf 16174932113)) (node (lf 16175177961) (lf 138553498501216) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224996691971784716) (lf 3514795) (lf 108864805060676) (lf 1224996691971784716)) (node (lf 133603213631667) (lf 79167790317584) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139083) (lf 1135020364117164072) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926621024345) (lf 1004411578487455764) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 48932092846101) (lf 13087408144) (lf 9002920942854914785348) (lf 48932092846101)) (node (lf 11584834533905444192282) (lf 83567984312344) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 106994141370981130044981282) (lf 11677368366) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980549869) (lf 1062957271447494724) (lf 16980549869) (lf 16980549869))) (node (node (lf 121506840682645) (lf 13086654508) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486466157489704943750) (lf 138548666662936) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960523) (lf 8265123229802647207990) (lf 7449960523) (lf 7449960523)) (node (lf 3293449) (lf 7453367386077380771848) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 8707908112678497615880) (lf 155653)) (node (lf 121506572181645) (lf 5100822572) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630345) (lf 9150566928849641881624) (lf 1630345) (lf 1630345)) (node (lf 15906726091) (lf 131953878499386) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268778629) (lf 3440955) (lf 97866467393556) (lf 10268778629)) (node (lf 1035927981061849222) (lf 1335372) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131956429406352) (lf 119852807585832) (lf 131956429406352) (lf 131956429406352)) (node (lf 1974505) (lf 8855446079352376918102) (lf 1974505) (lf 1974505))) (node (node (lf 1187983) (lf 3260771) (lf 127556503011396) (lf 1187983)) (node (lf 8929061901273685835922) (lf 9664004112) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407790235) (lf 16643981352) (lf 138003407790235) (lf 138003407790235)) (node (lf 113643749955258445145505848) (lf 972858889748545556) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054144109948558278664) (lf 1080971122617221136) (lf 8707854102468317904964) (lf 84628054144109948558278664)) (node (lf 12550824091) (lf 1080947480969150488) (lf 12550824091) (lf 12550824091)) (node (lf 1876131) (lf 11677564974) (lf 1876131) (lf 1876131)) (node (lf 1056887) (lf 945864779774967878) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1335435) (lf 3490073) (lf 118756651761676) (lf 1335435)) (node (lf 1319063) (lf 138551552344108) (lf 1319063) (lf 1319063)) (node (lf 43435877294091) (lf 1134992876326158364) (lf 43435877294091) (lf 43435877294091)) (node (lf 110016382146554406048989228) (lf 9298276011418640646208) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624369291) (lf 3293509) (lf 8707745989688981749780) (lf 13624369291)) (node (lf 129205167055019) (lf 14631329882) (lf 129205167055019) (lf 129205167055019)) (node (lf 48934106587207) (lf 113254932578344) (lf 48934106587207) (lf 48934106587207)) (node (lf 9224480056519836713138) (lf 14966390792) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 3506545) (lf 127557845188696) (lf 14161191059)) (node (lf 101717107859607) (lf 79169937899536) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718491165) (lf 105557411659820) (lf 68725718491165) (lf 68725718491165)) (node (lf 141303956054201) (lf 13288333382) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 119309428007061) (lf 13087473688) (lf 119309428007061) (lf 119309428007061)) (node (lf 532543) (lf 783709901536215064) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 1135007169977434164) (lf 7852630117) (lf 7852630117)) (node (lf 2056439) (lf 1004421478253002834) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221601413) (lf 3375401) (lf 8560117989505461846028) (lf 13221601413)) (node (lf 6509830173) (lf 5100822580) (lf 6509830173) (lf 6509830173)) (node (lf 59928551710789) (lf 963856087936237596) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927727) (lf 1117015860944044108) (lf 7449927727) (lf 7449927727))) (node (node (lf 702640716170477700) (lf 3539279) (lf 97867943788586) (lf 702640716170477700)) (node (lf 11745452199) (lf 1080987066810892384) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 102259682132008) (lf 1777753) (lf 1777753)) (node (lf 138554908754148) (lf 14966423564) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 85772108734610) (lf 3375485) (lf 8707908129171172032550) (lf 85772108734610)) (node (lf 35737953558569) (lf 1116971880478769168) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826911) (lf 12885426220) (lf 1826911) (lf 1826911)) (node (lf 16980598971) (lf 1099000915765919782) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361555) (lf 878304192388087836) (lf 10537361555) (lf 10537361555)) (node (lf 12953526433) (lf 100065759117336) (lf 12953526433) (lf 12953526433)) (node (lf 16040927463) (lf 1080977167783411764) (lf 16040927463) (lf 16040927463)) (node (lf 8658034753) (lf 6124949611188743929864) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355901063) (lf 3506479) (lf 8707773006888699510796) (lf 13355901063)) (node (lf 15101075617) (lf 1080971125167358006) (lf 15101075617) (lf 15101075617)) (node (lf 13893198023) (lf 8043744272225569259548) (lf 13893198023) (lf 13893198023)) (node (lf 13577380161132323242088) (lf 119861129461846) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706443) (lf 3539291) (lf 129754318340146) (lf 13892706443)) (node (lf 16107552912) (lf 8264825971336519286800) (lf 16107552912) (lf 16107552912)) (node (lf 16711950553) (lf 622632) (lf 16711950553) (lf 16711950553)) (node (lf 16577781943) (lf 1062926485121654796) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 107212047745040) (lf 8707854095871248138296) (lf 12282159239)) (node (lf 106115288719513) (lf 7895909108658213191704) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305049) (lf 16107044908) (lf 15101305049) (lf 15101305049)) (node (lf 139105067245805) (lf 1099000916973879352) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10478164982626875818004) (lf 13086851112) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 125357547602052) (lf 1008889885857775640) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282196226605860028456) (lf 105565330604086) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3195139) (lf 111059801817096) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286739) (lf 3457297) (lf 7231790286609372577804) (lf 286739)) (node (lf 270363) (lf 360483) (lf 270363) (lf 270363)) (node (lf 1777861) (lf 9150666008041444212760) (lf 1777861) (lf 1777861)) (node (lf 16846250187) (lf 1116998268757835840) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885787659) (lf 3350935) (lf 118757188632596) (lf 2885787659)) (node (lf 57727112241161) (lf 123156241842252) (lf 57727112241161) (lf 57727112241161)) (node (lf 12470512453668972421186) (lf 138546786959400) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7852679219) (lf 8855446081551400173658) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805715085) (lf 3211625) (lf 127556637229126) (lf 10805715085)) (node (lf 64325255864341) (lf 79168327221264) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029609626) (lf 1080987063388209192) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775554745) (lf 1044916484390510612) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 84628054252200188107194376) (lf 89620398571544) (lf 8707773038774536716358) (lf 84628054252200188107194376)) (node (lf 16845856923) (lf 83566373732376) (lf 16845856923) (lf 16845856923)) (node (lf 1892515) (lf 119858445107246) (lf 1892515) (lf 1892515)) (node (lf 1007727) (lf 1044943972181205062) (lf 1007727) (lf 1007727)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 134149814779916) (lf 7158066364012550996100)) (node (lf 1269911) (lf 927848737299611694) (lf 1269911) (lf 1269911)) (node (lf 99739700883462732043010058) (lf 95667980976156) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1135039063399416036) (lf 1008919572671742028) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 15944059559947) (lf 3227975) (lf 9002983966861419020308) (lf 15944059559947)) (node (lf 1053937981793255562) (lf 16107724912) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 103367511432038939215151126) (lf 123151745187880) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867109) (lf 891787499385962504) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161240211) (lf 3277173) (lf 129757136912476) (lf 14161240211)) (node (lf 135801968418967) (lf 1080943082922737680) (lf 135801968418967) (lf 135801968418967)) (node (lf 105181121531399715726917660) (lf 131948911951916) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 9445854497302812229816) (lf 14966997074) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 119309428007049) (lf 1008913529116033048) (lf 119309428007049) (lf 119309428007049)) (node (lf 1581247) (lf 9150368770466037219352) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 12885426228) (lf 16443580645) (lf 16443580645)) (node (lf 2023647) (lf 1062972121699680338) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2617319431) (lf 3162411) (lf 7453367388276404027404) (lf 2617319431)) (node (lf 4362346513) (lf 119859854393396) (lf 4362346513) (lf 4362346513)) (node (lf 59928551710733) (lf 113260167282716) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194319) (lf 1135043453861691468) (lf 16175194319) (lf 16175194319))) (node (node (lf 85771370446980) (lf 3277139) (lf 115460130095146) (lf 85771370446980)) (node (lf 16040452263) (lf 1135030262339436640) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769369) (lf 1008908577555300392) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147447) (lf 882782499154460684) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 3473789) (lf 7748461266753439596586) (lf 1237015)) (node (lf 66524279136297) (lf 117657408552976) (lf 66524279136297) (lf 66524279136297)) (node (lf 778319) (lf 622636) (lf 778319) (lf 778319)) (node (lf 16846250171) (lf 1004421475568648234) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 13087506460) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 9150404799263056248856) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 15033172020) (lf 16040911047) (lf 16040911047)) (node (lf 17249050873) (lf 7969624018563054534664) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13745036271623) (lf 3326259) (lf 8117540246923703418892) (lf 13745036271623)) (node (lf 1368227) (lf 13087752250) (lf 1368227) (lf 1368227)) (node (lf 131405532717199) (lf 9150666010240467468316) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657395039200706664) (lf 138552827412566) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 7600842263877932630150) (lf 3342685) (lf 111063023042616) (lf 7600842263877932630150)) (node (lf 1466419) (lf 7084252365015470014480) (lf 1466419) (lf 1466419)) (node (lf 1117015867454570648) (lf 131948912148520) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 66528440393833) (lf 14966489108) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1253401) (lf 819744752043212816) (lf 9003074058645175894072) (lf 1253401)) (node (lf 105565532897432) (lf 9297861658262689251352) (lf 105565532897432) (lf 105565532897432)) (node (lf 9445746397716005191840) (lf 1117010363385823276) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 16980599005) (lf 945863680263340100) (lf 16980599005) (lf 16980599005))) (node (node (lf 86322065875085) (lf 123156241842216) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027664488512300269574) (lf 8265069170114444247064) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145189) (lf 1008906378532192310) (lf 16175145189) (lf 16175145189)) (node (lf 3350935) (lf 129751499767816) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 91268860657676) (lf 1204357)) (node (lf 221207) (lf 117658683621420) (lf 221207) (lf 221207)) (node (lf 1908953) (lf 819740897712603164) (lf 1908953) (lf 1908953)) (node (lf 1941613) (lf 119859653066816) (lf 1941613) (lf 1941613))) (node (node (lf 80396297311661228071944203) (lf 3473729) (lf 134150351650836) (lf 80396297311661228071944203)) (node (lf 10920940896786378440712) (lf 138551552344140) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 102158438020456222074355730) (lf 11677319208) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846332147) (lf 9298276029010826690656) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 3260781) (lf 120959835799626) (lf 1204243)) (node (lf 1499191) (lf 9664036880) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 1135039055815114792) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283625) (lf 14966636582) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 101715094462601) (lf 819744752580083736) (lf 8707854105766852788298) (lf 101715094462601)) (node (lf 16980074653) (lf 927825091356885016) (lf 16980074653) (lf 16980074653)) (node (lf 1990851) (lf 138550143057966) (lf 1990851) (lf 1990851)) (node (lf 909407) (lf 972888576562495562) (lf 909407) (lf 909407)))) (node (node (node (lf 4630585349) (lf 3473695) (lf 8707610877302113878028) (lf 4630585349)) (node (lf 1237135) (lf 13087653934) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 1080949679992504348) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554371817700) (lf 16107044940) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 42333143965709) (lf 3162443) (lf 107763280150566) (lf 42333143965709)) (node (lf 164929764409356) (lf 1008923975214694486) (lf 164929764409356) (lf 164929764409356)) (node (lf 135804116164807) (lf 100060658843688) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936101522781798452) (lf 1004418174752014344) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 29139004497941) (lf 3408249) (lf 134156257230956) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 9150404794865009737744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890977949) (lf 12214255660) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056315) (lf 14967079004) (lf 2056315) (lf 2056315))) (node (node (lf 7969822186296669536392) (lf 89620666974236) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581121) (lf 10200973336) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 113254932774964) (lf 16443547845) (lf 16443547845)) (node (lf 9445859000902036996286) (lf 1062968266563772504) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4764917767) (lf 3391789) (lf 8560172032700990390284) (lf 4764917767)) (node (lf 10805813393) (lf 837769597188259894) (lf 10805813393) (lf 10805813393)) (node (lf 59929625468941) (lf 9150512887853136592924) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040911055) (lf 131955220676686) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154255887) (lf 3178841) (lf 134151828045866) (lf 3154255887)) (node (lf 131403384938639) (lf 5756068777307456864272) (lf 131403384938639) (lf 131403384938639)) (node (lf 12691900407449987498008) (lf 105558217064488) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 7986667575) (lf 1004413776973873164) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838659603) (lf 3383707) (lf 8117396152626348228658) (lf 5838659603)) (node (lf 66524816023605) (lf 138548129792016) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827023) (lf 138546787221548) (lf 1827023) (lf 1827023)) (node (lf 68727732084845) (lf 1004418177570586674) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698373275) (lf 1080953531236483100) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 7600923333064909127704) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 981902372551442484) (lf 15503777959) (lf 15503777959)) (node (lf 17249018097) (lf 6789068426640514777096) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 22541666230281) (lf 3359031) (lf 8560280119092047478796) (lf 22541666230281)) (node (lf 30239724216359) (lf 105564055633984) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695889) (lf 3490021416) (lf 1695889) (lf 1695889)) (node (lf 16175194345) (lf 138553095848026) (lf 16175194345) (lf 16175194345))) (node (node (lf 10035172900632860393480) (lf 3440993) (lf 127555697705016) (lf 10035172900632860393480)) (node (lf 92487031301390908245950482) (lf 8855139796094808195088) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 104576584825608357357895706) (lf 1008919572671741992) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528306077785) (lf 882786897200971796) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 48930482233365) (lf 107212048007184) (lf 7969903274725300846660) (lf 48930482233365)) (node (lf 1116998273120780440) (lf 819738698689347608) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 876647) (lf 1135030259721961516) (lf 876647) (lf 876647)) (node (lf 17249050861) (lf 990899676537126980) (lf 17249050861) (lf 17249050861))) (node (node (lf 14832345243) (lf 138551552344104) (lf 14832345243) (lf 14832345243)) (node (lf 14430101703) (lf 123155503644696) (lf 14430101703) (lf 14430101703)) (node (lf 1925227) (lf 131953610063926) (lf 1925227) (lf 1925227)) (node (lf 3211529) (lf 7231952413996934955016) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 107761535320076) (lf 1204359)) (node (lf 778263) (lf 123158389325868) (lf 778263) (lf 778263)) (node (lf 1044953874094915720) (lf 10469310492) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 68727060930605) (lf 138551351017536) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624254603) (lf 3178821) (lf 7969822183543728963604) (lf 13624254603)) (node (lf 58827026554891) (lf 1008919579315667022) (lf 58827026554891) (lf 58827026554891)) (node (lf 1089988771729391762) (lf 100059182432296) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880243) (lf 630578720997998600) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570453523) (lf 3408241) (lf 120960372670546) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 95667175669776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 11677319212) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905641238713) (lf 12348809272) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 101715631349909) (lf 89620398833688) (lf 8707908156658962727000) (lf 101715631349909)) (node (lf 138551351525532) (lf 1008889885857513496) (lf 138551351525532) (lf 138551351525532)) (node (lf 1876069) (lf 963870381587218484) (lf 1876069) (lf 1876069)) (node (lf 2105591) (lf 1062960569982378058) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9463472261) (lf 3211559) (lf 7231952416195958210572) (lf 9463472261)) (node (lf 8191210140627507527822) (lf 1135014320159031342) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053955576127045770) (lf 102265050841116) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211047) (lf 1008923970718318668) (lf 7584211047) (lf 7584211047))) (node (node (lf 81000834017446539126980612) (lf 3359055) (lf 120957419880486) (lf 81000834017446539126980612)) (node (lf 11142112669538808283150) (lf 1135024766928781398) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8191327264458147414166) (lf 1008906378532012072) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135043461982863588) (lf 1044909887320743944) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 86321931657363) (lf 3506553) (lf 9002839861568947552294) (lf 86321931657363)) (node (lf 35737953558581) (lf 8265006115321614434320) (lf 35737953558581) (lf 35737953558581)) (node (lf 123160135155868) (lf 1135007169977434156) (lf 123160135155868) (lf 123160135155868)) (node (lf 8255135803) (lf 15839518828) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959660571) (lf 878297595318222876) (lf 3959660571) (lf 3959660571)) (node (lf 1441222253865320480) (lf 1116976278525083672) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7047274535) (lf 123151745384500) (lf 7047274535) (lf 7047274535)) (node (lf 8658067553) (lf 1062970465587028060) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208302727) (lf 3359023) (lf 8707754992490189996044) (lf 11208302727)) (node (lf 12953329817) (lf 963877534855512118) (lf 12953329817) (lf 12953329817)) (node (lf 61028197556295) (lf 123155772080156) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 8265105228598277226574) (lf 1974385) (lf 1974385))) (node (node (lf 9731956871) (lf 3391835) (lf 115460666966066) (lf 9731956871)) (node (lf 16174669969) (lf 6715299469142098378768) (lf 16174669969) (lf 16174669969)) (node (lf 123709622509721) (lf 1008911876090232872) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712130743) (lf 1004421473555382284) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282175639) (lf 878285499884830736) (lf 8707746009480191049784) (lf 12282175639)) (node (lf 35737953443865) (lf 9298167898639304491024) (lf 35737953443865) (lf 35737953443865)) (node (lf 12986944728738600517664) (lf 1135020364117164076) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 14020102025499227619436) (lf 1004413779926663224) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 51129505521677) (lf 13086588968) (lf 51129505521677) (lf 51129505521677)) (node (lf 11953940561512599404548) (lf 9150449835259330035736) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196226605860044900) (lf 1080987063388209204) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 17248952513) (lf 97865662087176) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9740061028098951421958) (lf 3506487) (lf 9003056020057410568204) (lf 9740061028098951421958)) (node (lf 127005875364007) (lf 1008911880586788928) (lf 127005875364007) (lf 127005875364007)) (node (lf 1974497) (lf 5100634152) (lf 1974497) (lf 1974497)) (node (lf 17248952557) (lf 136355548954736) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224996691971784712) (lf 3539297) (lf 111063828348996) (lf 1224996691971784712)) (node (lf 837769598262853778) (lf 79168327188496) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733373595) (lf 14362001448) (lf 121510733373595) (lf 121510733373595)) (node (lf 66527500640313) (lf 909808494965243924) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 31338296188937) (lf 963877532305375248) (lf 8707809066472044118084) (lf 31338296188937)) (node (lf 11585104751532957909034) (lf 927825091356852248) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892581) (lf 963865983540690990) (lf 1892581) (lf 1892581)) (node (lf 16980549853) (lf 1062972120760156228) (lf 16980549853) (lf 16980549853))) (node (node (lf 10805813389) (lf 102265520603180) (lf 10805813389) (lf 10805813389)) (node (lf 1630405) (lf 8043744270026546003992) (lf 1630405) (lf 1630405)) (node (lf 8255266891) (lf 9150593966940080570422) (lf 8255266891) (lf 8255266891)) (node (lf 3326217) (lf 8707745983091911983112) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 286725) (lf 3375377) (lf 81373255860236) (lf 286725)) (node (lf 14832345237) (lf 13086851116) (lf 14832345237) (lf 14832345237)) (node (lf 15638143175) (lf 8855446045267516456984) (lf 15638143175) (lf 15638143175)) (node (lf 15906726059) (lf 927847081589702720) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268844169) (lf 3473723) (lf 101165002326036) (lf 10268844169)) (node (lf 8486322024707295297670) (lf 1597516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728595) (lf 123151745122344) (lf 1728595) (lf 1728595)) (node (lf 2105585) (lf 9150593984532266614870) (lf 2105585) (lf 2105585))) (node (node (lf 9731940489) (lf 3309923) (lf 129755526299716) (lf 9731940489)) (node (lf 31339638579221) (lf 1008885487810969616) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029675210) (lf 16912449576) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 113643749955257345633878072) (lf 1004421474092253204) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 84628054252200188107210772) (lf 1135014318145765392) (lf 9003002007648207601732) (lf 84628054252200188107210772)) (node (lf 16845856947) (lf 1116976278524985368) (lf 16845856947) (lf 16845856947)) (node (lf 1925351) (lf 1080959575597350958) (lf 1925351) (lf 1925351)) (node (lf 1056879) (lf 972886377539240006) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1597579) (lf 3375389) (lf 120955675049996) (lf 1597579)) (node (lf 1319055) (lf 107214061076526) (lf 1319055) (lf 1319055)) (node (lf 58829979639883) (lf 85767007600668) (lf 58829979639883) (lf 58829979639883)) (node (lf 110016824881924623630434348) (lf 13825065036) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 13624500363) (lf 3342661) (lf 8707773011286746021908) (lf 13624500363)) (node (lf 129204361715851) (lf 15033720928) (lf 129204361715851) (lf 129204361715851)) (node (lf 65426781003847) (lf 426024) (lf 65426781003847) (lf 65426781003847)) (node (lf 2007157) (lf 828737104602660872) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 3539313) (lf 129756868477016) (lf 12013723795)) (node (lf 135802102669479) (lf 9664102416) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839492374438441861196) (lf 5100699692) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 136904835801273) (lf 14966898758) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 101715631349897) (lf 963859940656201752) (lf 101715631349897) (lf 101715631349897)) (node (lf 516155) (lf 95667712540696) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 12482723892) (lf 7315693637) (lf 7315693637)) (node (lf 2056431) (lf 1004423677276291154) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221666949) (lf 3424553) (lf 8707691942095406694412) (lf 13221666949)) (node (lf 2214797329) (lf 1335348) (lf 2214797329) (lf 2214797329)) (node (lf 42336231399437) (lf 981870486714155036) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 1135030259721961548) (lf 7449731119) (lf 7449731119))) (node (node (lf 702640716170477700) (lf 3162451) (lf 101166478721066) (lf 702640716170477700)) (node (lf 11745452175) (lf 1080987068958376032) (lf 11745452175) (lf 11745452175)) (node (lf 66526963769431) (lf 12482723880) (lf 66526963769431) (lf 66526963769431)) (node (lf 138555110105316) (lf 765688908842614796) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 83572884127876) (lf 3391869) (lf 6789203553321033809962) (lf 83572884127876)) (node (lf 35737953558553) (lf 113259361976336) (lf 35737953558553) (lf 35737953558553)) (node (lf 794719) (lf 1116998268757737516) (lf 794719) (lf 794719)) (node (lf 16846315739) (lf 882798991828877354) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361547) (lf 107212853313564) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 7896026202248525037592) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 1135020364117164084) (lf 16577798375) (lf 16577798375)) (node (lf 8657969249) (lf 6789032397843495747592) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13356032135) (lf 3522863) (lf 9002920912068589207564) (lf 13356032135)) (node (lf 319523) (lf 1116992774085738550) (lf 319523) (lf 319523)) (node (lf 16040714443) (lf 8265105201110486532124) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792662171752) (lf 123159664394326) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11745222791) (lf 3178845) (lf 134152364916786) (lf 11745222791)) (node (lf 131954281660560) (lf 9150269686876188377104) (lf 131954281660560) (lf 131954281660560)) (node (lf 15101272217) (lf 117653516156968) (lf 15101272217) (lf 15101272217)) (node (lf 16577650871) (lf 1062926485121916940) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 878297594512916496) (lf 9003002001051137835064) (lf 14429642887)) (node (lf 136902151184567) (lf 8043483061248158040088) (lf 136902151184567) (lf 136902151184567)) (node (lf 17248821469) (lf 16643981356) (lf 17248821469) (lf 17248821469)) (node (lf 139105067245789) (lf 891820484734795844) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10478164982626875817996) (lf 1335336) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1630279) (lf 1116976278525280280) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 8265006136212335362102) (lf 136905372803303) (lf 136905372803303)) (node (lf 3219847) (lf 118756383326216) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490065) (lf 7453151215494289850380) (lf 77978150488493595035746308)) (node (lf 270359) (lf 1335340) (lf 270359) (lf 270359)) (node (lf 1908933) (lf 9298275989428408090648) (lf 1908933) (lf 1908933)) (node (lf 16846250155) (lf 113262583201856) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033271307) (lf 3375425) (lf 120956211920916) (lf 5033271307)) (node (lf 57728185999369) (lf 123158389325900) (lf 57728185999369) (lf 57728185999369)) (node (lf 12470404365078690807826) (lf 95661001654312) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8255332403) (lf 9150593986731289870426) (lf 8255332403) (lf 8255332403))) (node (node (lf 1187981) (lf 3309929) (lf 129755660517446) (lf 1187981)) (node (lf 1387139475112869908) (lf 864770297587662864) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9224371956382669815962) (lf 1117015860944044072) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775456473) (lf 1062930883168428052) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 84122774184073) (lf 107212584615960) (lf 8707809069770579001418) (lf 84122774184073)) (node (lf 9224227823600260169882) (lf 819738698689380376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 123156980039726) (lf 1990891) (lf 1990891)) (node (lf 1007711) (lf 1062958370959122502) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1089541) (lf 3522845) (lf 6789149493632830849036) (lf 1089541)) (node (lf 1269903) (lf 11677319203) (lf 1269903) (lf 1269903)) (node (lf 99740291179273090748661770) (lf 9297942725255005323292) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135039063399416036) (lf 14362001484) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 24740152582155) (lf 3260743) (lf 93469628776486) (lf 24740152582155)) (node (lf 1053944578863022218) (lf 16644595832) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 103367511432038939215052822) (lf 131948911951912) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727597867061) (lf 909801897895477256) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161436819) (lf 3309941) (lf 134155183489116) (lf 14161436819)) (node (lf 135801968320663) (lf 1134986279256490000) (lf 135801968320663) (lf 135801968320663)) (node (lf 12839492372788972978204) (lf 138546787024940) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 9187586568371679461560) (lf 14496292952) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6789122479188201341064) (lf 1080971123154092056) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564859) (lf 819738698689445912) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 963875879145439284) (lf 15638241477) (lf 15638241477)) (node (lf 2023615) (lf 1099000918718709842) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4764803079) (lf 3244331) (lf 7748515293456293724172) (lf 4764803079)) (node (lf 6509830161) (lf 123156241842228) (lf 6509830161) (lf 6509830161)) (node (lf 59929625468997) (lf 7896134290838605381660) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194287) (lf 117661569302606) (lf 16175194287) (lf 16175194287))) (node (node (lf 85771571798148) (lf 3293523) (lf 118758665027626) (lf 85771571798148)) (node (lf 16040452239) (lf 1135030264486920288) (lf 16040452239) (lf 16040452239)) (node (lf 1549304248956297302) (lf 1080966172666970152) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 7986896983) (lf 1004410478438940684) (lf 7986896983) (lf 7986896983))) (node (node (lf 3691192343) (lf 3506557) (lf 8560118005998136262698) (lf 3691192343)) (node (lf 66524279136281) (lf 123154966773776) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 123151745384492) (lf 1843423) (lf 1843423)) (node (lf 16846119099) (lf 1044928579018416170) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 963877533110681628) (lf 14698111123) (lf 14698111123)) (node (lf 1614019) (lf 9297978751853001097240) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 16107044916) (lf 16040911015) (lf 16040911015)) (node (lf 17249050865) (lf 8559919828922833928200) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 22541666164743) (lf 3375413) (lf 8560262104693537964044) (lf 22541666164743)) (node (lf 1400995) (lf 1008908582051905594) (lf 1400995) (lf 1400995)) (node (lf 8781650092016033906830) (lf 9298239962830412316700) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194349) (lf 123159932829786) (lf 16175194349) (lf 16175194349))) (node (node (lf 1187857) (lf 3318163) (lf 115461069619256) (lf 1187857)) (node (lf 32439284441139) (lf 7600761199080276983824) (lf 32439284441139) (lf 32439284441139)) (node (lf 1794139) (lf 136347495530536) (lf 1794139) (lf 1794139)) (node (lf 66528440295513) (lf 747678908379611156) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 48929945346069) (lf 878301992559493136) (lf 7453376426261984362564) (lf 48929945346069)) (node (lf 136352328261814) (lf 83565836828696) (lf 136352328261814) (lf 136352328261814)) (node (lf 843877) (lf 1008926169741606956) (lf 843877) (lf 843877)) (node (lf 141304224719085) (lf 1004418178778546244) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361557) (lf 123158389325864) (lf 10537361557) (lf 10537361557)) (node (lf 12027736546106338197510) (lf 9150512885654113337368) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016101) (lf 1116992771199696950) (lf 16712016101) (lf 16712016101)) (node (lf 3482023) (lf 134149546344456) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 93467883945996) (lf 1335429)) (node (lf 221199) (lf 119857706909740) (lf 221199) (lf 221199)) (node (lf 1777801) (lf 864776894657396764) (lf 1777801) (lf 1777801)) (node (lf 68727060930667) (lf 123158187999296) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9597722763) (lf 3506497) (lf 6789149498030877360148) (lf 9597722763)) (node (lf 1333122668064743432) (lf 13826023502) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 133605361377491) (lf 1008901980485435432) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 9298276037806919712880) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422724115) (lf 3309933) (lf 127556905664586) (lf 3422724115)) (node (lf 31339772796967) (lf 1008885487811002384) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 1135043453861691432) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303956283609) (lf 14966669354) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 119307280507017) (lf 878301993096364056) (lf 9003002010946742485066) (lf 119307280507017)) (node (lf 16980123805) (lf 10200907800) (lf 16980123805) (lf 16980123805)) (node (lf 1990819) (lf 864791188308672564) (lf 1990819) (lf 1990819)) (node (lf 909375) (lf 1004421477716131914) (lf 909375) (lf 909375)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 7748434228663000907788) (lf 1409392645)) (node (lf 1564823) (lf 963877534318641198) (lf 1564823) (lf 1564823)) (node (lf 120410416439435) (lf 1134992876326256668) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554573168868) (lf 16643981388) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 42334217707533) (lf 3244363) (lf 108862791794726) (lf 42334217707533)) (node (lf 164933992292394) (lf 1008923977362178134) (lf 164933992292394) (lf 164933992292394)) (node (lf 135804116164759) (lf 927841584031383592) (lf 135804116164759) (lf 135804116164759)) (node (lf 13724936103172250566708) (lf 972852292678778888) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10182728842672787832836) (lf 3424633) (lf 6789167522324991524902) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 102264245534736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766813) (lf 1008906378532012076) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615731) (lf 15570108511) (lf 8389615731) (lf 8389615731))) (node (node (lf 7969822190145161576584) (lf 107212853018652) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1441187619047669792) (lf 963853888912785432) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1099008067021611204) (lf 622644) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 2105473) (lf 1062972122102333528) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4765048839) (lf 3457325) (lf 8707745985290935238668) (lf 4765048839)) (node (lf 12953329821) (lf 107214598144054) (lf 12953329821) (lf 12953329821)) (node (lf 12249052438445024641036) (lf 9298086840443081441308) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040911023) (lf 136353267253326) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 3211609) (lf 101167015591986) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 684626310882066448) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549304248956297240) (lf 927847081589604392) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16712130803) (lf 945832893937762316) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 3408255) (lf 7453367412465659838520) (lf 5838921751)) (node (lf 31339638497305) (lf 8265105194513416765456) (lf 31339638497305) (lf 31339638497305)) (node (lf 1843297) (lf 13825065004) (lf 1843297) (lf 1843297)) (node (lf 70926889558109) (lf 1062947375842844722) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 8043618171440365453450) (lf 1080971123422527516) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 105563317338136) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 1008923970718318644) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249018081) (lf 8707529810309797806088) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9739988966106397196292) (lf 3408183) (lf 8707854071681992327180) (lf 9739988966106397196292)) (node (lf 88859811084653856798556166) (lf 107215269232704) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16175079631) (lf 100059182366760) (lf 16175079631) (lf 16175079631)) (node (lf 1974511) (lf 131956428636256) (lf 1974511) (lf 1974511))) (node (node (lf 10035172900632860393480) (lf 3473761) (lf 129754720993336) (lf 10035172900632860393480)) (node (lf 92487031319405306755432466) (lf 9150287701274697891856) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510733439179) (lf 1080977167783411752) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528306077753) (lf 1004410478975811604) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31337759285257) (lf 9663963152) (lf 8117477227315245695044) (lf 31337759285257)) (node (lf 136352328261784) (lf 837753097467265048) (lf 136352328261784) (lf 136352328261784)) (node (lf 942183) (lf 1117024657037197356) (lf 942183) (lf 942183)) (node (lf 17249050845) (lf 1004423676336767044) (lf 17249050845) (lf 17249050845))) (node (node (lf 88521223348365) (lf 107214061027372) (lf 88521223348365) (lf 88521223348365)) (node (lf 15503909063) (lf 131951596797976) (lf 15503909063) (lf 15503909063)) (node (lf 7315742795) (lf 136351656640566) (lf 7315742795) (lf 7315742795)) (node (lf 3227913) (lf 8707691939896383438856) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335431) (lf 3408153) (lf 108861046964236) (lf 1335431)) (node (lf 778255) (lf 131952334995500) (lf 778255) (lf 778255)) (node (lf 1663051) (lf 1008892084880736284) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 8265105220901695832128) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476787339) (lf 3195205) (lf 8117396136133673811988) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 1080977173353726030) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1089990970752647314) (lf 102258474123304) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315731) (lf 666607518017028104) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 3441009) (lf 127557442535506) (lf 10134659219)) (node (lf 101717107957927) (lf 819734300642934800) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057741) (lf 1008901980485435436) (lf 68725987057741) (lf 68725987057741)) (node (lf 136905641107641) (lf 14966784056) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 119307817394325) (lf 107212584878104) (lf 9003074076237361938520) (lf 119307817394325)) (node (lf 138551351525532) (lf 1080947480969183256) (lf 138551351525532) (lf 138551351525532)) (node (lf 7315726437) (lf 1008906378532012084) (lf 7315726437) (lf 7315726437)) (node (lf 2105583) (lf 1062972121162809418) (lf 2105583) (lf 2105583)))) (node (node (node (lf 10000343173) (lf 3260711) (lf 7453313345080875483148) (lf 10000343173)) (node (lf 2214830105) (lf 100066497314868) (lf 2214830105) (lf 2214830105)) (node (lf 1053962173196812426) (lf 105563585773596) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 1117010363385823308) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000834017453136196747268) (lf 3408207) (lf 127554489745446) (lf 81000834017453136196747268)) (node (lf 11142328850567594852390) (lf 1008926176385433690) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798002144061571222) (lf 1080963973643681832) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135043461982863588) (lf 1062924286098661384) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 86321931657349) (lf 3539321) (lf 8117450189224807006246) (lf 86321931657349)) (node (lf 31339772813353) (lf 9150449830861283524624) (lf 31339772813353) (lf 31339772813353)) (node (lf 1135030266232520860) (lf 102259682132012) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599027) (lf 16375513183) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107144219) (lf 89620667072540) (lf 6107144219) (lf 6107144219)) (node (lf 1581241) (lf 1134990677303001112) (lf 1581241) (lf 1581241)) (node (lf 7449927751) (lf 131948912148532) (lf 7449927751) (lf 7449927751)) (node (lf 8658067521) (lf 1062977062656868447) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208351879) (lf 3408175) (lf 7748542315054057996300) (lf 11208351879)) (node (lf 15100813465) (lf 981884785264377910) (lf 15100813465) (lf 15100813465)) (node (lf 43435743043599) (lf 131951865233436) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856946281) (lf 8265123242996786741326) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745239183) (lf 3440987) (lf 118759201898546) (lf 11745239183)) (node (lf 16174817425) (lf 7084234350616960499728) (lf 16174817425) (lf 16174817425)) (node (lf 16711885015) (lf 1116998268757737512) (lf 16711885015) (lf 16711885015)) (node (lf 16577880279) (lf 990868890211549196) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429659287) (lf 734172510832263184) (lf 9002893914660080746552) (lf 14429659287)) (node (lf 66524816023593) (lf 9298239956233342550032) (lf 66524816023593) (lf 66524816023593)) (node (lf 106390194929471084095537184) (lf 14362001452) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 14020102025499227619420) (lf 1004421476508172344) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 51129237020685) (lf 13086654504) (lf 51129237020685) (lf 51129237020685)) (node (lf 1459221259480481796) (lf 927825091357147160) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282160193960349040680) (lf 1135039055815114804) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 17248821441) (lf 101164197019656) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9740061028098951421956) (lf 3522871) (lf 9003074034455920082956) (lf 9740061028098951421956)) (node (lf 819750800901554310) (lf 1080969474624847936) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1843345) (lf 113254932512808) (lf 1843345) (lf 1843345)) (node (lf 17248952557) (lf 138554572243056) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224996691971768328) (lf 3162467) (lf 115461874925636) (lf 1224996691971768328)) (node (lf 1089973376620322978) (lf 819734300642836496) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003407855819) (lf 14630469672) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955258445950943288) (lf 1004413777510744084) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 48930482233353) (lf 1008895936393117712) (lf 8117540277710028996676) (lf 48930482233353)) (node (lf 11585104751532957909018) (lf 10200875032) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925349) (lf 100067235512366) (lf 1925349) (lf 1925349)) (node (lf 16980484317) (lf 1099000917779185732) (lf 16980484317) (lf 16980484317))) (node (node (lf 121506840682637) (lf 105564055535660) (lf 121506840682637) (lf 121506840682637)) (node (lf 14564253893) (lf 8265105198911463276568) (lf 14564253893) (lf 14564253893)) (node (lf 7181262891) (lf 9298276005921082507318) (lf 7181262891) (lf 7181262891)) (node (lf 3457291) (lf 8707773004689676255240) (lf 3457291) (lf 3457291)))))))
set_option maxRecDepth 524288 in
private def p37151 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x166a975c3b102ba0cc2974c8f5126f24e449b52e780ba00fc04452e5858a0aaa971c2cd0cea0b8a970c44508a6419a96fc79d0f4a1e0296ec3c7007604e494283de893b1a8c24e52db8aa61b8c1fb84c0a5b3154c8dd92b70dc6130224ec12f09394b5e6828bf900ea2d4a916c7cf245a4acc2cd52d5883a11941fd52d38a8e1f2c2af92390fe14b461e986110b354b3e2c5802105094b362a784e704be1f442b652cb808a0f92964c223045a06ba963c4e704be15b2962c5f9011a15ec14f890910a3223442852c3824a127a960c0190042022295fd2b3256d4af601f81432577007404452b98aa6153c27652b780ba0a1295ac5510aa61262959c5d30b9e1ed217ac26b05e94ac612981aea55f0f54092849ca45b1f3c91652ad87aa1272955c5bb009e4aa62f092a780f64a9648787fb91de1fea951c25b036d4a864cf835d14ed4a7e13685cb05014a7606a82c2a537184405382aea0af1ee4357875ea0a7168c2f0504d8cae194c2cd446b883a11ac1fd47e385661f8a808d011030205e48055011a08205dc8084da39b464134829844520ed41366d1904d0886415a8dbc5a307bd41362248da29b67119c2204da3a0ca418c227904c977b46dc5de8db31b2e0d846d14db3868e0d3c6d94bbda36e2ef45d7834917614a663d2879b0e614a5e3dd875ea52b057c25f5293875e1a5434c838ea30b112c2239184a52300e41f0528f844608b40d842a184d2024c15043e18b4e0f823f1c4530b4e17e41e38269011a00e43f148a591de2292946c223045a06da40cc8ef10311a0e34186750f694a2e138815b024e0a142c48300a51316c43bd86bea50f1df43605285914e206e446881aa507161c2c48750a37717548dd52818c820eac06a82c0a4ff251c4a4891c877b1ef41d28251077949f6320861d0cd149ee3df83baa4f3151c3e38560a4ef1a3408b813905ea21a44095275a4a21f343da527387a215542a983faa4e306040bc909aa4df1c4439187b4a4db05e409c526b85ae0284075843c90d325044344d759aea187430f8e469aeb353c30d8d74a4d343a414490b48373441c2d29108836b06d411281b8a4cf04bc250431b87520c6a1eec03507ba01dc932c7f5113d498e2648be0a34b0e948d25261806a0f7292fc3d100c203ac1fd428384da019c1668282a4bb027421d525b8396071c21d5241874a1f1c91b9241111e21764aa885ca4b323cc92bc9491051495612e925382be06da928c7410e7e166a067c6090cb5032e0658013019d493e1368282a49b027421e51bb84da46ea925c60d087a10e401287470b3549262d6871d0be5491e10b80faa48b06fc27a52438c8219aa920c64104ea0b0a91fc09d087d48f62d586050c6148ee2a38251234a158491cc89711f323ec47c523787520d148d25235808647ac016523382ba09741b281b6a4631cf40e1837ea45f0ebc3a6922d8c921ed2915c551075e1d3c3da52298d4604bc18052278d26166c36c86c2a44b0c2c08b813aa4470d741a58de2a443170c02b83f08feb250c3fa521f8086080c0a4521d821e032290dc5d908394866033841c8e671d143da472f8e661e7439752178f9e1e0290ac75908aa18a2909c8a911394846340920f8efe18ca902c03d240948361e383e0a41717e41598624a413094c0d95207818a07b40fb823ca40b0424064520387ba18a4900c8a1122724c4489484d84a609741cc47e98fd224b435a47e3854221343f1889d07c147fe3738169066922d645a894111390f661e383d8a3fb066c0c7823ca3f716a401d83e0a3f31a843a78302a3ef1b9c0b484bea3eb1d7c07e89471292202240bc919102d47ce38487150f6947c60a886cb03161c148f6c82511f624f20a5c7430a1505160a5801502891c861378fda8e1f1c3c39087b48c570f4c8f646278b960c9403182848ae318ac2b88626a3df47bc0ce8140a3df47ac11e8191028147b630880a70879210e2cd865b0d2a1ed2003c007000a210a8f5c121023e08f28f4c4b90dd1477e2f0883ba3be20ea8f3c5550cb211ba8d9c2712365210e34682f48fdb1fb442151e5908222c647788b0a3c7250445a48a98fc622a28f0c8a923bf250448548bb924622ea8eec9411099476e0118148a3b30efc1bb490d82be08f2466c7e911991f9e3f3890c90d71fa443548ab8fce22aa465c8b71262232a8ebc3cf07c947561fe910ca3a718a48e8c8b51282244241ec9431079473e1e785b507c947360918148a397250441d484f9262213a8e4c5bd0bc1471e0928148a38b092c2a380750ac2470e07f91c191ee2036491880c8c6f058c0b3802c8c6718dc2bf8632a37f056c0ac802ca37b1d0c0e5850aa377019c14247f1874a0ef23f7c6410f8e152406a824f0ac223c447b87f10fde236c406892109ea03ec2268668a373048c18046c7816603d2360c6c70b021b026f4ccdf06aa0cf41a88cc099bf46e46f4833f19bd46e61a18359196546de8db91b906b60d0c5e051b9a36e37a41a08bdca36f0d5419e835317990b4613682d1055146d65a98b4f098e2d328d9c1230d320c028d8d1b122b2111c8b051b1889611448ab4e3f97ce39142648e3ea35f094c0ae81b6a35b46b48b1845322ad46b6226844722b946ae02f8063047946a6021814887b70f1c1ed51a7a34e46a40189006a3533f4c8d3c033006e3f0a8d2c2510775) (ReplayFast.packedGroup 6 0x23dc48c892126e14dd623f82eaa6e71f243f853718ec21e34334536f901e225a9b6c7cb0fe14dae97d9369a4b2079a9b3c8f910c94cbe3e5932ea6cb06d49b1c15d06dd4d8606b8460a6bf18fc9a9866aa6bb2484335535b837a079a9acc1e724b215829abc899124d4d5605c861f05714d4e9a48562a6a3209444b534f842e0e029a6c63f0cd54d2e2b0934991f224929a3c8bd100d4d1632382c2a687172c95b484b9096249a9a0c0fd102219aa99fc80d10554cf646688a2a67749fc3b05339846a06da99bc761266b24644795333a5f64cc68e080fca65f1fc444b932d91f21582428c8a5106920de4288836a6571fac478532980ea02cc07f51c3849e02dc8e1856080b7016402d823ca637216c4a852e58b5617ca923d24703cd4b668e192faa5ab088448252c581f64afe33488119022249a94ec03d018a4a4600d8088a51716a4986527d87ea130293dc0d701f949de4908668a4db222c47e526b825e1a8c18152618022492e00e8148a48b1d7c2d28760a45b09b491642d587660b52903c043240d48ee1e992d4a46f09a49624db387a636ca901c3c724051fbe28987eea44b09b498d521584da4b628f8c26d257d46de135927687bb0f1c1ee518587a649aa4adc4cb23e12566019926c92af1eec93e49558b4a48524a9c3a5247525262269184928f114c9484943806a46da4a0c26d25c924e61d5929c92630574945492d874a49ea1f0c3c707c1248e1e3926091f7152492248ef8f9648da471c3d32495226e01d922485830eac160429f84d20a7a219c3cb086515862a3856087d70f241f543f187920fc218ec3a9063909e6133827884ef099c13b42c387560b0a15ec3ab057910be1e5842e86330ea418c437d874e0df215fc3ab057d0bde13582f685e709ac17943bb874a0eea1dcc3a507710ede1d283b689230f3424843ed87920fb21f7c3c907dd0fce1e483f2891b0f342464495879a1252247c3cd091d13d62a484f488c3153423047ff91361ffa44cc89b1131222e44d888a90ff226c43f48679136219a42dc89b10b5212e44d884a9023226c408422191f60882416c8fb1059230e47d88c2911b23ec471480f91f6203a412c8fb1049003e446800e900b223440247fd911a1ff2436c88d10d9233e47788ce812b248c04a492192462482460c9231181218e491886290af248c42b484992462122438c93910e124664a4894691bb252446e48839292220a42ac94910a9240e4aa89028fd725543f548db92aa236a468c95511a122f64aa88bc91032554440487592aa21d2484c919125923ae48c88ea91b3246446c48e9926223a245bc931116d200e498880291af250c46b4839928220e23f0c9410fc1231e4a088c68f33256c3cc490792ae1e62482c9590f31240e4a987988af724142bd4901920615ea47fc9010af520e647f857a906f24242bd4835920e15ea110c837044120c641a82208fff20e411047eb9062088204ac7ff0129003e3f5800e8fcb1f9400747e18fc2003a414c2450a8e15844798949105206f40f289470e761d7c478895511020c2c1bf532788ca1102992c04723ad0dee1d3837a86ff0e9c1bf4381874e0e02279c54909e512b62a584ac895f152c25744638a9a118a216c3cb085910c61e5843088570f2c2154493879a124a2afc5470abd156e2a3855a8abb151c2ae530784de4c1a1f2c3cf07c94bf62a892fca5e70944979414b8aa2052a963c54f258d4ade13692b6a5970f3c96552958aa64a52968c26f25a14b0e1ea92c2a5f7093c93c51a58f964692150c5ff0541496e1e9925aa4bb0f4c92e52678d46499a91fc3d3247d47ee1e391faa3f309c48fc5231874e48c2926c3d3249948861e49220a37b14dc8de42d787660b5a237c55508dd0aa613782a8855b09bc15642ab84de0aaa283c5510a0d11061e9844088770f4c21d443987a610e28dcc27123710cce1d88332866f0ec419b433987620ce224cc3d509310e3e1d7838e850b09b4142428184da0a02143c26d050d0abe13782ae85a3027c16842fd84e20bf2180c271060112861ea84a089370f5424d427f84da09fa261c553098513062a984c0897f154c25f433187620cc219ac3b106690c16138830485ff09c417f430384e20c0a158c26f05610fee1e883fa887b0f4c21e443f87a610fa24fc3d5093d12ee2a984ba897b154c25e456d8a9e15b2287c5510a1d142e2a8850a8a131544284450d8aa2143297ac3d125f54b3e1b492f4a56b0f5495a529b84de4a6a2ccc599259d47de2a991f6a45309c491451ff876247fa313c26d0c4d4c8e02391cea643081c0a2531f830e4c7647a882192722082363c24101661b1c10b81e0a63746ec14285cb08394c66170848105c50a0e2ea8282906720cc110531783de08f298ac03b07bd4c4e2d685f32623162435f48479272211a96cc15f25b206c2469c8fb11a521e649c8878a61f017c11e530d8d664c2e1ef88a5125d4c2608b92dca60f0b1c04f82aca60b21744225303903224ba980c5d30b961caa1f2c5b307c94bfe12f84e7036d4bf60e9814aa433017490c42d58f6a0b5411e52fb80ce17541fd52f981ce038c01643df878e0f7a97bc58b0042493a97ac3b10dba057419a52f38a8e1f2c2af449d87aa1272978c24511fa0794417c89b105d4b4e12892d2a5df096c0d745638a8e158a976c64b0c92)) (q (ReplayFast.packedGroup 6 0x3272a79c04f00f553c637b8dd08d7f163c35f54ef802200740a354ed809e05dc03d54eb811a02f2a08d4110bc14f2e2fc883890fb4f2c43e54e98efa1af2981d30312b1539e46688ae8fcb22ac3f254e58be21ca2a71c58700360a1aa70c605247d537e00d80c6a9bb060403d54db88ca18aaa6cc4a51cd5535e2dd83eaa9ab13dc91f54d3812617fc21854d1811e02faa67c67b0c65533610581df18b9532e2b28542a993114c90654c78b6a4b2a412c825030d53161d783b32975530e1d983ad021e0b82a60c69905fd52fe04680bea97b08148d454bb81360aa2a5cc5bb296f013c1f854b58b76414aa59c691023a1242a58c125028d52be1d983ad263152b608882e08b5f16bc99254ab994e0d146d654a98d2e4b0aa53d4a7068a0d2c5d854a796e60d1c65054a587620ecca51c05d04fd12b626584aca9430e9c39d8902a93f055c36a82ef067a0c6c4968875111d52763e49395849a4e529e9c6a127a5526e36682ef06860c62a4cc73b0ec1525e05a824103cd50762ec941d08395256303862ca7ab03649ea457b919a15eaa49c15f036150ce12780d72866158aa48c24b291f061c41088f50ac552360ea874f0a15522e3eb872ca9131f5ca405487a6de0eeaa42c73b06fd520e3de85150ac1520612c856ca8ff093c9f9547d849e158aa3dc6d502ae0c72a3cc52303cd12b60a886cb0959221643c888492a314944a854779106241aa3acb890c3a2e12a39c5231a0d4cd699a87629d1713342648e8aa8d718fc3345235813609bc91a4d759fee05e48504d71a8d635d46b854718a3a39ea9b4d3690abd51be3c68662a3030d3c8c0546d869e053c366831ca8d735d474986211c85468ea3591690df2468aa35c6f50dfa45b2a34c4cb1ccd519e94d826f0a1e028c0e782af0b2200b29a6c5db2699519630e8762a8c705a426153af84964ebaa30c7392705517e125818aa32b1b2c3805181829e51628bbcda3129245dc2299194825b04b4094823ca0e3464c83884472301517630f861b1af1516e28f852118c551663e1824b099a4ebaa2bc3af039208f2a11c15728454e4614d9390a8ab07e48f55453808e051aa06d40d2419506630382aca6db09449b653c38e7a506293bc5250c361eec12293c324ee4e0a9f2c90327c9491e120880f105a491aa27c0b5289d514606b944f848251369e191c101f54f9e9f380fa82df093c2a380fd100e20343f588f702de158aa25c03d01894cae2a384c902a24cac2b15439a872073c17e5449809a09e2a1cd22928720bfaa23c60f055d511610a8380a88704d411f81e4a88309149e1543f8e721d82a1ec82510f9312e6258c690a4a3912625c5230a3e312a8fcc30323f21a8c285543b8f4a1b8437392af0a1550e6350850aa86f1e948fc8334a86b0584198543388c250c646088f6a85f0cc43708302a4630bbc918542da66a4a5aa15c12305f950a60b484c0a84f057c260487f90fe1e629c1c7bd270550961ea83d30a11506614d928128320e02a11c6d50635508600e8140a83f1eec120861d01664b12462c7ff11894eb69d68182a83b01ac07e541b905e079a444c82d11115066441885e92a306f439d895103cd505e0d28144a69f18749a7527791ee1e3493b5415851e19aa414c5231051504e0af927ca8231f9c47f540f900a229aa06c5e128171f9c44f43e5808a0f92a04c03f00b600b2a03c05b0111501699a855ea807208444983baa80305740d953ff8afe163c36153c9a79211829fec5ad0d854fee8e093c6a7f3237447953f7848e01d407e53f58fe2079c4168896a7e7035c07d53f191a223c42b153ef838a071c01653ed829e062a9f5c697255d4fa611e832905ad4f9e4068830917f237445f53e5923619a29f1c18b27c34eb407e531d8ac64c740c653df8b6a1b0a9e7c64101aa23c447b885d101a248494093cf01f51fbe0e1873d0fdd4f763df93b6a7b722f423053d98dbe1ed29ebc42127ab191c23053d38d3a1ed29e8c64705814f3e1598668a79b225c9e5c8f90ac54f269a380faa78f035407d53c58f560b5a9e1c5230f7a15829e0c8f712422034478885d01aa19049218939051a03f29dfc1bd0e760e029dec607055524362a9890ca7771efc3f887612773246444853b7849a02dc9ca53b5827e04f401653b389ba494a997c251265d4ec69a98668a75f158c98e818aa75b208440553ab842e4e529d4d1c10ac54e9e42e8806a74b08d40d753a38e7a108427a53a184be15b29cfc0d908c54e762918910a737090c291932ea6d71d3c2874911848a02cc97d936b11ee085c40680fa8c8b1cec0de83a70a461ef4122854711e223cc440925712320e041bf81e503ce1d843af9245011a17e43468117016a189448891dd10d220e414f82f50da61914481539982ba0cd29b0c63f26c14e5e02180c6a72b1fc49b780faa7274d5c3344833a4ae20ca4a8c761105f20bc4a8539183861cf41c0533f83ce4cfc07d538f838613d29b1c207036a4d8c0d8538d844e08d40d8538b82ba0cda9c4c5cb270f017492753858f7a147c3109383a66e15829c0c5cb249d4dfe9b787f0a6fb05440c5537b8f7e1fc207ad33f01e94de60e5850ca6ef18fc23053718e7213d29b5c24526d54d3e3dd937125f5255e39d89570c820a6c48d885d11024d3c160466d83aa1d3c28646678cda1e1c333537191e6) (q (ReplayFast.packedGroup 6 0x228c48488a7100a15d426287a10a9e1eb42a880f3261a1ac42f0875703ba1174395833b17e639bc187824b104a21ca22ec54f0aa23a3c602852306ae4ebc03a80ba83bb13ac73940f3898a3ce437b80f30237069478f40f39e721bc437b86ed0dd615e4aec8f191d323c7c75280f3051a0dcc18f8f1481e717ec2a285fd120a234c47c84f10896023c2a785510aaa1234249800b02aa046c25780f30ac6117472f40f383ba03ccae780ba8f333cd42448f390f421eb439487991ed63dfc7b986f510ce13c4abd8f6e90cf154473947998f5a12243d087291e6a3ce43cc88670dea3cc2433c0390b4656b444f87e72b6a3d523cccf390f3216f42dd957e8f333ce47dc80390b4656b444e91e31f423e2c44f87e7114e1ff445483c70f5a1e8439485530aa23d5437d86ef0dfa3d94aed8fad0b121e641ea926707ce3d64135883910ce3d14ac2841c98070444973486787ce153c2a892211116131c26584271806068420e47999d36472c79c85452afe3e4413388390bfe17ec2fe879910ce49cc202804b1d820a342ef8079250209daaedcfb90a9e154c2a88faf9f5e13c473784c71cc956d601c85a30a9e15442bb85bd0b7655fcad68e731cf2228c28a95b4aaff154c2aa8f4525ea3e427aacf551f4255ec2a88faf09e239ca7d6c5530aa256027c5c5530aa215e434495092b023eba7aac0390b46153c2a895ad114624247c58e731cf2145428b86b11d023184344868d0d160e54aea8f549f17168c2a98551024a1284344858f0b021ac43a987590b463cf4abf85dc9eef03bc32e84849e17104475d44899e723c2c9918f291f5a3ddc22380391e72168c95a8fa7011e0f2c2a985510aaa38bc7188e2715064834244848b084e22743f0883900960fa47c554bfa3c622749064fad9e521ea4af185a32a9e112c95a94bf2bb63eb2af1d2b50f52553c7b755e1835a4ae2aefc039017e2014453920cabbb4d2433455db8a9e15447188e330a2a1dec71c55bf858a0a1a785ceff1e164ad4adf8f02abb313c4a8e55d78fce1772a5fc4550072483444e91e3297d3e2e2dc92731f1557560918302a97f17dca848f2ca81f52fca0783e0aba715442aa925caba322a44638491091e15dc21083eaab9f1fdc03c55cd8a9e154c17b55cb8a9e1544a34c77d0a75239666c83471971237e3a9853a9117015c2e183ee8d1f4ba438244f3856652fa17bc4cd28d10146346881b0b520f1c185889b022e1ad4359823f037e1a3c17b82f50a3a13cc0a788df11ca21e444587ff28da01449df495b86c6256aae4ce33265e38223f4c7e9114553ee2be94faab8f1de4add55c58b664c92ae1c447241957061df83a2ab7f1ea4aa749558566255248bc917114a251aadec5510aaa029c3088440a5ab048c253c6990605117e2a785510a79117625484a708be117496a55bb8a9e154429d55b98aa2155421d8439002615fc8eb55b78f0e1582adac9090d6156ce1c1839aab53153c2a895a8ab63154c2a89578ab5f0e0c1cc55ad88a24832ad5c123028d56a65f98bf50a2e2d8a9e8c0d927a1569e2a78551040e56963be853eab47081c29e55a18a2638baacfc2452b1e1582aced285026d566e268959991ae227aacbc5530aaa393aacac5531c5d200e2108e2e8fef200c3fb55938f9218fc126935da6ba0eeaac8c7c725f6563e9a4866aa8ef1cf4a3b9230ab1b01341ee558b877e0baaac4c7c907714d769ae8894ab0f55ec76c558580ba00fc0d0958382220222ac0c125094155fe32e862eaafb0c7c1b64dd78996375aabdc5530aa255ea95ac697256955ee092849aaaf30f5493355778aa21554abac605087155ce2a785510efe14eaab8c7bd0ec555be3e8853929014eae29293aaaadb021c17553ab816a09043dd93ab27e955ae631851518b555a62b783de800f16a4494892f10d2229400383de8d1f1a3c39d82f6aacf4ba438055658faa1cc2399c7cf0e65558ea0585deaac31bf414585e0aabf04b4956555d80ae09daa84c08f08965422aadcfdd06163f4aaacc3030b1e0abaaabc00b07e15556a73848caaa70efc1cd554f890e1444aa755518e86141aaa7c50709e2112c718554d89e238c2aa5c6070c6955263038630aa8f11f42a155458d0218c2aa1c605087955065f084cd1c6554fe358861b0bb954f637a85dcaa7705b427640bd811e113405e41ab8356066411e55398a76150ca9bc1cb0a1d54d61c18302aa5b023c2fb952caa6716ec02783eeaa630c7c14254498b7a5122a97c5bb0bc154b6226842eaa570c7c18054638dce518aa94c01b0879474e04785f7089a474c217550d808654340a455278d2e13dc961552580460322a91c71f250d548612193f4aa3f043c065551d823a1a44249551b8b621b12a8cc17900f524fe44c893e922b242448a55178f8a1c0449f8899077502463e283ba80a3099c0488051001d20c602188308d7f15fc35f48318406471a04ac09510611fb63f688a6aa2b006c0645513802a544601180c6aa1f186c962550d8046043c063550b87660eb417449558bf22552a84c4f10861541e0bd8138aa0b16ec2ef524181b24902a81c6972559540693283dea9ff00d41ef926500f153f61f884a3255920de4588834854317fc41b82a0a9f7161c31a54e38556538c15454f98d020b8aa7bc5b10d7a53d62c7862ca3db47b40c354a7a94e) (ReplayFast.packedGroup 6 0xbd204ac7c304964fc4256405586163c62029c5fd079208ac11985510aaa176404a92b500aa014c76e8fa501e600dc09995cb04163ecc0ef86ef0af63e5cade843b2aee3d340458fb704d20acc22a80bf188e310418788008af713c42258c4680a74ad42bd80532b963e9a029c57b0bfa015402980950c46129411c8553045608ccae593231dda082c40d86fb082206c475d817916c9206e77682390aa608ac20881b11d7605e45f146fb9dc200dc05a8f0b009e05e41f88f5900ed15ee2fe805500a6153c2a9822b04661544288857b094a4c8c10586ef0df638f428d8e828df7154c2a88b328ddf153c2a98551188a31942898c668af7144402a8053256a025411582330bb23b640798133041610440998239045606c475a81792b510156a638053812a3cc42ec805301e63b1402a85d900a63bb4abd85fd1eaa3c8c2d186232ba60f2478c8f2d1e7a3ca413584a50d2204742fb857a82eb1294a59405580a63bb478a91b3063e3c7c2fe85d9012a014c776957b1e2a46cc18f8f310f5a1e8439885530dfa5364796405380a60254798405382ea486c0358f23012a17f42d1803b07be228c46c88a710362274454811100a612942a24053826617f431185530aa20fc426984d10016015402986fb0dde1bf409b824511a62cce29085171c75234e11c85530456254c2b088f511ee21e4406831d01fa2b8c5998b3b10070d940d944a199fa131c68041759e2a486c2a9855102da05d434b84a1002a234a0bacf23012a168c01d83df113e1f9c0ba880302da188c2ee85df0dd60d8c8ec8f5e90071974401921a82eb486c79185a300760f7c44f87e70c4605d426585dd0cba200e2a78555022212120bad2891e4617f42d1803b07be227c3f38175113a22a431183eb07e2014c2d186230a9e154c2a895cd1cca399c2ee87c70c7e158447888bd10061182944d21b1e46168c01d83df114623642a985512b9a4a2426795a11cc94a26288816d02663c542fe854f045608cc26484a5035a533476c521b812a17f41f3921a812b02547c1c40d1e453a6eab58c5c82774a1409d40959f06025474d95b50bb24a240798ec4a51300d42fe85a32a0253b274dcf830a8a02542d185d91d8a03cc01b811907be229c40d8e9b026e0d5c09d4e9b8a9e15440ec95a51d353e0e2a280950b463c7c38f8f831dda00ec08c83df114e206c943928906ee05b474d8136a5130efc78f4e9b9d8a077c79a4e998b6224ce303930c91a323444994095812a151695a8f2c812b025479e85452b8e3cd22a2c55129c212a66eb8f28884f16c4944877b29e906b601e95ba812b568c7c18eed0e3e02ac78a854f0aa606b4a9d85fd0c4600ec2d183df113a22a402783f1095254cc45387fd1036231c08c8f150792151409b80770482035c74c95571e3209ac348951d0fc220e474d8427037e02520d6cea5007a06b4addc05d1ec9568ead18f1f051e56d2ad1c5fd2b4600d4adac4171d49568e2d1862307be229c44f87fd0fce178437592b9082e05b4a798ea4ab0b569c79a557f8696366aa55d4ab1b3555f61c183a0aae700041ef457b8af61242aabc31f2a9f0efc1b75531806653b2a84c3bf2af917f62a985550bf9541e18f836ea797105c0d9530d8ef618ba979c203272d4b9e18694f0a5b30464a83528184060512933c31f06020074a984fb99b9a3ebe2648dc89f5b081429e4fa1a3961fca7c9c1231f23010c0a346238aa615543114f8b8d020b927c1c71f0ae93dde45495569ecb041c0444f598ffa22ca7aac0f31e8b3c447624dd7888655325dbcbb71bae2ee25dbc4c7099a2eda789c31f05fd3c462a785550d023bfe087848488bf081422f475782461d5a77bc24f25b13a6e134859f2795251e180838e922f500c0c340f381e655dc7768f3d01e656f479c8f171d363cd448b95b91e45245e22a85f9056602342cf83c70072245c7a0957b1e5a251c3f1889d114e22841bc88c7100a244c96a80bf0c523c6428e951c9d3756f478b85f90566167cadc8f230072114c74d4ec18c2e177274dd2030ea656ea747c7590d61245e1e3891712a938fe0118140980b148c73748d380ba560a462c123028121ceaeb889e90cf00fc95d8146904b076429f47998b7a013414682768eaf081c0a4448b807e560a079c48b01e61bc62a785512b451bb630382ae8c4716f42dd85fd9e2a4bd479345fb84a21f2c1dd923925e5122e0798eff09163bdc01c8f390b46111c90688a11226229c402808f0a9e15442aa853d0a7655cc0ec87531e2202ec2fb8f770c45122eae5848b089a55cc788448b847208ac208840d03623c1c79c87a10a9e154c3d68f130e521bd471f44898efa1b12079c0f31dd911767398e790a2e3182079c4891e6a03cc22e848b081a112c3d087ad0e5238da245cf35091203cc22e957b081a153c2a9855109163ebc7dc448b9e721ea437a954f1f49117679c8fa10916117437b86f51eba3e5c2bac1a52571122e3d087ad081a1ca222ec45d081a3e5a22ed57b1f26154c1fe94d91f0503ce79a8f2301e63ca479c85a32af63cb42288039297e5422079c0f32af63cb2079c0f31e510fa64628460861f122c1f487e081e712240798f4083bb035c1278155a75203f2079c799082e122479a87991e4615e422880391e72168c906889d118e13c4246849302aa023caec889f0fce)))) (q (q (ReplayFast.packedGroup 6 0xdeab3dc013055959e62668e16acef06fc1105675910a0dea6ddc51f0a2a36eab39c60b055559c609a8c38acdf187430f8dc0acdb09140de961924da0deaa1ed43d28f559ae13a947aa87b50f4a2f56698b12163c32d48dd8a9a4e8c39e88dcacc7053c36691eca45b0d4c6e847b38f661e9c3d887ab25da48b413782712cc5599e19a833302ca493ab31d6630671584eb098d62920f1ee41228906accb164432d5663845a0e3ab08c6010c5d415e13682710665061e11f855f11ea23cc41092572c22061a483c5230d5e415c2af48dd91ba241ab30c5c50be5319630086308cab195463240cd8032009c066491786a6245aa3bc7c928ed245e1248916acbf0cf49e6548f829e092c1a0948e922f04d448b565d87aa0f4425d565b84e20f54351859aac27584c5cb498d931a263c2cd4a1d943628742cd565982ba0da495156578616437ab2ad631172d1e1631b84c08e0f1a5c36147038e0e1e14381564f8f7a593ab29c1cb04155946076823cac9f147c2ad564d8d5e341a82bc8f511e624dc48c87010f16415ab25c42107d115ee2bd855cac3f1304b0f84baac93027c15653d7a55a143a45fd3a3117e4f5a98fc24b029e4c7a417c6af1769079641781e4ac8f1abc6535405a80a5262b20c6af2c8157361b095ccac2f02e4b0b56458f7a4ebab21d64306c20d545c6564397220d6c69256418f721334b1fc51f049655c2b1ec5650e5158ee29b9378a3db47b438047638f861884357851f0ec558e63e18562ac6f008c00e80eca63f4c7c2ae563582d20ce2ab8d4052ae107fe29181feac67317c09a8dceac6330a409a8d28a8ef0ea4a3b52f1a5e21582b17c3670e5558b61258247160d58ae3e18d12ac534244b1391328af749642bd56278616438ab12c39306055796af2919890ff0ea436a887f28f5588e09a8c609d77095475d5621a4ae0632ad0c7c12b41587e0b1849eac3b053c9d7561b8a1a141c0e792ac90fb1f0c43e44af8d9612ba43ec24b10f958663e38562a8db1f1c2ad487da8da133443e5617826a0632734c4c91cd1570e02795c32a0958568f5816aac2713346b351ada35a411c81e8445207d57de3aa890291a716142c188d2abeb170c1f943e1888a0f82aaec1d5039a127a8e0c169066d03de8e080f6a333170caae4d6b9ad635b28c4d19920f6111c8c4541b825657da107c7272be908360df941b287d07ae09a818283d357e4286418d83d208340f54189831a083c0c45611842a0792414c7bd1051414e829940b07b1583e000920cac1b08241d1511180c60a12845d11121160c2c86d55ed813257b288cd1072056111c88c560b9c6a187471c485b90b6249aafed5fd1cf958260ea838eab5356a488c9107088644b2033c067249d581e38f8376a4cb499403f55e380c6578ab02c6bb0745580e30e861f19e15806ae39481019557fe2de87991076177aaadd55b1fdd57f65fb84cd1ced559e35795670ac557ee3578e7eabf307540e583a0abef0e1418155f58e3e16daaf9c7c3049613342b154df8022537aaf8c35318f52e665ce84c7173157be1ad8c749ad713342658d6aa103420418590b09adb2e846b984c91ad957b60f980c4abd704d460855e9888a248aa88c0432a21579e90083e0abcb21044589220abc70c9414255db889a11829e6c2512799576602794feabaf00cc7f055cf87120abaae6c2492b9934be697861b1a4d523e09a948eab9b13349e655c78412032a0a0d1eb02814f363e593cd2349570e9528078ab77008c21e55b58dee467aad6cd291ad21abc6b35511840654440a0468f8d1e158aad4d5a92206112487e55a9888a113c88a55a5a4ca248aad1d2e90ac556863318705126e247aac8c9210cc555aeab590fd089a4072ab5c453088a4082ab1c09b0191557e8c5919b088e41faaabc12706013e8601a804d0f323e8403c54f5807a032268acc8919da188468a54ed88ce4932a70c68d25155366ab1920ca99b1fb43cc54a580360ab2a06c5a3281951e695a955e85430f2c150531d84964c72995c24b26554ca61209328a46f0acc91b4db38c1236ca901c5a724053a3e2d28e8ea8c31454a3054658f765192a38c24528f147c6a5291f0a36f0c2c8db518587664612785c5c51e15206e28b881aa897041ca254095898e0252986c5b12619512601c95c2a853168c98a4733875e1cca9fac0392b594fc628b9470a7af03649eb53a383864e8a90dc2b324354ece1469448a6f7090c9bd533584be4eca4a1c3c7128546f62a891bca61f09c4137928987360e8c0e4838ea437023414fc5f9053d3ede2d483de9f6713dc21f4fa7a3d605227d2c6e728513d7e2e285c70f690c6e366831a9eb31584a18846283ff4cd4a20410d8046005408681ff018d3d560e5850a9e9b08b4112820a9e1718042d5859a9dc3018411e42778b7a09da76ed2b3050a056c9874ed9a7a60c0a75dc55501c208f275ac249030d26a613683d10baa49424d3c9a71352166a564c243049a092456a44ad898e12b255dcabb09922b22743c5470a963a1a71dcc3f1b5a04d45eb431385de0c4a632c6510b35311e12287cb27e9254e3e58952988b18743dd86689883035c31f846297c709943ef856c96cb026c1574b3b8f9a1ca2599c63f2b21234e8df81ae903706fc2bd46fb848a0792377c24f290515ee12281e6895b1f0c8ca430f8d1a) (q (ReplayFast.packedGroup 6 0x5db636d872aaa4b0054a9251ab802e00940644287a3560a1abb5c6e30981511e1c59446aed3422418590d8aecf323464586af18e95d969e982feabcb1294af257638b021ba2bb0cab1155e1abc524506b837e525a34fc69f0d361ed2833ce391b6e1abc71b4dd7a0ce41e482c8dd720d55d7e2e58284aebb1a5434987b4aeb71c749435759848202cc0f357578e8a0e3a9a2c0d9268924e6323827512715d5636c86d70b355d4e3c6875ca6a30d749a85751867e406aba7c535258d521e1269486ae9b057412f86dd259e0da40d992d529155d2e36584cb0e095d261b4938aae8f17c4ab25745849a01d4a43d48701f94d4603a945f26a24692257c151099612bab0fc5e92e890fde3a1873f0f4a137c59d86bb2c3e0fdc928547d8f8e51f221bc43708dd5d162f79250ae871f343c057418db60daca13840526695cfe803830b20315cf6012843eae771ae459d573984ea0c7203fc6db098101f603f800100f9503e229940eae6f17443da569d8afe163cb4e564dac9a3412b9ad28f04155cce09f813d07664be411e81c727695a763a0969cae6309b416b572fa5360b5ab96c24d26ad4f169e2833890cb09343f842c38c8e4f5443282c2ae57521c07d572982ba06bab93c69709315c9631f9356a6ff4dfc07f57238c7e4e4ab90cbe305d55c7e2be85870c5d5c762ed8359077e43d2381c35f0e055c6e12080b304195c663068438ae2f180c31756f38bd6179c92856eba7a24f54432c8c310c9014e0298f38a7271f249c983b8ada316ac2c3860324de17caacfc7c72b3d198e210863f0f76186c28c87390cc6249444688c309ea5b3610b8460ac7700cc1ef54498b465122ab3c66f2de553b630a96d09c431f04710539f8c8e4e7a9f4c0351f6d47063a1963a8bab1b9c8e040678baa019a9acc60929d90fa62a683e8a3230ecc9f4446ba6b211aa802d0052ace46447065567868a0d7c6f75191869a378a6b6d6cd2c3135ae892828b21752e666b68d6b17312aeeb759191157638328c8c35f06c62f4a8bfd17f20da111c8c850bd851642f255dc35d17cd2ad617b95671cf126c655a8abb13612ad6b8b89ab09962ad2b8bc4cd098e269ab8acb971ac613246af57139a6a09d468e50c9a03a0acc864484b8c1210e214bc84b052d5c461fa8fa49cd339a473b570f80ba5b72b86c52711d323a4450530b8a36148473746b78b5200ec98586b694ef2a3c2fd8a76a19f433c8935703ae0643dab77c35f18115776b6c96e6999706fc0de8ccaa8db1f1caee946ca6975bbc7f445cf8b9e0a02734ce6917ed19a63e3934b0cd15c2e37e8d04ae1311d432d570796fe34142668d00ae07431c159901aadb33f6cb8196d89f9f350c1a28d329f8b3f3c1458fc4a28b2dec66a8347196940166778cd5069232d27f9d145200a0a2c7f95145851e0a248a24fa19fee44ec8ae8fa122d15c1687b8fed05124302b81c2b32de13f6e7ed8fc2a19f433c1599024ae0333544a98cea9fb70acc7ed56e7adce3fb29abd35726e55bfe9ab83b6adfb337465e83491a1d5bee1288245182d5a46b488c64adf309141258b60ad6b31ec9e68c86a6af4d5cb5a56f78f8e4d2c33252fda5fa550ab7ac28921855bce2d98c64ade340a41469014addf44ac14690bca5df46fc97756ed8b5244cab75cb7b19de0d8466a56e9a22e0a3485c56e7a1820a3489850b7809a013c85b56e582324b72a70c03529c15b8eb708feb1fb20a2c7ef56e1adc20a3c14490beadc342cc14690f4adbf169c2d19130adbb173c92756db8b9e0b34927528b806a4a2a7d0c28d1f411c0e2ed87028af709142bd56d9a1a60a3485756d7a11a05dc87856d5a37e06da932c923006a4992b69c03b25155a9635196a4ada3169c0dc56cf86c22f92b32c4752cc95b363e3958ead470914b5156cb90ba4f42a18d43127a95b262709252ad8f145c7185663869e598ab5dc7c72d755b1630f96b4ad87354c2668b92ad831f1c12593b0ad7f09241b096a08e071f1438183baad7b04b424d56bb8c3e4ec2b5cc29b27a15ade0df85170df55ad63e48668ad674d24333567d8f8e4ec2b3cce1b2cf22f5aad1c2510f96158c91c936caacf39ac2648bf8aa6f1f24332935726e50bde17b967d17e94d661e883cf083907960f28760a4db510493693bea2f31f0cab351778a3e15826d1d5370a7512b63e184c72b4612b2054c22d046a02a48df437f8c12119c21c431b863608541bf493f849e24fa4a4cda322ee252422a845122f124fe05a852126b11c0e49f8702ad6349aca3156af80ae09e2b56c61b29315aae431887a89bb13740d956a984a2158ab53c9190eb503de07b85608d1f1f0c36584c70d1d504e2709412ad4b04bc24f4b3f8a661e02591cb232d4a2cfc1ad8adead4b0d4c1aa8ae696473744591836115b557d602b95f4ac971534b2556a3837a15eaa02c5232809456e8b4904508a6456ab50c7c907755a7e0928142ad3b1b0c3c0569b8b9a0fea852c44721495a6630d9382ad2f1a641804e218f861f14710569581ba01a2131c2630ad95a462be9690ac47588c5fc5693905e2fea3c2d65d0f0911ae23585cd08395a462bf865aad1f1b2c6ce56658b165992b46c60908795a2e04c809704795a26008801301d95a1e30582acad0b0bbca1156838a423392b40c0a3047959fe2709426acfb131c5f848899112) (ReplayFast.packedGroup 6 0x15b4288924690b70afc57082c116c62f84290891090af2f8415f8ae110ae2fdc5cb82c116c6216c5fa861f0a420df42ed8b7e90b7215c5fb82bf15c22e5c1608b63016609045f0861f16fe176c3338925101e03ec06b97e890af11f415f8ae105822d8c5cb80b304822fd442b88f7101a4f1c16d8ba690af1f0c37597e70ac50c66144828d0e090afe5cb82d9057e2e9c14d8bd106322fe41c98bfb176a1b0441783bf17f60c645fc82df17ee2dfc30e85db06b245b48b58761ae3e4b9218cc2d906322fec5cb82bf174e0a6cbf8431986322e5a2afc7bb2d590c6618c886e86f702e431082b886330efc5bf861d0f762ed41608b632fd61d4c15f829907420b645d3837b178a0cfc13a855f0ec250fc3c5873517e657e41c782ed063221dc42a935517c1157e320894d124231121bdc7d905b22e9c320875305820e8430e87bb16c65fac0a282bf05320dec4a7894d11f2248433285d92fc6131423f8bf5048a157a1bdc6dd0c3a1eec5da875313462694a328761287e1a9c39a8bf30e5657e4915838f05f63c2c849830d2edd0afe15f837b17f65fac16c8ba7172e218c3ec83670dba0b7c5fb87bb0c82187442d82b70bb2215c395894d0d4e5192431c37b17f62fe43dc8b9705b22e9c16f8bf716fe190430e85db10b50dee16c837a80ab3bb402a8f4086f70afc3e982c1260a0d9c36e8145176a0b7c5fb839306f6218c443c2a90556008cbed48639e2e420c8639771061a1da486a437b85822d8c1c98bd1037a2ed40a286dd06ce2e9c4d189a52ce6526c86985c52cce420c86382ed061a0dec86a88870caa218c9e88be8a9370e4c5e883670fa60b045b185d92fc613142728bf52106431c183966ca60b2fe416f8bf716fe176c3e08ba70c822e5c42d861f17c1216e15b885b0cc90afe15f886f85be2fda15fd7ed17f61f4c5e283ad29362ed45bf833f2fe65aac36487910daa2fc443797ef04ea0afc982829290df154c4d189a50bb2137c1fb87b50e525cec32a86a70d762fa4188904d10de5b2c5d357f3976a0bbcbf8c39317a15aae5bf8bc5176a0cfcb5597ef85b22e9ab55c64104ea5aac15f549b97f20b045b197ef17a206f45cb8bc505b22e9c5bf949b17695fbebf6839317f55fb6bf68b96afd70b04bf58b62afdb0b7c5fb861d178a2dfc16c8ba704ea190415f885f10aa0adabf5c52517c1220e2d194fe90a709d444142c190a62fdc16d82c117c152962be85890d892476140827f0b0e5292429c39717f60e445cb8bd110a6255c5d34853872e2fec5cb861d0f760b64570885317ea2f8405b82b910aa2474a3597e988e22fa2429d34f0a3e2f821bed6b325f50b065cb8ba7072e2fec3108391077e2f445da873b05360adc429885710ba22044a6838106fa085c17682ef057a0b045e282730f0e0ccc3ae86dd2d262fe2441c73b0536220c10b82190702221418e56818d0218ca996c7c726595116154809f2d01220e14d873b057a218442f88791106511418e56abad560c62bf3c2f7099a1314a208bfb0726584c5e88bb5037a0b6c1df97c5174e2dfca4d8bc4afcb0d7c8d257e386ce5f8636e8730a75b0d5c03a8247026a4eb499457df8c825f763e3958f28f94f3e3e393cf28f95f6e2c3858f0606599ab23d64719615a96b528dd106c6328ab52c35706b633ba4cfd6a528c526764cf899d00590a562ed8294a8070924a0157d9879e5f24bdf570f8f565c3c19b57d797a6378c1a08daaac2b585411e57d58b26161431a56ed8b465bb2be9d60b1a995f4630f86211cfd5176a2e8d770c423a5abe7c5870afe17cabe6c58b0b0617cabe5c58d0b0a17cabe4c5910b0618b2b98c26f2e615f1e8fb91baaf8b3e9403385d4af871b749c557c1a192441abdfc565129159d6124824d15c9526e1778275053659d4a4d57bd988638e42918e3290d3027490242f58b7a0c5c14585e11216472c434827900160bd2bddc4a529715ee608882e4af6f16ac33d862eaea71efc30e9753272555c63de957086370d0c177873b0d5e0c6c4378310863721d4440831aa8df51bc3ae5239a8fa48e4b5057b58db612eabd9c3b30cae1ed29b4c24526d1073e0e981ceaf1f00f4bc757b1814210f2bd7c15f2f5b094c0d857ab826a3732bd4c5b10c595e9e34a86971ea95e9636d84df24f95e6e1e985b12f35073e0e7802cae7b5cf42cd56f3ade61ed2bd1c7430a1d4dae0ea936a8e8f1d1c3a5859aaf2716a4bc957a1802e00a40a14e3f802638fabcfc61b1ef55e762a685471ca5000e2a6854900055e26bc49790af3718142cd54bf807252fcbc145ff8ce21ed2049c54d0a92024c2ff8432af3315342a4854b0a8e3a0c1fa8e5eaf2f161c318577988565de429357958faa1b6c394442d85760b92001c8ad115222dc44e842d00064832bc1c54d0a925e0a293c5490a8e149abc9c3df267a5e462a4854b0d161232bc7c09d0059149e3ac8526af1b22a41f6578b8a96151c0bc84d12efa5e2646388d4af0f2364457442b8a9a15242fb842aa9af15342a594d6af0b23642685783811e10b2bc0c03b07b64cf4bbe577f83be14a2bbec5490a960464247577b885a5de68f188e6aeef013c1f6408181024a8a218c5f708615dd6271807eaee71f5c96342c381b20b0a32ac6b90d761952bb8c3b10dba1ed2bb7c61d21ed256e123807512b5179e2f585e70b35))) (q (ReplayFast.packedGroup 6 0x4d7e36983b53042160c34285910c6217641e783d305d611fc087894915022a3c54982510f964d7a950c4f129a52af62e196ae94af2af41e883cf083a1a14c2390cf004e164415686d3058a1444c25847f2f9a449c52b861f25a62b1a52bc3b514ee279419d834525425f0c52b584b804e164455e9847219e0ab43699849876a0baac23c5830b2218c255ec02700324872535ca6b28c62af2bd1c513117d41961e983d52f452b4612780fa951314ccc1a46d38da60b6453d46d394f62b4436982db139a2a244bd9821004e006429a85392f9203245098ab1150e2ab430e80b720c9611630e861b140d27663e080d70c7e176c9a049c3864e0a124c4c989072e27624c4c59500560e5c4c489c32c4a4b3aab5c2db090929ce1df8fde8da729ec568984512f629cc36980b5140d2a7e0a884c9275d1b4ec108a0b01ae289412082db144218fc3698a0694e70b6c2c185910c5e25ec05981d9004e006406282410a2260841e983d52ad62a7c06b80fb1012495cbac935b037e29cc9b58ac2aad725ec05983cf07a640acab5861d1529611653d8ad105b66114544d82109091ffe54487ff28c6295ac22c1d912f66084013801905b6031c545c5830b2218c45098aad016614cc1208511308a187c5458a81037e035c99f5845950e41961e99065154a610e2108a96b0831874a4c583f92de518c4be583d8bb6567ac18c4e517c55c76ac7855a95a329ecb8e9830959760f456587c715a160f63e087c3158d5c76c0e85950056164416d83bf072e0e441e1875106065c740b285830b2218bc50989e914922ab452d8ab1067e5dbab8ed7cd13d22924556971d155d60c653d802700320314c1849cf9386518c4e7545181665142c1dd7c93031256e3e085db12b560e689790e1061243cac1bc80910aa0ae2c1ac3d307aa5542c19c63f2cf960c6c0c85830b220b6c3184645a88220a4322582f81ae18fca0f582d82be12f2c15c4df2b6f1b6cb2e48b9917222ec45e88f72b6e1182c14c24f0aba609e47b880d28fd609629a981cb047057c27084bcb04319641e883d301d611bac0fc29b274d60760e59424b0370f441e986390c7e11bc54b5819879e0f4c4a48a86b00b160c2c883cf07a6601454353a7a8fe4e9c9e8581187a20f4c06a80d73021605626684c9302a2abc36d8aa0b02f0f441ea814f02a2604ac0ac4c50992597455051e781d6479ac09ca5b28c62a82c08ca9723ce28d2c07c4a724d604ac0a5416586ce1b741d88335066608e40b296db0f695e562f884df2f2950061b49400b01b094ca2b5119aad64462b29c2532ca52db6638836316d9602e00a801303ea075ac04c7b509fe4efac03c4652a850e36afc838d250560163188948b0071daca7d5369837a148405c9368b00347f410557ff848a145c9784c5b8a26148462d53838a4609149c157fd814a1102bfdc51f1a0d5da6bb4910899670d4c1a08cb29eb3180430187b481b303643238f58aca35a2cb2857f98d2e1b12bfbc7cd0e615fa6bf48b84ad875b0c6a757f5825e47dabf9c7cd0d895fc634b849eafdf027c0508612adbf1eac3cf8730a20f5b7c883859f22095fb635c86bb0b355fae89286f7225156d6ada919cafc71f64bf157e99a260d6c65757e784a65ccc0d957db8766038c052823caf8f33ac5bd84cd19dd5e162e886db07f55d262d185bd29b15bce87a86f521f15b2e0b483fa97af0af45eb413b8076114409d920cad6349ac8ff56ad8db61cc2b55c15f0db6138c25f56778992158ab36c5cb2aa958e630f85210cd158d61a68d96aac3093cb1c475b8eb6199693f8664aaab057488842f58d1a0c2417a553f8dce58d2918c25d2e5122161779231110a508aa87c5bd2ac151c60269470a9bb0b149ec549daf8e4bd2a4dd555297151c614494dca8cb4a942f051e5aa6647943cc544f8c1a13ec21f53f98bd65d529ecc0a70c220ab29dfc69f093d4e8ebc288aea6ff0284234843aa6df13ecb8c4ec189fa07c429e400d894a16ec1e486f50d164dbc006800b07e222bc45488ab1212242c47f8ec10d614dbe34585bb0b4a129437a84911192231c3f389292a7d4d562da86c4a62f1a5c982c4f7093d474606b8243074a1534b509593112e59dc8e852458dba5d228e8c8951242225c461880f0f920934a35863f01ae167c23080fb0bee02cc056862923a210c291bc24d01664dfa5fdd36f01f1268eb5891fe91c31f3433996f2918315fc2c786c490df1d4c1cd48638aa64f6242fd3d306091b4e3dd950e857f02e4a90421188421cf40e193a3057e238410888c108c11b4644085230e7606f49df94a129324914a3886d10da648da42dc4b907f503fe8f581470292064c98b40f981f2084407f47ff8752053c3ff4857845208dc0d844f581ae5272160c51308420afe2b093f909e90af615e82bf15c20b045b1885b17ea215c5fb8bfb05b62e9c06a944f17c10af64378b9716fe0e4c5e88863057e2b841608b630166215c5fb82db077e2e9cb7180d5053609cc15e82b510aa217a437cb9716fe0e4c43182bf15c20b045b180b310de022400d805d018a21de80a902905160efc80d486f97a20afc57082c116c62e5c059885717ee004c01e82db174e0aa414d901690c7215c3428bf690b7215c23e8bf690af2e5c42d8bf517c2099415f8ae105822d8c059885717f21f649aa84e510b2) (q (ReplayFast.packedGroup 6 0x4da44ee455b88f20844c1a851107aa46f45448aaf13a626dc3e186630ab623d447b893712421ffc24089d68fff273c33185db0e0a490c1af946088f308441ea91bd08f227323f7c54707a20f5499587fe88f3084483281bb15122abc5548a8712f61f0c49f4211950e084423c8471152d11e63f78aa508f2146c108842108fe0764331802700320f4c06395e912ca159483180b512f511e61088aaf120a14444e68397142611e453d8a970f8a28a4241897b01ae4eda482caa5120a0842514c583004e16441e7801907a618c4a25490587a6273429c8479152e108488a4479804e006423c84770192601239ecaaf07a20f5439e48dd8c7e23723f7c47d04232a9455482110fde1b4c4828a7a9433093cab080b727f5241601383790b220ac400c8a87146a284c14d82df12f6032405b90168fdf59742898a868e7b1b2c3669812858318fc320916f304228a2108c211150e2ab41608a97154a2aa439e854930422b2c1d38aaf0cc6144c2ad88f90fde24143208a348fdf1b2c3668a290fde29aa160c45b0909084623a8a97150e0b04108863f0c8e28ea108cacb04222a92160ca870da611d454b8acb0cc60b041088abf15860944b5d8a1884232aa4289821085831e3431f8ac7158609440e182c0acbb198c96951e1a3c254baaf4c4172b3156de09a96b6ab33198c2c180270b220f3c1e98631240a4142a30c6d31379512e90e8948a79f093c9e741e58c3a0792a12c35706c63742998c24f26614dc633190f0911b230c44684212d9a4dc2559c54b0a922aca54cc9a102a22a62838c663079e0f4cbec9070a0b7035c06a905aa65b0ed48c6c6d3004e164415691718b0616441e783d30c6a0334bdf911ca2df0f441ea8a5928c62a62535c3d107aa60fa51bc3d107aa05440a78a6a94530f441ea8a2928c628da4e7c3d107aa1b2c36689cea23b198c5098965004e512c8674aa1ad4e23ca331c4c5154260b48b884c507a20f5455084bd044a198cb2e879d0ada60b4adb89ac95930b7c4c04aa1a2de2b24331802700322a84966847f08fa031cc1d4aa195522a842638aaf22de27348c685171542198c1e883d52216129488e518d848a46345508ac90cc613141e983d5154a4dacc1a850714da2ac4503836b06d229ec524949f14b5463633195e9306a2a928b7d16f15924634550518f86a2254a8c6c4c50cc6165401585830b22463c8c68203259e0da436e981906065d1c1ca862ea31f13141299401231b16540158a5b231a0e54536830314920bbcc25518d898a198ca448aa9303a2a94558918d0f7a145433184c5079e0f442f88481083a25ec0358473049e518454b861501ae606405580f6a31b2a1c331981d154a1314a448aa91562145455697c90c3644b28b7cac90cc61314550916f15525ffc9668be308fa2ac453d8471150e2ab41268a970c365c92564caa10cc613148c6984f231e2f8c3eb847f08fa11c453d856d15920e941118227284a26940a889cd155a2a944bd8a973036604454381bf2c954636c278663098a52248c74243a65a2492106c2430f920832331c66304120334331517d845a06ca8b8d815134945be2638aaea097135cacc83da8cc7198c543904b0b0616448b88663150e1a04825506981a2604282fc63f0c82416e54e98211471413e12296f6a0970f3c1e883d520be416c8b7844d2096413a82fc3d107aa417c8c6844720d2129482e51718efe18b2825c4a5209545be1e783d107a60f548b7505b88a6111482d505f879e0f441ea917d094a45c282dc3d107a60f5482d84a520bd613e55784cb1349198e3318a86adef18fcb7b55b7b02a2aa2331caa130a2614c550984f30aa1314adb8aaf2f920f44262965d0f560f4c1ea84bd046a11bc11687a50a1e56dc2ca8583154a2a5c5568ab10d7a1084331861b0dea466ac2ac4c52ade2732c27c4c5154259741e883d5097a614c3d583d3046a11bc11687a50a1e613c1d4814d30aa08fc5528a97155a06fc210981b07d211fc06b897ab0ab1314c1689a4b0a72a8423e9851898a60b44d29851099a2aa2c28c4c52b6e2aba8c7caa9099226928c6c3d107a60f548c784a523195ffe23f897aa2e706fcbff516fa2e612948b7584f87a20f54a318a5ab09b1b74396584b87a20f5486e84a521b5611e36e948ab08b0e941d586d3144d60b61e883d530595f364e9923713015c7611987b4ad5f1a0417543338dba0cca9afc6d3146945fe08892c0a2eb609ca3e44958a96152424a5071af924146838935f22ea11348285061a2fe41848ba844b20a157a62ca85830d894d7e222935eab4b04444b2506188861144830535f88a64182545c5a72bd1295e320863f145660845404a21a4260f7a312c5a70566189490089229417569403d4a078f4a1e6c396496587a20f3c20e85d90d0a295c4b249f782ba0da497f49bb84920d74b504965944216542c180270b220f3c2c5801907a618c450389bb30421b4c50587c90c7e19ac49288f9101e230cb548a1d08fe03244b29071049a035c07d844d26ed26ee50385830b2218c45108595079e162c1e989f70c8226ec23f810f143a25243e385112e3926ee4fb8a070b0616443188a210b2a009c1e7858b00320f4c0648965129241c4bef9845143a28942388539151626ea52bc3d1079e10743428583004e164400c8a570c624d7c156921d219d) (ReplayFast.packedGroup 6 0x586447a882111ba01ac1258105021e4bdc33180192c3223dc4908a13004e16441568a3513d2606c92193b10bb25b620c5caa90043033433184e508fe4b044b24019927227a439e802102aa198c18e855b03161b4c53d81e505be25bc00c897d12ce25740ab82752879079623e8ac88317156c0f2847b05ba1f1423f83d114c628e413a818a87a305543318251234a224c410887907a229749be899687a305542ca85830b22162c1e889a72cd626421e8c1550cc64fb20f2c0cd0cc60064960896509ca07944c0418b82aa033433183d107aa2a749a28861104221e4a3d8ab72d561b6c26189ad029a09240c5431d927226140108a6513d21cf40aa86630ab61f1423f8ab9135e2b1c36a815728be20744108875112623bc18e493981de24e496080cd09d600644b548ef84ea28ec47786d292d705540669371079f0dac17540198cc603342758155004e0f3c00c83d308fa4dc41b5868114f603240f29051151d24e64f4873d12d624e44b580cd0cc6259427584e50ab627a439e815515722b1c4d786d502ae4d44a2f86d3103a28ec43a973892730334331896509d613942ad815508e624e482d8ab7135a055c12393e292730554331824f03ca1b4c49c8a2d1532268406a93e128bd24e60f286d3049e49ec403885d127228d24b5c0cd0cc6259427584e50ab61cf4010815514ca2974531899702a2093ca2f882308e6203493d8a588e7b0334331806b12ca13ac4f4873d09022ab239ec73d134916663ea94e4857f203444a83b680430334010836714f60afc066859909ca24160aa8663279a2aa246ec1550cc6062c4f4873d80ea25ea2ccc66322fe2592010caad057e12044f492c1079e1a040aa802b0042009c00c83d3019246b44ba899d00ea3f7a241c6dd2e8d0afe06686dd06d2491424182bf2e8e13ac06644838da64bda15fc3b52ada0334331873c83cb198cad141558676033433181550fae13944b2847d2b32106439889e51ad61b742cc4155857e07940668155090613ac4d24833816e03ea241c0cd0be20cec33180210b06009c2c883cf0b1600641e997470e5e1b7414280c91ad6279482890610ef218d20aac663019a0554275896505ca1b4c1da956c82ab0794331898b135a25744d7947d049e1f1c47b93c112422644c1089a102aa18fca0a42bf83ca0afc3e2898b132e0cfc4c942bf88fe0afc24187c5819a198c043873d89d62592241c1e50cc6568c4d642bf83ca0cec066859500561b4c53d82bf25ee1f6416f9245042226bcb12898f132208e44d996652ee20e1c4ab899a857f033436e858b0e7907960f2833b019a1654015858b0606120c36e82bf0e7b1b4cb33455bb05603320aac0d702a9146e7ed8fec87571f643ea82e683cb079415fc35d06a6277a108c6dd066d079653d8391139a0f541e9936b07a21b4c53d833b0422120ca318ab3047e146c1ab813503ca27ac0df82bf146e28f451289870756035405987eb104e078215fc23f037e1474a218827302e0afc4bd90690fd5079616f89f513d627cc4ee851d0e7206fc3dd81e48a3708fc1ea83d326d60f44a318ab30b0629ec10886d30b22294c5268a27308a27ec525851d037e054428d896b05be4bdc4ef8a510c5e187408897048a37035441997588907296c1a5834113bd11e633195a4819b033454342bf874a0eac9af42b1816e51fa106d1b1208503365098aaf05621f141068ab107aa0f4c0668a6d26d62a9415f839513990afe0df851b057d0ac61068ab1019a29b4108c39314f508361ea83d3019a29b49b58aa50cc6009c1e780190ea60844482820d056211e423b8a970842120c53d82df136e464c06497be8907033453689050e7a2abc3dc8211041a0ac423c8477152e120c4bd80d727ba284a241c3a508ee2a5c1ea83d326d62a9428c87390a920b7451a8647120627ba23cc9cd0ea62372106c905019a29b43a9821107aa0f4c9b58aa50a32009c00c81d90a8211e42ad80c709062ab4106918c920b0334536875307aa0f4c9b5853b056316542c187530d7a0f541e980cd14da4dac55285192ec22412066c2b1150e0334108c6211425033654382b1019a084439e8aaf0f722734c128aa50a321cec4eb938f11b627be4a2943e93af2734c128aa50a921cec1d38421152e608423b8a35155a19049f24211842216542c186bd019a0ac455787b9150e5d84554851f139a0f3c48289d713de26dc8c549ef879e0f4c30a8209139d275e39d866307a6275c4f7820925c127be1e989b72335275e28f84451542593a482c5830b220f3c1e99197120a461a4e7d55f25c245ec2269058936f160c2c88634920b111431a91a091bb082483847ff874e1f0446e455b87a641c48318477308511e605580b520e2120c4bd42b184222ac2066c0cd04220ac4543852515610ac65438aaf03b208441bc82b10f8a11e2158c0270b221b4c158917088f306f40ec8211265a29eca9080b91425033610881d90a86160c2c88635019a6062108c7ff155e08445449065037660d428884790ab626dc23a8acb07aa46f406685830b220f3c1e98631120a0b6488c8a8f150228ac54986473079241633185950b0616442c58a7b06be5484969890514ed26de33185950b0616442c582df14f61f144db47ff8ab6084454487ff155d26dea9092d3151e241605c8a1c8fff198c4f289ef0f86))))) (q (q (q (ReplayFast.packedGroup 6 0x26ca2348dd80320aec16e92f880a3152402848d1848a4bc243fc7bd280921063de963e83ff1ef40ff483f8a9621fa150c69728f109a613482a08cc7043c507866304da09bcbea868502225772332c2dd14820a6c4fc4663872e0b7415d848105c1190e0e193c28b231084b7544ab816e187c96244798f761994a1f42dd8b2228c4255864315360b7453e82d912fe035c50d89ed0a9a09c413683bf0cc60e5c1c989d1149e29bc05981bd04820e9c23c93e714c2053419846638c86164416e8a7d077e28c42558a9b05b225fc06b8a1b13da0b6c562863f04e2007c2c2859304da005c566862f0c3a507cb8289d101120e449758a6f149e11e453042dd9462210416e91ab11a21644321826d1462210416e897f049a12ac54d80d713da1a1441f826f2db201ac208927b2192201c5468445117a198c9db48d18b22190c1368a3110820b744f686850d0212ac01285932dce104421e8a8d23564462420c83f0b2228c42558643153609c41368ac50c7e6124088810f13da210412489ab11a24e4c19d834525d62982468c6430b222b1430f8a8c90831f242c88a310956190c54d863f107e09b4137937326ae2254b6c8921108120fe2c88a1b0c872344518883f01be5cc431c82d9021e044416e88dd143e27fc3e3825126da4cbc9ab8895124219ac2ec864308aa280a46ec8d1107e28c413682d9021e044416e84ab0b0a00942c988dd14fe10f453a86310c3e5b9c207911891bb28c441f80df2e62043c08882dd0b0a237463287c491bb28c441f936d112a248499787cb11a2037cb988639021e044416e84ab11ba19ac0128593087a2a4428985210a3e2b044ea91c115a523762c2826d04de176414696d918ca4302468ca31107e037cb98863905b20b744f889db13c209449ab861f13c522c614490ba914b176c335487584e209b4a9f85970b0a164c2c692eb066626c2435c15f2ee920fe41f8a79146212ac2c8956a90c3424c18390e490831764335483fb0924db444b880f265e1f2c1288a3104da09bc32786810d0a0b5c06891ab10c203f441f884090c328c428884ab004a164c4b08963107e1f14208843d129225ca420c9db276e278a41fc06b04da09bcb7896e708aa5b64501483daeae0e6240ec0d7290d1fbe55389cb0a2e2a8a3e2c26f0a351cf612696a08da7035ca0f402186be176c010459194622a1423e85908cc71e1c230464384da179eb788fc28baf1394a444595849a5c922c8c47f0b2612ac012843d0b0a46ac3188591155616542f386430cc626e405b85d68cc712ac05a82410bae282450b863f01ae10849e4464392c6257c05c85d68bcf14e4ab7840d1291175e30f902a8b2b161400b853323ae25222c8c5911306287c56980b70c4240aa2c8c5910b2a25e405b902a8b2b164425585970b0a164c2c689631412288c06b854d0c7e1eeca3589251236249c40788c3113231049bb83e70842285c06689fd29421b2443289ff0fbe276c9fb898d258e139cba794270a2226e41108a148b23187c30d8a228b170d74ba244ab81d61964b984221837a0e9c120854d0e761eeca4c894f128a230c1108903095631022c1d2ad1ea9156e31f825126ad062609a8075031112be290932e88f71eec30e875c88f30bbc23c4183848e01d40c1447984e20cfc86b44238f766102066c1d501990fa632982d687ab176c1e9430f8b321cbc36e836c85e70064470417d85f20e3a0b8c68d0b8616a401a83c7009a099c1848317157a210441f883d11621fec452886b11fe222ca798079241a0c3c17986430846035c0be817103820fa2003c68d000e1aca1e9c25107a318fc01043b9ae962344257431d858a0b8a16fcbbb0c3a2efa160c70b0e2e1ed210dc64f2e1d055601d815483cb1eac3cf872883171b642eb4155ab3a0f7a07bc0190e921d342f340cd84e209bc3a7838e8057091429080b501ed009e28785090e86150a010c7c926b9006652481550cc600640f290f08033009c47e8899004200640aa80cd06d6562453d4027803219742c185910c6200ac0ec80211426006432e80cd0cc6009c2c8818b09d2259488e959908f201ac15686d30f9248dc4ba418b8056062c50981d90032198c013859103ca259488e806b055a1b4c3e484792f99079606684eb0041062e00c8663048a5862015ca130316006430e85830b221974015862f004205540668663043607949c9905f09d22594acc8a5683cb0084509801902aa0794066421b8032062c2c185910cba284c015862f004205540668663279a079653d836b2edd062e01580210032198c0c58acf28fa1f144c3418b80321974066866309d22594acc8a948057284c00c8155031600ac4de98210da6272431f93930c3e271a015c18b019a00840aa866307a6470410d839714f64f341ca80cd004216540158303259e0f54b558ab30032417c51c8ab7157e29c453186d30daa51da0c5c021142600640aa80cd0cc6009c2c883d305761904156818b14f61f249e6939307721854447888103ca47041ca821b157e4e44538421b89d255ba0f2c0cd13a613a488e418b9426009c2c882bb055a00840b68155019a1bac2ca802b06d626241cb83932c4a271414d82ef228d00864d280211426006433189050da6062c125961911fa1f1c0f28219042a086c0a7815105825aec3f741e58496198c0aa93af0032) (ReplayFast.packedGroup 6 0x1e843d686c1134a1cc229fc2331e6a28ac3be854f0aa214fc77681d904120c1c7628f19006e1a64362951b05fe16d479e83831e463c5c516c2b3281d28ae7a0830d1dd928a611986f11e69289e01f8148944b08ccac24a2386164c22003c317000d287e2a985550b9128760bd92dc8b9317241fd4a1b894a283ca7394b2942f0d046f34a15872e0baa509c6232a7904ee0ef813a93ff3bb407989fe941f12949104a098aa2154c02a95791e5927fe4ff8ec493fb1a2c34689fd1e59280e2fb85f91e5256f478b49ff840657024fed5b11e3127ee0bc817b1d5112862508d0493f30a3475249f5983a340428b8cfe93e737346e58517186527be06b863f0c3a4b124f5c23904561c6c95c841b035d2736041802c8f631cb455a47a9898e3a02254cd690a2a3582119c54f0f6208cc719411b9e62046c77642338aa21ec46db89d70aaa08cc1f284a92aee56f492e8f3d1e2e3b141598d4c87cb154c2a8957b2b625c9c02a4233939a1ec428887a90f421544adc82331e521e0495a954d1e5908ce115823307ca571410549e999e2145467449e593ae38ca254c5511e5a12a479149e3a4c638ba4efc1512921275e71c85151c6127363d88551139a274eb638c4293a3163c2c086308f631ec44e889d7081e27444e987b188963d143d889d1aaee27424e9c9d313af275c7b58f9f08a23c4476a49d38f62144411c854f045608cc2a88411081a3ac47cb8f111daa03cc0ef813302f206c41058b690a262d9a3d8c7b10a9e155477f89d28f6315442aa87b10872277c79449e1809a013c2fe49df8d02112479e47b18d021ec24eec0112a29276e2d08f4093ab1a2c3468f6f2b623d4a3d8c7b10f52274430989d313aa275c7cf84431ef9275e22784491ed5275602284812ac5274e4e98ee908963e7a4e9c45508923b524e8c5510aaa4974adc89d11efa115476749d1889e114477449cd8a9e31742a78551261638ca33fc3690dba491439885cb270e493c0da91af24c117fe33f85fe939700f4a0349c98a3e254a4e3d4b9051e47824e2c11909211b7e36f816309792706059944c937f147c99749bda18a0acc8724583856644d2014c1b50b2e00a4129820724a6160a4dcc7c70cd526de00f89e29367007c4f349b1a4ae5d624d7c0b3274d26b600f89da9357107cb7549a78cca06c24d2c5ad0d8926860328ee0933b17bc2f4859a8a3b1474b8d499b816a491a4ccc51f24f1265e2759746932b25fc105478781f61e1c9ed8806932718fc30f9356861f17c418740e981d200b24c8c0c10186199241bc24f26651b7e25d8fa50dbe0c021f7c83707dd124e08c8492911b146431f888c931f1eec30d943e931b0914b1c47f78f561e7c39540bf988a03f407d804f0062023c03d87f7017d179602394b08bc717942b785e2931700cca8c49898b9a5cda00cc0192fcd261e00c97ec930b00649fc498380325e3a4c0c0192e791d1e00c8746839f00640e7497f80324fba4bdc0192c3d0fde00c83f692e70064baa497180325cca32ac0190ca925be00c96d492db006497740a9803202a24b5c0191e1525a600c93b492cb006491a49558032413248ac0192811210e00c92ec8fdf006493a47c58032489a3d9c01924a11c8600c88428ccb00648df4637803218da016c0190059166e00c859a867314d45f142e3976e3742170d73f205903d64aa89151d1d03360a5839c803f283c00f82dd057609c4012826d002e0ce417192eb0e420b8417280cd04ea19941c880c50f6625a44df80b32029033616e826f147e033452a829b218e25bc1ac85f114cd033616e896d01aa009400b80cd07220e4c52f80c5138229a43e28241016606fc28e806b01ea5d62390c2e30672044439047b385ba09b413a833f2165198e80a897b21810b8e1378271077e0b7415d82e105c6198c1cc83a32eae08cc117822d019a0ebc00f825b002e11f404387b3098a1fbc4b247b39f4e06c219cc2dd05760ce41df94f886730b7415d83391f15199616e827504da09bc85990af067e199219cc111003e0b7415d80290b0a164c136858d002e5b8c33d97b705c617cc1cb84eb029206d200fc2dd057609c42c2859304da16344b98339003e19ecbdb82e30be60e4c19987b2803f007c088801f06721c8608787c4803f0ce44b982dd0576007c012801705c20224172867b0f8a03141c88721053619944b8899900ea0d5c539472184da09bc39090ae8f8b09b4b82826f0f8a25ac144897da02a25ee15990ae8f671ecc16e826f147e265452a83570536431a3d9c2dd04ea1eca4bcc517188d1c8613790c705121c823d9c2dd04da09bc85990af053625e219cc2dd05760efc17082dd05760efc19c866305c50ce600c82dd05760efc171859704e21614136897506ee0e641d186dd0f660ce411c873292e70b7415d8973077e0b84087897305ba0aec1df82e304da09bc4bd96d90d025b9a4bdc2dd05760efca56497994aa0d2c4cc496f84da09bc4b74975877e0db24b9c26d003e005cac196e292df42bc14590d292d709bcb81496780720f6a4b2caa725a629e24b1c5f10db6137cab2496184625c7243fc24510fd0f561af83d482cb1f640b2495f888e52fa4aec251247105f60e6817c92731f2cb54485b8ba2216a493c5a927e9246e1b292308103056c040490584a259d247fc4e92e9923be36b973a91c3)) (q (ReplayFast.packedGroup 6 0x237e029980c8033014c00c488b80a6585207fc05301fd1c3e029870e8357014c0d5485f80a6511241bc05310bd209602997b2902f014cb5e481580a63b623fcc05312e11fd6029968a8d3f014c34f47ef80a65d72143c053050d1ed602996d08f63014cbb847ad80a63e9a3d0c05323f91d7e0298edc8e67014c7af468380a61a0a390c0530e651bc602993d28ddf014ca2a462380a6515a2fec05312c904b6029812c8b73014c48a457580a6464202dc05300b50b5602982d48aab014c903455380a64aca2a8c05323e1153e029926e8a8b014c3f7453f80a647ca22fc053245d10a602991ee8813014c39043ff80a647aa14ec0530f6908f6029823c8473094c7a681b284672dfc68084c919f908ae02981ed0281046e01b908681e71a64a9a405380a608ac79840538472014c079811b0aa615440849525093503ce14e8233094a3cb2029c29d046612940298eed01e6561a029c3ff053a08cc25285451e72014c7a086f508bd0a763af811a846708cc2a785531ccd08ce2a7855304662ad4acb8429046608e40b6811b1e720a7477680f3034214fc37e84088a7f3d74ae98eca8813154c735429d87fe168c311805328524b747bb889c8467131408d87a10f5a0a74acb842900a6154c1198daf06ce32a46ce84931afa0b6c16c8dd908122ca2249c275058508ce19d823312a510a6aca80530aa615442108dd487ff0ffc208811a87ff10a41ff4409823601ac1198408885314fc2628f7f13aa046c035805304661e842a785530f5a155411c8f390e52168437a8ab50d6639e472b892b010e1f9c8da8a130813035c41b43ff84563dca14ec4190e6108e620c811a8457105c08dc2331e6a0ffc77695a7053a3cc408d833b047208ac0db87a10a9e154c3d687b087ff3a94019829d1e62046c0c0833b047208ac0db80530aa60ffc79692d9102a1fd4a388a2917e10a76752811b053a10a40bb840d0dd6014c79184091e721c6c7a0845f93fa5b4a214c29d0dd63a940298eed08523ce438d84131e82124c791429d853a046c19d82390a9e154c1158429035e13b2214c5d9026603cc2148ec48237046c7c18ea502363c7c029845f0dd61c7c7a0849393fa4a2a22fc11b1e3e0a742ba8eed07ae153c2a9953b081110a6119845f1e6910260298f230b465b9479692b52b623d041f28f1882373cc47528f1f0236014c6e880530a9e154c203cdcd098e372213bc5810be5046e375811b0e3a014c7a089fd04ee3bb494585af1e4509de4fe80532da6103c791411b847208ac08d813302f206c413b43ff8f42153c2a987ad256a1ec21f2c5a914450f3620a872c84ef014c5da41378dd6476202ac5890d85014e09b82331e6a014c02a8207282d0156029853f026e3d0477680550e4e3ce44ed86eb1f0627f41198f350a9e1544a1488a31212237c358405580a604dcaf08ea51dda14fc5048f4113fa09dc02a8053026e153c2a983bf2a0e3c541e6953b07c90f361338033009e04641e685510aaa1fcc45488c70fc2222c249808b085210ec79443e584ee3bb47528033009e014c03d89f9053b105479c42778a7e28241e680531e8227f479385fd1dda101c20481191e723a944ed828d13c200cc13b889d12860ffc791427784ce1f84045862304ce472c41c87e104ee280c14e82bb1e7a506478b40538a7e1fe4798805307ca16e40258f411e4e3a942fe8eed006605e42018f390c46276c14686f5255116e61f280531e621fe429f8f411e4e3a942fe8eed24e6287c2dc8f3913b60a3437a94650ddd0f96378881680a71bc479883e50a7e08cc79a8f4113fa3cb42528053115e2334248811926423bb2029cf3107ca3cb40298f190de204dc50795091e291bc61198f35047208ac3fc86f10361205e11993211e691fe620c87a10a7e1eb43948f39026e3d0479883bf0dea08cc2a78e1b265e39e2377c9f91d4a27844c5453f8466572c79a41378a7e3c7a08dc2331e6a153c2a88eed01e63eb476240538a7e3c7c08d811702660bb41198f350a9e15443778f3900aa548c95a877d00a63cc47968a1b0ebe3a944fc8033009a05e44c587f9102e209409b475f880a3c9a377c13305da08cc3778f348237046c77646efaeb6015208dc53f1e3e08cc79a95a70dde3d04103811b0ebe4c82494c01128411d7eabd8f2d03423a942d78f2327d22274463817508063c9a377c53f1e3e08cc79a95a71e72276c31182072af609ac7968f41079a1a4408d86f513fe1d4c3bf86b11e7a24a45018838823714fc08d81448a7f14fc4fd86ef1e720a2c02946ef93f60cec51589eb1e6227ec95a84c50dde14fc514828b05123ce47968ea5094a102c79346ef93f614fc19f8357067608e42a9822b0f5a1bbc1398337144a06cc5e346ef93f61a9c29f835106ae0cec1198f350472153c2a9822b0aa2155451581b30efa2ffc5fe8beb17b2300439c87bd0ebe253c4a288f910ba1bbc9a28ae305b22ea2515ca2513f528a679684a50bf914fe29f89fb945228aa29fc53f0676014c4fd8a2513d527ee19d87ad047227ec19a8699146208cc3be8f3493f714fc02992b5067608e42a9822b0aaa28940d98f1525ea4d0c4fd8f071e063bec75084a503022e024fdc53f00a6289478a9343067608ac11c81b3256a154c7988f2d0bfa27ec2528b808a7f0cec3d6823904e60cdc514853e9463) (q (ReplayFast.packedGroup 6 0x163c31a4c8f9946327c6528cad191e5e8c65551c98076401a8dad425236a0d441ac8bdca36b46d46e851bf851642d28dac36306be2ec28d5cf7f0735466e1c783a0a32f25cc52e5193875e08f26f4cde91341464602187aca31b308c60a8349182d462e032815f07f545feaa08e36a2f712848675171add23f928b7c57d2621416682c896ea2531da435e511d8cca00b41ff81b2a21f5f1455a497dae06146c144897d2e092146135868d0b862142869d6ef17b5432e2108492a1930a3c85dd13120520acc86950af85522b1c42f50ab9b56568c6de50a799622e241ad8d16a14b44941478fe6a0e733acad18cd4934326846e8835f2c6941c60af86e88b8f171c374506f84f600b20b5c6db02d541b671989531c1141a61238af2a0cb38fc9794d7d95c64e6220dc235044e292420d81b2978f35f45e340a38146573a820d0410d81418e2668dcca0831dcc82050618c26166a82fc229046e06ba537ca6f0ec1336e5bc84c919b51d263a687491339416e2d5863094df29bc9725059808606d2382c7c10e093a4e3e187b91d2541362d494ed226941063f786c2a02f0274237500fa1165da4aec955aa01b0e0c9148a030c2524ce3039495126625cc3ba872c9fb71eac3cf872c9faf5fd48ff4ecb88be3b2a7e6c749071d3e5e3d28f96957f2afc42f4fc192e61ca27d6cf270f013e9e3bd85b11f3f253c3174f5d8c1e3d727cbc61315c53e0e0938a649eff1d3cb044acf83fa2b3a4e5c03d2bda272a7becf190f613dde3ec89fa9ee72bfc1a08ad6958f006c5634f6f8a121d427b5d6ed2ed125c60f987f512e200440644f5f80a60fea7aec38b05553d6634f92ac9ea73ba46104f45ac662fda7a0c40125ea3cf6b5891f69e7341bc37b907294131f645044f35804603b2798c7ef0d8615f43744f2d946e09fa794c25504153c9e3b687432e322522791ca0312912fae3b68bea812b02545954f1f95c60a7278cc7a5070e0cd278bc05f05093c565bd8c19026a328a788c9e31c653c2e87c90d70616421a783c4e12f5d3c0e1bb83369dff0aec16e81f301862ae277dc1f512913bb63e687b09dd302e4770c521204d3b6676c8ad69dbb193c15d82dd07661f544b9829c9db30d1c57f4ed58aa60a1236fd2290dbd3b3e70a8e090a26385a50bcdb1142e2f6a765c7490b35218e43186e30b3500ae10b802a94eb29d47114ec5a11a595c8944eb197ae384c2648e168c6b160431a4ea988e64bd256fc24b15bd3a9694983a08fef261c3fb49c78dee271a750c14504ba1eb2747c3b31312497a735c2af1597161c5654de7a0da1bf483a4aa995523f5c0bd90009bab468cada4d7da0223f040bd8fcc988f411c81f844920852ffe34f8bfd825a4ab25f5c77705392f1e8088fc6976f410437a9044975342948534b81a01a404c222900e96cf094c1054ae38dca1b842cd4ad385760b741d982a30712199411e450d839e1432567d525019205ac3fa4acd8c1a0a72565c58f0dd12b263868719053925961298964958f008c0b54ac5a04a05ec803413193b604c2561c38907312b061c480a30dd92afe1c4823c957b1dac3ba829c8e4b1c4c392829c95730ecc3328a3e956f18d439f859a956725cc3954ab18326067c11e42f58dee168417a4aaf814a550a062c09901892ab629096a29387174c4e14aab953618ba554c18102ee42aa553c0270a792a963d2879b0e55262e390922b0a7505560bc963b02aa229c00587fd13152a8e02295629543094c4864a9d8b762a5254dc9730a892a662378484952f16cc3184a958b465362549c1a7032a1fd20d4c1a7032a08f20cbc197035208f2548c7f501912a3eab2872f0b6225ca544c97f04792a1e091802c9503042c080823c94ff16d4bfc4a7d95c22c9c09a8af094f740ac2cf902894f308bc11a81308f671ecc3c04a778cca482253ac3431bcd29ce1a48dd08c8f191ca194a71839e142a537c76b0e65296652c8c1294db5e1c2674a6b91b2133a534c7af0f461cb2533c0a501421e82532c6f10601298e282860d0881140e281896094c31c74aa74a5f8e86075a52ec3af01ee0a7252dc36b0fb21cb252ccc8f194a32c45258cac94af406c87981df210d295686f83072119294e80f910f0566432a528d0d1204e0acc8964a4f83a207340164a3d8086063c0cd87f5147a031c0f6805a949b029421f4a4ba8625102524c227274929061d8815d047919fe1b486dd09d61f34bfb872d0bd217bc4c385450ca619fa311c2550c4528fe12d80df047928f64d987f5008625a40634a3b8fa214cc2b644dd84be057c26e4a3991ba0b5a51bc06300be08f24e2c68b138901ee027828f00f528d62d091c880f705dc019807a94634bac2ea849c945716a498a489b91364a147db4a298046051a512c7ad03da08f2511c4432541050601f8140943f1b6c271872c9427028c11e4a098dba58ba501c43d0876183428549ff8b62546c46086930d2a17fc31749fd8b621dec33d97b72e2e584429f97ce93f71b6c26f873093d727ac4fcc9f9030205e484349f99fbe05ec7e949ebadae3f9a4d0cde9193a37441a48ca080a7014c4d049e180a6501a4e5c0531395262602989888bff014c2ff42f380a60bca160c0530581276e02997648283014c0a049d580a65f6a4b8c0532ca125960299800929f014c7ac494580a6602248ac053277d) (ReplayFast.packedGroup 6 0x31daa3accad2b463282458c8b11fcd32fe65f834128e932fe65f861d1985524606f862306520c74944548797122e145c18b7d16f21874128863f2a6d51e65c68c7528ef0d2c69154218faa0baaa07d2f106054fbea10940f27dd47a634282ea9a2b580c68a4e9188fe11f41754e21ad420eec7108e90861f0c3c1d8836c861f0ddc088929105d6481434386810cee11f42398405082e104493a89b306760c3c38687ef276a2b241b694711df6511c1d1839b039248ac24f853b23d23c8c78890cea3d35c548f4430f82220bac20b830ea6e3163c9b85473829e37c28f8c38f02fa47c2985d30b18b9073e0e79272a8e3137c7d24295852a176c424893b0e092eb65f79345175951966a289531ac551866b28d571a8a0f4c6b1545b8b0e4adc1f44aab8b5617a4555432186420e1411e4201840207d411e4a6f839e143a317d7cf0b5629bc3ba862ea8af321cb518c78a8ab1cbc36d97b52fee29faa27c1fd03e608f27cbc7ab1f2d32766e88cb31ba232741a78b72a5e3049c978476f8ede18caa26c34b1bfd245648a87470539512e1ff81468f471ebc3d18730a88b1f5c3e886c0a8871f5cbf0543f8dba1ca2a0cc57d0b125fca9e4c2bd1b1e4f062648d8aa363154c9c350a3ad4a2dea81fcb75067a2de26eec13511a108368d8820d2782110c81f4cb386c64f225d4c35719652e065c08ba9089a114c85147658b62253c3b2862e96572cac56d84c9165137666ee8bbb099237620c5c27d03154fe69fc9418a87b182421c54338c3639ea7d9cfb30b1e4c12281c503255150c61ae8bb4a84334945c6835d18e950665d9835d1b55464eb4b8699025704ac093919305fd505e4fd8232a82b50941a08cc0a81f0d5c1a88b90a81318e4b7f5407991657bc5b754058f9a1caa9fdcdad176a0d7465353f986ae0d445e94acdacd21fba304c60915994fd627b849aa7df57c45b75309a36a4c229f6ceed06d94f8e3b49392a7c31ec476a41839042060a9eecd2718fa0d5c5c953db8f620db29e9c35106ae2f5a9e4c34d175d4f0e31987cd2fee1ca41b683b10edd4f068d8903ca7771e349dd53bf8fae58f278fc3b11e3d4ed6b46843d08761d2c56453b1ad1a513c14e46018c02416a928c363069637da904d25124114ebe3729386a74b30241a58dfca4a34944698834b1721472601c91c8a7271e943cd8728a7232b2c14e42778b1209da65bcb7d196e0d1c66b52e199b24f3468048e591ca488e9708de506962f5a8a2d22322894e3e8f38484a6fb317462c84c916c517ee59c85fb169d4dce32096c0a6e31604317476f8b621dbc4a78630a6d74a0c2a9535f9c6e33942ed8e34a57715f4bcb5275802a4aea134c68d04d143f6ae8881290e7168c43983dea043408487e91030896407287ec443088e409a810d02121fa114488a51e9a0a24caa33fc3b10cfd277e26489de8c4b114c31247f984a61fe2697d66f1a5d3e0e2e891e89dff08dc7c1498f81823bfa44dc03b1135146628c898e87ef25ec1fb4a2d807228b2350c6a124e93a4e3e08e92947f0ecc51f485b80ca216a9aec4f70afe10fc0118581093d21b62e9829c80a321b4028422181ae08829a6c7bb0eb518962fc8624801b168400653378f824d32999c5212b3d1ed6129973489c7138cba046018c021ed2996c28d2bfd4cae6a793cd1a854b0695992c118b94bbe8ff827d2cb54a460099290a0c326cc8305223a4464bba712cca316f60d0465a48b9837a510a22bc8b908ad388e7118e24a5db4bb46724e0da65638341aa923919dd383666a83591c194cae65192391b554c5621c843b0b0e4c4600d924ea613341466c836116fd434e1af835d17dd388e869835d06c6388a712ccdd1a1e0d845c14de38f8638926ccd2af0a1d29ce97c8de31b3229cc6d54de39bc637bcb2f8e0c9bc70d541a18de2a5f339146de83551c15285e50b8df39be62ee419e8bc89be70d1c6f952f79536261c53452f399d64f3466a5161888a4582429c85304794bc6095823c91cb23945bf52ef97a60d145e152ed998e33fc6798c952f463402970c35d068a2f124a3c02303a2251a96ec7d50e554b667fa84531fed4b4e2269160a583149473d52b9997a34446568d0f0636333231bd025089a444a25fc637097d41864219060a543147c9504fff9ffe3f2c95ac4451fa13ffe22984471ffd4ace2ab945b2f794aa60968914a5431ef499b964ea517147c72c522d90d6057c271840b036d351eb218ba1245a351a431c86305394a16aaa825b146e28fc927527986b248e46a35275870e0bfa939c0a5087549be51b924e8c470e8c311839aa4c713e429d525186ba0d145c752438fde4ff291cc35106be374291bd3cd173948d67d290cb9ace432c6b152319a9e568c6a1522f9482506c975483d907a0e8a913d2691fe9482663d8b6f068e31da903d48d093a3dfa8fec2810aa752bc2a950cb898e357a77dc3b10dba0bcc59d88ef0ed21aec4218eec88bf161c2c786e908bd34de6a78d1f190e34dc6ad90cb1add297692d8efa8ceb1f5433a871114b947ce27d853aa3e302940165139a2720a347fa51efa8e63072655c51f19552936563823c90a7073c52645ff8bfe13ec3a846d59cce39ec7018df31b1e1b544294cdb99b633728f5ce092b4638ca62dce3313a7316c4e951e1ad06307235ec7ef0d7932ae2928c1e8c6b)))) (q (q (ReplayFast.packedGroup 6 0x4b8c4238fdb140e3bb445894912631145628a894f009643c228ac5e90be217bc02594af0dba415c87893ef0fb21cb452388b102fe145435c8b9b0a891456a5786dd0bde17c49f787d91f3e449c35385d916b62e8c56c8b9f049e5f7c5c585150a7e05945c6c69912a92d6e1ab8d2f1a59291e6958357173905fe36e826105b205fa423c53f0a8a1d241cd40dba9220baa025c04b01b65b8c42391bb083a5154b8a484781b65b8c02596df25325f8c36e8eed26325d1c16582eb297e5c5206dc04b108e036c4a7cb8f28ee2e32423ca470e12253ca5785e90bde012c06d9715108e26b45ad86b9072e15140a28955172e58c4b89909696b7012c5ad8a469737255417245158be22e7c2f485ef0e6a1d1c5cd8515285a520a523c94f0fb2012c5234baf8c824cca5aec0df07d12d6eb8a8add934a1a5c20197b4948f1cb436d9714929f012c9f785f10bb20bac23a946081b7012c0a397148097036c3ec83ad00961cbc94c97e32dc646ec76a841d0fe700448e74623a192146a025c7f30096188cabf8bb48c471fcc5da862301b60eb443a8fb90fe74f4c025462381b61f640258a071fb61cb43d886db27a62ed41a58d9f09923672194c33f0fb21ec41ab8bcb0bb22f3c30e832915ba0df428f8bc286530b6494f86332e09036e02580db2e8e0a4e36e88e481b7012c06d96df25325b8c1759319063a0b2c14987f317620d145d78eed25120ca431142938096036c17592992dbe0d4419f835717823bb45ec84a31d61036e02594af01b60a4c5da835d069636c46cb84c910ea36ba149c0db295e012c1a8833f06ae2f0443a8eb081b717640258a071fb6036c3f98bb917762ec41a28baf1dda2efc14983bc8fe70d746d640db80960d4419f83571782036c0a3c40328e1036e02583511d61012e0a3804b0be2539a025c04b01b62ed2328c397028a27aa0bfd3812cce28dc34c941a828f52bc0bf84812e8e17c43ea87a50dba5b8c76a9319058a051a0bfc04b176a253c0bf94af009613243f987cd0d721aec5238dad1b9e37244fd86db0bb217a44ce854507a619446e147f382fe1fcc94c96e305d64c6418e82cb0c464a2409383292d2d1fce4a784c902fe52bc02585d90bde1c2438a85e90fe63e7c43a88472e0a2cae6978dce90eb17bc43a85d52f8a47fc7eb91f725de129c32987490a7d253e0258dcc908f46ec888807e8fe737646d78ddb0ab34694149c895124252ca0bfc72f009643e42ac8293176a1cb436d8a071fb61ec47ef89f900ea2cac7d7817e8527012c39785f121f23f7c17587f317722ec414989528fe71cbc87c804b0ab21cb436d8fb88ab317c43db87d90f9a156416f863321ed15661758fdf02f201cc42289df1b99012e02584812e8e17c43ea87a50f561ebca7396e326320b149f081478022006c34080c92e05012e06d85c1028e3f7ca5780db01de211cb6f92992dc643d42ac90870066253c4fd87b127c246ec025801d21d601dca8187f321de22a4bdd494fa9b25b8c18e94af0f9a27fc0879702908f051c00f94af01b60af42f485ef26321b543d382c90ca625544c3869925111b5638a870929f1051e06d81470b830af417542b783de28da0a3c0db057a1cbc00f90f91fbe17a42f78a691fb6281c06d931901be051c14990f3056e151477686db1d624694449932110f2421c1858bc528462fc215bc2b72642421a15bc30b21ae0e6cb068383241e5c0a149c0ef081e100c08790e921d6406c2d4804f08a20f720a3c72f0bb23f6c5ed8c072b12224c448884710aa0a4c13982d705320adc30f8be481b7036c5038fdb14d23f7c03a814705d61f6414e86db07a213245a643d180ea2d3a0a3c0db0e5e27e45348fdb140e051c3ec82d90f620a7494f86db216605fc26493c904ea37c20bfc2d9028a0e5c1c886d4828f036c3978fdf02fe01cc2ec814708ea385c73b83d11ca5051e397931901be43e44fc8a691fb6281c264814504aa0ffc0a38011008e43a47db8403108a227487587cd11524f842e04845881e100c08790e921d618cc7db9703113a0c7445485c1a44242ca06dd4af13f2036cb6f92992dc6156417587d929de4f822acd6e329b2038618e8475021e4c8cb81841d24325e149e140db803e3f7c037807500e627e4a5785ef0e121c542f4855901b60b9407086b912aa1512070cb5b1f3e5dbc5ae40db8bd217bc06d88450b81036e38a87090202037c06d80e10812253cb8196871eba14fa422c14504aa0ffc0a38047018643a480d84511c65156626485590b834c8487945598ab2100c2e082eb169a0514bda83970d2e26922e0c40321d6103c87485d91e3a3c6c087901b08a20f6c44e88a907da0fc491085c10b7e42cc1498845108e2174481891f268a1cd44dc853f059a361a5bbcb7707222d8234ac6950ece26929dcd1a527725d4aa84c6db2ac9541e36d8232a9f315143f789a4a9cf1f54b7192992fc60b6c8fe54d9adc64a64a6c54e591320ef2a6cc7d92fc60b648fe4bd986a20d5c19f8bc126322f6406f94bf82d2188a23dc47b188952ce30e8666a95b0d047768cb8a943528466e447b8f1a11ea93fc61d08f649fc33354a1afc632f20b3d7c504fe019c14081672ed55266320967c903702cc40d5407a80e50945d08359171950863ec9420a92b4fbc3ec87b128f22e3ea4a8357067e2e3aa4acb6f0682) (q (ReplayFast.packedGroup 6 0xbac3b29318908301d412389d88ecb041416b476391461bd45354761869a2f223a4c10f2b8d147674a84cb1d1111e6b7182eb2fc646ea1e8caa91ae90ef631f8478865349c47fa40db8c3a1eec28e405f8096017ca0390f10096584c02fc05f0902012c19480db077a43c498483d106b20b6c56d8bb9176628645d243d181b60ef402590f127a637421dec0db0652017c0258b8717061f0c171c48115ae093c239856316f61d245be40db80be012c06d9309077a0b6cb83835919665f1417143bd80960ca406d8dd1170e0cfc5e6805f26120b6c88740db8096017c240832908e60ef434280db2dc62b8434386770d0252bcb7990f717c202dc80d94c7083a43a4a4e91bb25ea12d42228f41245650f4876434b976e412206dc0db15ae2e0cbe38b7d049e1f0c05b947f1012203448c88f7112a1d8c2b091a5171214841a58b78877b12045c38c0915ce2f9c5f780b728fe201c406885d112a46945ee86852dc60b6c1398bac8653017c240804b077a0f44a12962d08e65a94194835b195a2bf465295f30e9302dcc134329a612343c5848cf9016e51fc40688f70aba593c2908329214d0f4687883bd80961d841de874907a2017a3a4c05f0902012c3a44761a84a5c1a1e8c4cd09020f447ef4749a5ae3f7a02fc04b00be501c878804b00be584a328d705081e043c913847b88a6406a02fc05f176a11ec025942521e2012c02f85c1a0c6374202fc47b0096017c2e0942506b230322e0c05f009657f487843d587265752039d2f50839017e23d93d308f643c4039804b295e19442ed90f50e9217043b08145210e017c87b861f07aa09dcbe7826105b20e4c15597030202503c86b830b27fa43e202fc04b00be0bda3b0c5db21ea0e5c14390f70c3e0f565f28bd307aa11d45ef474988f619442ed90f521e201cc02593132d2643e2328d0f100e6012c5fc407380e611ec2ed84cd009643d414390f70c3e38ca039c9f908f601cc02581450ca243dc30f8e368ca30e5c175931901be0954a5782872dc60b340f787750ed62af411e8a37065e3b52143d7cf20b501ce02586c100e6133487c86af1cf501ce23d8651050e13247ef90f900e60bac422810f2dc618cc18e9702850f27e43a48257075a11ec0258fdf156a3a0496b976f05b21d84b8f97c503de0a1cb714749828a27e2328c04b1cf111ee6538b7f009611ec28ac35b1a0911ee87883bd80965c1a1a5c39716c10ca61cb8c2285bf0b7c5c3834316e90b7e1ad941481b7374465684cd16e5017e97292db046e18ba025c04b1902012c653805f2dbe0ca4ba386dd01b61cbc3539299009643c416f83b5077a11ec2408f73049e0d2c5c48b7b0c42147cab8434b8682330c65a862110810ca60258ca700be4a64b6f804b06960ca423dd4ad16fd0ca61a5804b03fe0d2c06d805f0e5e1e8cb6f804b0fb25f8c3f7951b06510ef65c1834129410d2e06d90f082ff4a64b6f87310f621b644b99111054a0fa206dc04b194e012c640804b01b6258c11940e1854a4c6206dc04b00be1cbc1a586a701c205fc06d8b83170a2de45c483bd1122225448c892108f50d2e3e6941681c3017c39786a700960d2c0708515170503861a5804b1a06017c02586512c061cbc7fb817926320bac85082bb01de03849918fa08ca31cbc2acd3712a350d2e02f804b02ff1f64a0b405f8096329c025817f00be07fa16fcba9207d07fe5bf80db86a6336202fc04b00be0e5c0a289eb16fd017e025805f01b605fc16f86a70be217640ff94af0e1217bc2f887d91f3e17a419490570daa1c2482b94af0bde17c43ec8f9f0f4e059434c899d0c16433c7c98d1515510ca665f912685bf1f64a5785f1140e3f6c3d882df072e0e4c4ed81451d890b7e65f8633224d05fe06d90f0828f0b24b4340db80be012c06d817f05be32b45b994a70992051c65442df86520d2c5bc833d16ea0ec416f434b97520d4c1d8887519b50ca62f885d9140e3f6c1948b79067a2dd477694872e2208ca194cba906a6051c66d417f8096329c3ec83ad01b6012c0bf823310ea2dfc1a08cb88487090c33341ff97062e145c4861d24fe07fc39d8b7685bf21d411940db81b617c402582df06960ca41198d030bb233644f383d312f633cc32a97a5046e14fa28acb8516f24ee45c4434b80962dfc328832981b6012c56e823285bf012c68040db8096036c3ec817e81b7012c06d87cd02ff541c39640db80be17c40258d011a0633642f885d907a6156467d847505d5017e640804b809652bc02f872f253243c4b7180db2376488c20e87d90b6a3b5400891d681b74a64b6f97e30dba3bb498c974701b5017e02594af0bb217bc2f885e90a2a43c4458826d02fe5d7c94f91110036007402f82cd058a488c3ec82d914ca0ca4384853f0a8a1d941a59127219e0b7c2aa8a548653012c28a90f1116205fcbaf929f059a488c3ec82d9058a017c8dd826d0be217bc503872d12e60ca41cb94df219e181454c43298be217641a5832917722b6c5dd82df2d6651f2194d2230be20cfc1948bc886970d5c1a58b1f1b3e36846d2947d269252ca0bfc04b0a2a43c4458826d0bd217c42f794af0dba211c3ec872d02fe0b9413d82cd058a0b2c9f085450fde1d243b29127219e3f9c1e09511281e4234b6b90df060e0b7a423c6dd009643c4458826d0bd217c42f794af05d6) (ReplayFast.packedGroup 6 0x18ac250905119da40146758cd507a6338a317c6852f9e2dc42e2862f05b25c2254ccc8b155631da317c68516e2017c31c8a99295e18bc92a85d9000e2e3425090cf190e322c57d8c892ac21f04ac74b8d80be06d45bec2032a3d2dc654c805f246609740db815b2ebe52bc342862f13b2495400382d705ca043c25090cf191631dc55590f095331a14be78a990b8a0b24b8482e49533017ca57868504ee48cc92a85c715320b64571c3c31eba0a7254cc6850806017c4ec923304ee49542e38a9895570d0c63a4a99a95e0f0c14e9447014e2a624ecc227267121d600384a08bdb32a46e884c71959007e94691af04a606dc3af94192221001e02f81b5000e007c2f6872f2dc61e7c175965901024c8c912479f8e5e258c9918b1e8bdb17b4a57805f036a4a343cf808125464a140ae857d264a48923cfc00705d61a0400393190bda1e7c13e801f16ba0bac16682c5295e017c43a86230d0e24541fe9234922b057413681b5163e3f5c37391f7053a24542db9437295121d68d780ca8f3f17b400f805f036a46ec20e80470f3e094c0db91d70afa44423cfc01f0bda46ec20e805f036a1e7c2be93248f3f007c2f6805f036a46ec20e804724960a12328d325036917b600f96e28b9748e493c8d2489270e641d182a525ed039e86690230566448205ecb8d1fb5007e00f805f0b964a34a579285000e47a200fc05f000e4c6400f815b01ce100c034401f881e017c003801f0bda124c2f882eb2632037c2f785d9251a2ba4b8280bd021e11d43288fcf223218ac4ec8765133a3f6c35c92930735194691384752036114c6a88d4b1a860f4c6a740bd8be24c642f782eb01be007c2f48ae9254617b40b680bd10ea1d943cf865090eb06d498c82eb01be096c95186510f9a0e8c1cd813f15a519460ac8ba5036917b698c81b502ba4e2c97592a3036e1eac37082eb044e17b416b8ae3054a5752249c40f000e017c34282eb050e05b46f480bdae0a03bc91386510b4e42ccac68fde800f017c12e9233036e056c0038b5d2ebe2dc2003c05f04ba06dc0ad94af16fa1f6400396df25324f84b714007881e2df42f7805f04ba06dc0ad92332ebe17c40da8007003e1f6411a9255295e4a3443a80bd13fa24cc5038fdb0e5a0b5c55586d705ca181423a80a91b32483c09f8d3713a6124c87940bd80be48cc00380bd092734d419f8d28817b017c12e81b702b648ccbaf970516fa17c4003801f295e489c2d38b9f2036114c01c920d114e20145d482e501de11d405e8d331a96124c68c4ba98b4e114c01c920d113a47742f787d904ba06dc0ad8235036a0aec90d8ba91fb61cb416b8973054a17d4153920312d21d4c1d04ba9836a17a42f79255246646cc9f586d508060b248a69137228e286c8a54b9f80be21d612e81b7036a0f7610181592351001e5cf840f16fa17bc02f825d036e056c919975f0bd217c40da801f0fb21bac0ac9255295e4a341ee8ba905ca001c4fe8933140e3f6c3968aab0dae18146cc810f241e02a4319813f2c4a29548108c5b1fd1001e5be85f100be17a42f783dd17520b9412e81b702b648ccbaf81b5003e1f643758159295e5c1490f897d08ea10247ed800688131c2443a8408975309740db815b24665d7c00f87d902b208d4a5781b5174a27f44998fdb05ad2e96baf801f0dd652bcb82921f12fa0b2436a800794ca53b452a8fe11fde3f640038fdc94ab0a2452a90c3061242c21eecb7d0bde017c12e81b702b648ccbaf85f10bb2007c3ec823524aa52bc0da928d07ba18544fe8933140e3f6c39682d715561b5c17286051b3211d4087920f0152083409f8e331886389c62d904f1c690f7612e81b702b648ccbaf92270be252bc0b697050b4e2e9417280ef080619447ef90b707b92e963ec825d036e056492a9233036a100c90f897d05923d6453290b321ae43ac50d90ee854f0a9c16b4b7d80be49545be90ca97470d6419f8d3a96fb2df45cfc05f036a097491981b702b62e7c00f94af251a5b8c48e92252376444479680470b0e0b644b78a970c4602749c74b9f85b609fcb714b7d80be09740db815b24aa48cc5be848104ee171cbaf94af090218bcbe78b9e800f0c240034b9f85b2120423a810f12fa3d741e1829d0e66196a5bec05f04ba06dc0ad92332ebe06d4a5786850c5e495413b85c705ca5f3c0ac928d255e487c4be82c907860a74a23838b0026029c5bc839702912de63a883a1040e1422203c4071ba12dde32c91e716eb03acb974b73a2b6211489c92d908a60a3489d45038a0608f25b8c8b121e12d8610180ca95d3552463282d6946b02e405b8ae89077467480091411baa467c3cc883b14692d6e32c8b5a96bb42948784b5b81d60b5a422c8451f8a0a3c1449032963f3aa420e46238c465c0a573c2d726312b765de925105792b5e5c18ad716c22e24a288b7c95b32b5c5b88b8316fa02dc9d34aa9883a11cc1fd491d858a2472535c29d13121ba2378c01b03ae28da182c3050fb21bc252ac28924d242c4a7090c28b0740b42c190d480ef00d403b4a478b46169c8b449e7806a00ec7ea49d9a6322d7417545f38b5a17ca4a7c99d10eb182c307853e908f09bc4994845a08a3f1c146902e85a30f0c1e08f5d29c659cc168829d065e2afa182c7d907821ec4085d2f10609040602190650286040408583fe8ecb))) (q (ReplayFast.packedGroup 6 0x48cc94c87d904ba1d7c16b82ad0e5e06d41ff80d9000e18bc1c9877d253605246808047129233b45818c1923c22442317c05f136600a42c996df13b208a4946923325321f6412e875f05ae0ab439886d9036e056c3979255000e0e840bf85b5247617f62a1846e8b27164c02f80d905d64a8c0af815d000e12d625084b48b932b4c1cc459381b2001c02f81b50266164c6438c8b191230443e18c7d0a4249dc4688c8d037a0e4c63c45938b26017c92a800722f6017c0da825d13b208a48c84593800e320402f825d036e053492a923301b200a41148007036a164c16c85c9072659cc1558acb15c5172602f81b5000e08a401480d92466495412e81b7029a164c23a805f04ba06d40038229005203649199255036e05342c982d90b9217f46878c231a2633e468b82450c7e187429186688bfb00a443a84088b930f0c35f8acd22de196c3748ae28b2f29ac20e459385320f0c09982e50592164c2cb83932536479c2e485fd1a1e308c6608b091ba2334412780b3037a0bbc44481e08bfb128420445c98ed21fbc53545978d8212842048d0f1846344c584939d1a2d164e2c98d0f1846344c6608e87161233e412280b3273a0ea406b8d1727ce0e4c0de8cd08b27128420485558d821da4249cf3105391026bf590f0877b462c20e42ad93b206d42aa809b04b6416211bc39907460a944c340d988e6036415680292aca1b6c36c96df0e5e26cc02f89d9036a1e7c11b82d70022006c98c825d12dd0ab606c80292aca1b6c36c805f036a1cbc1568253036e056c11b42ad81b200a4ab286d92dbe1cbc4d9805f055a4c64b028492855b1cbc11489d9036a0b6c7508013055a0aa41c988c0846f4c8c55440d9846e017c11489d9000e4a3406c8aa109420ef48678c80877b017c00389d904524a3455084a1235e12d41cfc2db0fba0e447ae82ab2ce64e4206cc0d926320e7c0038687077a193c02f89d905ae08dc0148229000e433cb81840904fa24541fe8fa5094112d66f490f0873f1a1c06c9319058a017cad792eb073d0ef66438c7b182212bc63e439f8c9e017c1148007036a0ef414e838b073e2fac3a1873f258627d494a84a122450ef63158237000e017c0da83bd096a011c8eb857d2ec512d625a8409a31a5bf48028521081112d687891ad19ce33bc2638cea877b18ac11b802900be001c0da928d02be0ef420e84bd08af011c8e34409a65e33621dec4b5004e0ef44fa90052e010ef61fe84b5154e252206cc2db077a001c014823700be495412e81b7036a12044d980d9083a0f5c02380a9083e45ec6438afb18fe304463e824f01ae02d4290845681b30f9c25090cf190e322c57d8c7f18e6093c8f087c301b10f7691583a0877b0b6c33b805f04ba06dc3ee82291eba0a7442d81b513b20ffc014841d008e052211bc05f036a080c067c481019500a602f862f0d0a00a411b8475019d08de01485ab0d0a18bc02f81b504522764003928d019e596404092a32ebe057c0ac884713fa483c5038fdb0c6648f44e88ae90eca0e4cb128d99191e60e41cb89f4819f16ac11489d913660bac172825d246606dc4fe893302b63f6cbaf82d6805308dc342805f005211d44ec82eb05ca097432c81b72cda0b5a014c05f036a17241ee8409254608dc31780070bd217bc20785fd11c6320406785930b2e00a44c040cf8b920f7402f862f0bde17a40da82372546102420785fd11c65964040975f01de1a14114800702da146cbe08ce5040e01f43fe88a727d20ef40678d00877b4c643b28fdb077a2552067c2d9072e033cbfd8d150a7e46822fec13f015226dc10389488b930f7402f84090c5e5964040975f046e1a142ec80070bd217bc207896b0b924c643b287a71fb6255405e86b92511172602f80812546057c2e4862f01de08dc3428229000e0b642fe80cf11c614fc640851b14a65f0402794ff136b16a42c145fd82da17f24b5c2dd13e226dc4f68baf136917f6640851b2f8201f43fe88a727d233944a489cf0b8b1df42a14409821e0f7611b86850c5e017c0da89d9251a26cc17582e504ba48cc0db815b2ebe0fa416b87a71fb617148d98987133a0f741c783a1027e081c05483bdaf4e212a1c0c013029108de1c0805f13b2020411481b50c5e596448e823704de1a14003928d0bd217bc23a840f077a4c64164840912d20a9c1518a9b07351026317805f045217a42f7928d036a001c4ec8685046e0e0423a840f077a4c64164826f09250ef6315808104b617f414c826f0bb21f6416c8f5d08121cb436b8d990b2225ac1cb8207129231f46768ce319d227a46788d150779164664b8ceb19ea1644685496b8c561bee29e846f929233921c0c05f0d0a0bac12e81b702b618bc17282c9058a1f6411b829904de176411489d9000e06d4099928d0bd217bc4b58a070e5a1b5c4b992d1054e0a946cc896907425d0c201851108de34045828aab19961bec46888270f061f1c4408381199d2aae6108b33183525ae2f785e90dab09bc36a42378d0a017c0af925525460baa114c229046e06da2aac26f0086026ca6286650aa918be02f85d913b2001c34282772f9618bc98c82eb01024a8c0ae815f2ebe2aac16b896b021e45ec6438c8b18f631dc641825106921a3a555c05f0d0a18bc17592a302be057412d8081295e06d42ec89d9000e17f423a840f050e) (q (ReplayFast.packedGroup 6 0x14d40fa937f149a10ea39fc007003e051423f82bd0cb730a458a85c7816a2f1a2cbc47f0be20bac23882ad30620b944d694af0bb21df41e89119017b60c43be870908e217bc2f487d711c618ac9d8943d0c1214fc0528339133a02f47e683a087a32c445c98c7d1aa2352c6aa8075048e18fc06b87bb2681050ea57801f000e11fc238847d1d2209dc1e08be3055a050c99a928d036a276497f8a41040e056c2e3975f07a228ec5f5837f0cb644642cb465ba35a35321e8c01f07a2165c640970528ba0d3469c861b1a79165e6a98c7d069a34ca1e8c01f1a9a30a458a8329816a406a0a1c0072f9e007c131940721e246b421e84390026008c19c8143057a2f1c1e88453065111be315911884c72c445c98d5318fa08a66a888411a9500a6003847f094218bc175401f803e001c01487d704521cbc250868105d6098c182c7790c6508a6003801f0cf612849ba401f8052001c114847f1d220f04040847d05ca007c39798310efa1f5c398869326aa1cbc3be847d08e21f5c39886d913f65b7c3d1944308fe107442d925f2f0a46ec100823d05ae006c00e85970712075c27e91188453196c0da80290bd2001c97f95552ee6276494685ef0be211fc4d982eb05ca081c11483e905ae166c7ed86b91d4908a623f822908e2103c0da80812ee6081c237862b060a4464672446fae0618ac8d6846e8dab1b5405c80b715e11b5662180b31681196e00380290be211fc1759831264227ac15e43058806103c23880810bd217bc4d986eb0c560b1416482c72e0a446436a94ed2916281c4b985f5054a0c1452a8fe11f863fbc7ec8fe31fba0f1c01c8851241912d623e80cb2ade18ca1c0c7db09025802014c0070b2600a40da83810cb6001c4ec825f036e056c9468a41266a52bc2ab847d08fe3a441728be3040e036486797030a364894be082d708d612d4b30465b800e196c74846ed95a60e6a32dc02913b2001c12f81b517c6081ca5780d90052001c23e89d908fe0b94164825f295e06d41ff93350fbe2f8c7ac84710c564a3437681b7083a462c42d85870b1226245f5865a8ddb00a40da800717c61f7c4ec928d04be290499a94af0d0a5f3c13b85c7255e11fc23882e50c560b245f5829d0cb70e2c5bc4029800e00a42c9c4a10d02483c17582630fa218ca250d21117c500a62508381000e00a4311851b2e06433c0c08b870dfa44c45bd861f0c422e145c484812ade28d48144029800e0e04250802921e22d7423e94af08fe11c417582e50c561f7c5f182bb058a0b242c9865b0dda20ec3f785b529d1196e5ae8b7b264227aa2c9d051214500a62508381000e18bc32d8ce508fe0b9458282bb058a02dc53d80290b26187c823402980521bb630f97e8805341ec0148fd08cb718bc2508381000e007c23f82e48c5f11f400346138aa649ba2cbcce318322c0c678982f19d9164e8228fc7265a40ba250c0070d0a11fc17583b50702128486797030a3606045eb44b5806a06042ce85ad07be228c46c84d70df2160a250c0070d0a11fc1758be305ca103c2388381058a18ac25084b520a222c45818b7b13d6409410380b3183112d6342800708fe0bac2c9956f028a12d22c9c0070d0a11c4315847f05ca0b1c16497cf01460bac5f187df078209dca578593053a511c1c58751067238fc25a4593847a1e9425b850f0b26150225bc4b717f91286342800708fe0bac5f190f10942164e10384b593f20af2250c381081e001c238862b235a11fc237cb41188602cc80d4381800e0ab6040810f05d61f6cb0040818e922f8a014c6fd03022e1a00fd6e3058a188a003c029000e0ab400f92990e5e1dec987872f2a3623045479370803f017c114801f01024a8c0ae800707021dac3ba815f090200a40da89d12b8a12d200fc2ad003e0baa156c01f08de0e5c156446f80be48cc0038029036a4a34237848109421cbc94c877b23663a648cd44a180be06d412e8007005208a44ec84a10fa61dac3d68047090209740db815b24aa48cc11489d1096b11ac2cb44a189020ab2237c05f04ba06dc0ad92552466001c014822913b206d400f83810fa61dac1c98ed505ca1eb400980470dda11ac16b4381803e0ab6319800681b3011c3d6401f8d02001a00bccbd1a1e0d0c656400781b20ab4175805f0452001c01480d9002e46bc4ec928d154206d415684b525321cbc00f96df027e094c98c87652e622b4c55c82a707365fdc35d86d925ed0ab602f801704a606dc0ad81b5027e2764114928d154200a400383970702080c16c839107860ab4398872f0dae1b6446086c5055616142da923b01510e0600b839700be06d44ec8229251a2a8406c8029000e080c1038391055a1cbcb6f92990fb2007c3f782e505ae1b1494d85b508dd0ab636084a1081234120bfccb919b20cf465340178052164cb6f872f00be276415692a3002e4c64b98839907461f3435d817e802f017c0da80290b261cbc951815f02b259648d9808125325b7c94687d905b21cc436c8381071e0e840a48017008e261c91d8612870318bc1c98381055118be460967b02910ab6014859325325b7c39780d900be08a44ec8007036a04cc94682eb05ca097491992550fb206dc3af93eb0e621fbc0ad82d70db20ab46438c8918221f1c8b98c850a1e4b442da923a855b017c4d980290b265b7c4ec8229251a) (ReplayFast.packedGroup 6 0xcfc6fb46a1983a1cfc0598b048d2b064c3fa93968cb7048c40a46498b0e54a2025c47d0095017e25889448097012c342805f0faa211a025c649009623920b8d5a31be5012e340864905b611cc02f865b0cee1a14552949509025b8c4d68e25016e012c1c9873e809719241d682db078219dc02f86850cb62a94a4a84812dc626b471280b70faa5db439586d70db2012c2db86a1080211cc39a90612f82146c529841f0f3e0e444ed86950c4241fc81d90351dca05c23cfc54315ae26bc3ed82e314b20d046614735875a4f6485783910a8625243ed46a188e60eb4240879f2b8e26dc065952520c2004c0f98f591405196e32483ad05b619dc02f804b0d0a196c4f3870b05825b8c57187350d4227b44f58481135a11cc46089f10722339405b86950c424a8481d89d9206927c62a183a10fb63dfc21c894893db0eb402589e70902571c0659525072207cc3ea87ef0582258c2398f59118249347b749eb971e31d2324c68500be1f5432488478666084436e81610e56129c1c3884693d348fc1e848478cee1ec2324c6810d0a5b8c02f865b000e211c3ea8649090226cca5789e70e5616dc55992df0a22571c4f491ad0c225c0c6438c7716de1f9c63a931f072e57aa4f4ccb516f633ac979931f072e3c524f3c7690581211e4f38685220e5b8c02f865b0cba27a498c884705761f9c310913b1fee4cb48b449e985b627a48d693d92e0632024f4d4af0faa1204ae380cb2a4a0f440f98677013a11cc50189631eb1279e34287f7adc63392324c9b30c92192c3fb49ab853626aa17ad039206241d417a907893b30c5c65e473f992a331c14d873e936f032c064801b159d24ce4288932935f28d460c80b3160526b67b98afc933b3b6458049818c1248fa4b5c097202d226e44d904491c32c3c9e68b16913f238416b489b9f8e40f401a902f0b7a411454a903c908f34449e68ce080bf1a0402f46f1a2b2459c84f889b22a9017e378805f26111bc6423805f113e1bc4342865b12d50ab6156898108a2114c8b24981a08e113c821428396e60a0a4b5cb7312675c0cb5a484780be227c378865b10a211cc3158846916302dc05c8af32b462bb2428d1ad088711cc31542e38c4232ac83b405f8d0a1bc444f865b05b60b8c323805f088600a2323c481235a2dcc239841f2e0616466458c73190e2bec3238c7e85c7017c16d83ad113e1bc4342865b09020a649ec8f5d2dc646b44a484730cee2b8c4588391072e297415482ab10a2501c85380230b1e0b8c9eb859091634f6414c9407028a28d44588ad8913f227c55d865b0d0a227cb7192f2922b45ac89e828d1ff1227e37886850cb61204239889f122a238cb8147db99c62c0c6758c1928a233c23d1c7db05661e8a48ac2db05325b8c6718cef16f633ac64893d126ce57ca471d6a521462ecc1ac8be691632e040bb8fcb256a3f2244fcc7d1726353c6a98d4b1622222603a87c303b9211e423905090eb382cb678e4490a312c46d1484788862ef241dcce319222c0c67589af1831110e2ea84ec87a3110c1e8844f22c11e8e8a791490f4644da3edd16922ba44ec3d1c9e72e91110e8ae91650886458a378c0070f4613b2171c6210f7a1bc41718cd12c82327a3d1c5d500521a1432e87a326320aec88387db21e91f9e63d95a3190d1f6e7ef932d21651e8e342848105b61e8c1cb80ca8f471754055848108e6032cae383912dc64ae4640869519ca147c31091648f3f1204a5d8391019518968b6915122be3fe431290488ebf09045724751849e091456a402995ba00a239fcc951a022c149d38cf28de3188439d92a08c8f1f0c32346959936334c5858cfb303e344232dc4c5000d18be6008c0b098e303a141d15b050640f22efc09d019101a611780688b8f4a9c2ef459795a251fc06a8c9288f3307466c8d012d06254a1e8d1590892455a16fc7f5018d0ab68ae915908aa40f2141ca4713ce0f7c44f87e70bbe16f41e8902e84c71a7c24c40bda1a62f52014c2df1939007e6878cdd06aa32b2003c029050602f400f872f0b6a001c3eb96df295e1fbc23e847f05d612245f1401f800e3a44003847d295e0a0c1e08be308fe11c400f81b513b2011c10387ac803f007c640801f04c60b94a0380bd2dc60b2c1668007055a2f8c1e0801f135a52bc87b901b089a11e413d8d650c3635a451d839317d60cbc11e980b039e43b223ccbe30fbe359430d8d692ade28ec3b683931daa11be00e86f08507001c05e847108fe1074317801f295e0b9417583c1055a0a0c99a928d13b24bd4029969b2dc60b5c2378c7c8507001c05e862f08fe0bac1568be30fbe0b94a578471083a007c14192990e6227ec9908e8f10b611e41008afb16de31f42e38c108507007ca03801f000e02f423f862f08e2098c17582ad17c61f7c1e082e5295e10748d6828316e63202141c28305965274096869f26090f46229913a82873224646861b18f902f6207801f000e52bc4d6814308fe17c42f485ef05d60b9415683d1266a4a340da89d925fe555405e948b1fb61b5c16b92d12232353205ed831040e1df405e93eb0a821a5428743d1800e050c23f85f105d60ab4c18801f07a255bc99082bd0cb635321e8c143003e001c2cb8fdb140e525400f85d9000e050c23f85f105d611c41e8859729161b7436d82ad30620f04a5791ad0e7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d7a56cc40123cd1d46125875095af02cc6934ad5816e2baa169c2d32c912b3e16782e6907720ec6e645c18b822ed255cc5890dc2599a559cab321e5273604289cc8c4b1e743124ab3a1d2114480d4aab8cb21212554c0d7151d0ef61de81b68ca310443284a9b815206da54cd2f105f92a560209170951f090405a92c494f7497c97a82d694eb1eec9f241838f920eec2c588930432060a52fcdbd098e36e252cd41b041529561fe840d1f4929360fc81ef00b5291eb7691090b42441251ac5bd0b46414a518c323070e0a72514c3af05f912fe71f969f097d260e4d9951313052866366968e942711bc9274a0b8d96568204acb29012a2b6a380c7c30e0127e693087ad1e6a05224f8c5671f3d27b601a803b1fa5275e7b5900e856f09fca5782b724c1274e050954280e711c403949a19d261ef43e38e9681d303940744915898e339a458c0a90361226e97e95748c83190431f8c9283f706c40f8c1fb03e208f2431c0131451214e9b5924e8d3f1a7c95748519b76374a41dcdcb0a2636da3fbd1ef1a011f6e4e9930b18b51ea6b5591f706dd1e8e6d689531b99199e2ed86668a13072c284479f8bb61a3a39fd2c12f791bc66d693cd1b991ba68dc830102b206c2350cfef22660a348614671882e15b2323c0b501f118d637a90288c4b1e943d587af10c504ae09583008bff181423488528bf739b43d48e7a8b973f0c14790288b8f09ec2e343558b960d52281c1690dce140ca3145c782ba1fe495845978c1a49322aec969256102f68698e1106c602f229cc1f715210f5614085530e8a0f5222fc57d0b0e1624aea8d7c87ab52bc140827f1e5a154c00d801d14bd0e7e147912a869307bc96442f598ba02cc5a742e385160a3c7f8404b8e8e143a00fc01f00960a6e275800685075934b238dd0803f1a04025801f05360a0c09f813d072e0bd2141c6850536007c1cb804b04a64b24b9483490416144429c8de9009606d426284810cba41b417182828693012c00f82532e520a6c1cb8de90096007c524829b072e1a14b718209072a0d241e88ce486934a6c4ec42f583de27b446e931885371a041a4801f00960bd4360813d0536094c23e96c908e60e7c1ea81ef07360ebc6f492eb271605748d78a3107061e743d5943b136a13144a4906724624be44eb8dd723420acc8a943d588e6007c0258253027a5b240b683ad0fba0b6c1c88677000e07bc40a819308024bac4da885f108e25243cf439f85ea007c025813f090207b44f880c88693007c02582f5027e0a6c342816d09020d2415685df07a10d263609067122a45b48af916b227a3fe42cf8035009a282a17ac29b073e012c00f8253036a1314b94847d108e11cc1ea83492b460bd21eac04b003e094c964820b01561a1424082db07225b8c39f439f8096007c958825305364b24105815920be292448681b5098a5ca40ec847d08e61b041cf839b0d0e19dc7ac8eff08be5234378924d1d9e0f449e68e32873f1b04025801f2562094cb9481d90d0a1f741c886771dfe5b8c3fb86f12ff64ae214dc68105350bd666f89a085c7519483680b70bf50a6e17180070536012c00f8253263252bc17a97291bd10bd609e813f03e2237455842e385c6001c14d85110096007c2b2820714922764428906c85c7082400f429b8096007c12989b3075a0e44103820903ea2924958891b121a0e7c14d80490152181431a94fb0dd217fa14dc04b003e081c48d8007098a0b6c288868509020a6c42396e3140611f42398017049e157447b880d0b2e02dc672429b875a012c00f8253040e29240fa890d12360e7c1048007250e0b6c342816d0cba5b8c31285c70aca191c3d19766803f1a04025847d0536226c067801f1bd238341cc92eb146225241c1948d26fe276200fc6850536120400384c51136012c2888de91c1a0e64975838313b2292409996e3003e1f9cb7d855d2b4622c44799621182d0a6e44d82e30f9e033c342804b09020eb41c996e307aa211c23e89af002e478414d86710efe1dec4ed82f487ab4bac9c586e107aa246a14dc04b0cee1a1406782e32dc60e4c12e82db075a1f3c240847d2d9211cc14d87db0d4226bc60880b515f51a862888007098a0e4c350945718211a861c982db09021a823edcf27053a3eb44a487ef1e6248bc975980f26fd0a6e64887db198a0a6c41d45c7a08a40f47e3902f0b4600d402685bd0b8d226e4fc8a13019e1a1444d4933982e02d4580489b800e131444d8681055a15944994a13819e1a1416d80072dc61a0444d82ad235a4f642b28647800e131434286469137120432e889a85c71a041714a0396122bfc1a18afc93fb2c5c05a8c2a85c711f417149f5968602cc62445918df21bf483e42e38746001c26282db13ea033c34284810a8611cc17187db1292107c2c888451fe611542299183051644fa3edd6e318f90b8e24096e3135e1f6c1718d171616326c50c8d109383093c4e049f5819e1a14240865d13ea0ab44fc889b98fa26bc44d49f98d0a5b8a4fad4cb000d27c604b89ed800e27aea578ab093b34c6433b82d6936f540c28749b5847a3d640508a02869326d46e88db10692367a1aacc7b19160d5463a49b594ea0cf41aa8dfc8ae3579c2b849ad813e284a423ca99174637441a68d228f3f146cbe08a5312fa00d4a7987fd114e26d4906473586b2) (ReplayFast.packedGroup 6 0x4cc0c8823d158612043008481014d09a698c82bb05ba06c4024815d134e0dbc38e87110e460e7c0dc81b102da1bc4a1e826929260cec1cc920703771444a32402788ea11fc0138105077e096c0c8823d24c200bc20e848103764aec4e883fb0f5255741cc41bb84b6064411e8ac304b60644a868133090208f4053c1bb07320754939853d0fb625245288606804f096c0178475083a11fc240949303624e349478add25ea05640ad85890b1a4aec2e68bfd021e012401683bf0eca029c013853d0fb625249a58ce48de3064460c4607984e353a026c04d00ed17f6b9492c91e5916967ff8be683af075c3784507a5d21c12282c0a50a0a2582256d4ab06a20cfc6f24431811e10c2213c5f90b490e16b8190bb0516198a017c111005d0a864cf91fe805f043c017427789d65f2a0dcd04d0371075ebb4955b182e422a0ccc27727f900be20a84e7005e0414a5781d703322b04558419983ae00bc240819905b24ef41c986328333066412d802f2e524b240eb84810c0e2a5c08289d1009204ac2e441d789d6075a144d6292ab6422c2cf92aa83af52bc017810503320a240eb82d9058a5b8c25682d904b606bc964815f081a11d4150862b004e14f44a4838483af52bc017810504b6075c01793d9051252bc082819904b65ca40d792c9123a057c20696e30542009c37d4289a95e00bc082819905120b6421384ad95862ac2213c2d904de1034024896d073f0a8c1cc4289a95e00bc082825b03ae1004206802f27b2066412d9729123a5b8c4eb85fc83af064c55f402f89ce1054017848103ae109ca5787170e163e9a0ebd4af005e041427084eb080210340cc84c505122ac41cf886d1902075cb71439fa20e13ac23a825b02da03bc311851b2f82499494387ad1292004c21e968d0afe4102144c6a704b605b40779729035e0a241cf96e300aa55521cfcc871822322c6418245108e12b2144d10704d3146cbe08c1714a501f61cf90f2805f1204262847503320a24a5781051562103420a840109d6138401780ef02da18cc03e8d691ac6359461492771a9900be017850709024aec62d89d1255e12044e8920f1136308c134450782da03bc03e81d784da096c0eb82d907261f4c62d845f07a9075e9188355055a3b048d6407d8c4601f428d80352f8100be082825b295e0ffc0b6848101de1eb4b718013005e320403e89d12a864abc24089d1241e141c0eb839304d101f652397030a365f0485d807d14a6570c93286f70c3e44d2282c505087d316e16c9261249d309e6138d510f8e234223cc351067e34c2144d4af020a066412d9729035e4b242068475082a100427582892aaa3cb416c825b0b12316a144c48108f218cc1d182d90a861cfc6428ce526be419c144916a990b0ab44a48289083e33cc6808c95183a292c683447984b65ca44eb82d91bd25b8c23c49d784b606bc0ac972901de4c641c982fd05c75b8c4eb8ca685130b8c8018289228501f6b8190bb0a360a3c03e40558afa015262dd729259204ac41e4c238e86586a134ca470fb6506c1cc837904d21f6c61190269897468422991869857358cad18d44984747ac05c8c3f2b46317203ed0bb0a36294c2cf807d2a5d30862a1948c983301240544199877e06620e6c94923d5066627581a503324c6451f82bb05ba04141b781cd081a012260bc04f00ed24561b292eb27161a7491745a58b4a18a490091fa80fb4a9403e407780ee00d4a8045078a0e1dacafc47e989fa49ca13dc27b2d290e166779073122a33aa0e8c5a90fd107361cc8389039a07441c2906f27890336a4680cc8b934c642e4883c8d630efc98c45a18b421ac2606c59f22621694899459f8b42167c89a4269a256442c2dd90e121a244bc134911497b742e4860844d20291ac637a86b094cb05740d8465f8cbe57da482c90514c92cf64828bdb048e2cf23afc23f0ebd01a6287806914dd302e33b8a28980f32849978cac98030b1c5694a5f94be37425edc90514ca2f6a1d8c3b1287a10ec21c8327054d2fbe84c845320112f9e7fe8ffb089a3f2236fcfa50dbd2b7e2d183d8907720ec3d146358c6a40b2532c24f15bd28a65148a648a73032c021853897bb52bc7cf4bd988fa18ca5eac36712e92f4e69a8d671ad234a418d8d40979b1a04ac548bf98fa31cc63c8c7f117e32125e5cdcf1082370a5e1cf7f064648aa5e0c5470a96153472e402b805624fa5dbd38708be528a5d7cc4b175e39325d9c083134d2ec632796dc904b261c4b9882490db13ac36045cf8502173c941886c975f312c63885211d292eb66d589531b792e466e68db70a3e374a1cfc39f1fd129e616b8a79147127be20c81b48bd717ac5c8422b846208aa4d0c7bb13dd260ea6f89828317195c0c5460b8aae2682153c0e3054d0b4e30582d294c702945314ba98a222522543c271150d2e961c2900c8da31ef43684051807601425d1c79d1e612e7e120933e87df0f241f742218c7e08825c8c7d5232d29760f98a5c971b1dac7934a2580862892115c22304552e1e19d8dd496f355540d7485190a237325bacbe91ca6573472b4b739c1e3864c198e1696e3148c6b14b29a93260cc68d4147828e0a7242bc85715b92c3e6878cbd069e2e0a584c0b516292c0e91b8b9095db19645ba4ae9816a31f225cc4b904792b9624291e705c92b76947841d2926)) (q (ReplayFast.packedGroup 6 0xe0c0b24c11983a04d46534c078b3625541534ac7958e26b20f1c7a50f3a154c0f14bef8f3a0c8c5144be78fb20d9cc264bad8d161aca584d2992dbe4f82576c69502012a4611a8539152200f49c64ab78c062ada56ec227046a06ca151c02300260a8c51c42df804e067c0c982de959b043cac54ac383b2547a34ac19f0d292b0604e9806956b0f0c3094ab18dba501234ac0270d292ab62008006952b10540034a9395264a42115c92900b2004411581f700b51f1614e82c127fe1f12530cbfb0e79019e2ea80671345291e20b801e947f119420e49a786ee269a256c0fb15a22cf20bfc4ad02fd269e9848ab509da43c24cfc9b3002a0074a92899492db2964a9283028f67161c2bf93ff0f65028e5b280a284c70af471a8e271c6e2d044208ce48263098c09840a38146082a498c9b311d3255417346439a522c9c6bd8dcb1b9e190c6d347ad91d248323bac3971d21047e08f8a808c0f2a943c042d3a88e0b4c14e45ff8c7e181a17bc7ad179a0bda2c2cb091a990ece01f81b285ef164c34087ad12625a04242899f23ce28fc1c98aed12621a043d69681090a19641d985ab157a16cc90c857d050a0cbc4cf8fa5083a269c8f3877f0eea16141e085ff010a0bdc4b6912323c2340251fc7ad2d5d269e3d696810b6216ac397877f0eea032c4d349d7896e08f24d3cd6718c238dc7748e78933f1014003499198c23a0406d8e72931f43cc85e912a92db43c41b182bc92c35bcc37e86f9226524c634087ad05c9201e2908d628f5b20ec1df80270eea16c42d5883b06ee0db49c981e51dda0e8a3bac6810c66201c3d680270b6216ac3ba893112c250fc1bb4961804e0db2498c7ad1077044400348078f5a04443fcc3bf000d1eb634096af072e18ca3d4c18f0ff11e2e2c0857d24cd1d9684e90ad21521cbca784717a4525234a1c471581660ae237dd40f0606008c13b46798cf2416a0b5c7b102d51bc632c82e68ddb49ec2108807117a4d82374c02705d51b16bb984e90efa1cba350c4cd00ea0d8cb22462d86ba0eea1b0c24909961b2c1b095168c4f1eec30d946a8c0f035c12383612d7e17f6b7f8897101e230caed80fa8bcf1f1c9a993368b9b181498645c98b921f1cb1545c99a1a1f04687455daade0512260c47f2c25051ea23814688d74fe466a8b7b06a6328a1fcc3bf061d0ef674c83e926190b8e1ab945e851304b498b4279853a0c8c4ed4129a55a4abc09481b284ef0164076425b87f213020fdc281300647f20f1c3270501075e12080b503c5050e68a814281bb321c63c8aad1821030e3e187c71aed012e262961300965c52060cfeb02f24242043d7d12c150136a2e8e4d0c3a3922025c6db167501262de8278804f52bc024804b004e1204043804d0182080c13b81b481830134043802700920304061825b132215744b680dd14490136013804d0091036637693188093012c04384150092120412d804b01b20574530800680ef4c4c4d28715159901260258087082a001c201840f08fe009c08286b100921ed40f78191147d012604380070096096c01381fb0c4e081c024851108ea120430086b1077e06e419d816d01de4d8c2f485ef0e22075c1cd8ad328ca146cbe090b700ed075e15d82dd0a6e151442582c91161071e1cb931880970444025415584d20a2207fc191038d01364c786b0809703fc12d847500960134275872f26460ef420e857d0b121744053404d8b92012e23a80ff09d6009c12d81b10096030c4c8858d0b0a475c42b404b804e03fc275825b0362056c0da836b2cb211fc3da86b1009624c44e1891d059a2fac8d5853a809703fc275825b0362009c0da86b105760b743da8481241e01348d383fd0a2205641b5833b251e4e3478384752cb211fc0aa801307c6012c0f287650c560b8c2f396e703ae09a45d6844d15290b8e0da836b271a05b41718c0680974ed43be9503294a012c29d42e38dd60794144876503af0e0c54c415581fe13ac12d81b1004e06d435882bb05ba1ed4240920f009a469c1fe851102b60dac19d938d1e0e596423f91d7239e269c2c0939303ca2ff4374876502aa0a8ca338269107505561b586eb02da0a24603404d81fe13ac12d81b1004e1ed4288815b036a0dac19d8f0708ea596423f81d902da1204077841d10ae489423597850afa161c2c48beb0dd218b4a52910720da1e8c762955b04d25da40aa804d17dd0716206800681ff071400381d7020a009c09f825b01fd075e23f81c5036a1004206810f004e4b24794825b035e0564b9480ef250e075c1c882d905fa17f417141d7804e096c0d792c91e5206d49438a47098a5ca40b680ef1bd2173449881d68b9b1314b7192e084f70d0c65c41c5804e09ec0e245c9804e09ee0c8825b020a071e0f7823c838b043c12d81c5081a06c40ae954e838b01241df8105004e096c98c836f0576057452082dd0362071c0e2802d080209ea1cfc78b0dfd06de19893af2731009ea57802681b306dc017c71d00aa4922013c111004e00bc00340a78e5e5fdc3624027804e103c08883bf020a009c017825b01b206c4947815d26320aec16e836f07320e8c05393e311de1f341f186e912aa20f456482a51f8109a6aad9629051a420435040278222009a053c3a30b9223bc3744027804e100c23a847f021e04141df802f0902180412d80ef04d2) (q (ReplayFast.packedGroup 6 0x2eac2e18359067e30245e4838b0c451a361d68481004e098416c8111021e11fc23a83bf000e105420683c30bee483c31992bb0ef60e4c1cb876b0d665b8c346861317ca2abc81046b399ea325c6758ccd13564082346c7532dc601f41ea86131426493c5588aaf09de24a4a12820d2036259c0ef8c488bef34ac68f8d5b1a9e321c5ce83570b86483c55945c3a35a0ab48ad841f26de1fa41618613051a4b6442245bf8286160218cd5f311ea24dc26687c310fa1b3418c91808b031904b3e449d8902050c1e54491ace61ea2244cc450c3a1eec99d4425877e17521e5c48101de1ce46438c7326e632221cfc7c1114909ae3c1839e8273159410485c4825f1a64244411fa6ba475c00980151f650466102811f297903060ec80ca8067445c224912b0066445c222844d0e924152019c03308223faa019d117089a40a402280332986081408f81488067445c84891d5089a40a4a638811226610342c0859d0232447c019868d025e438a019c06b224a030489981390676013c1f380330bee0f2c24886f3025e589c871826b022e46dc4ac8813103222a441c87e1125e170c2df84250d6a0fb43aa883e825f04bc24e8a5506011246892815b2c4e438c3598117260504e60da872f12c22fe208cd1252266046434581392c520c3487a9125094a124446488ab141e1e2c85f4811889a4b2c8144139823200cc0bc84a521fa04e208fc121023e544a2c6c7ab0b190b4ea618a24804b0094603423b84760b4a118c22f046108aea61822a8d2b530c34a462d849218b23f6c25d122914e6a618538896f089425b46e3a98628f2210c7d1084110de3d58bee84b71b8c12d40e581ca10da3f2cb3d0aae24123afc2450ebd0a9e32982a68e9b1d345d246d18a8e1b423d7d1a51c4119462068650897f5e8425f405f80be3d623d4c3ad15c516363d78ba283130d5c0c44101a986040222fc58d08bd12de11a84b68e732dbc0138afa88c3261cba144218e862cfa0ebc0d7037e10840eb8827117a236c230878d11f51c8e95c84c71976342418d8cc88e1f26bc6148ae915f51b7e3fc93188d930bdcaa44601a95e180234ecc2916e235a233ac253132917ae07e8811137112b66ab861d1cb104b612793a909590436a6a84f70b1e4dfc24f810d025917a68cc87ed1245153e387854f000d106e01e85de88171a04319810f142a547a1e7c04f0fca52e21dec7dd05b6214a1a7c3bd1712330c1a78d16877b0ef4a268c0e877b0d8c1a68bce875f06f40f043ab93b20baa1d3c28d23be4eca0adc6df093904c67188e011bd6221471740e184a626cc0428083032a08044ca40d981ee01fe03f825309d6500403b802713661bac0d981b52dbe1cbc94c823502b6057c0ac80850cca104420282eb05ca1f6415d87311dfe154436483bd05ae0a9c94d8b6523ce540ca3380d90aae121206cc39702da038409880d9235a5f4c87b41319a52372c6e18da71b9e152439c863f074e187453a40e182da038406c8dd281c346b471c40d9a232036418390b121be437486d90e30516579206cd0072112423401c904a80ff13ac03f871d13dd01fe275802700fe0f3c0da407f80fe17a42f7825309d650049a180d9004e26cc2758a6904a6020c042911d2ada296c36b8c0705c9036601389b3010a020c4bf8253032a542c11e407f804e106c1b5807f01d60ba203fc253045e08ec275938d00b6009c4d9808500ee500420d836b01b200b411a840b00fe1c8c2f485ef01da0b3c2a787470261036607182e880ef094c275807701b203840d9836b0be21ba2070c0d909d601dc4d980e1036a19d403b84eb01c203dc0da40e189d6036403b8235075e094ca0081c9004e06549a18a071fb603841c782d707563bfa070c4eb075e06541c88fdb01b2009c4d982eb01c217aa1d7c0d900ee13ac38e81b5072217c4ab640d989d601dc14d81b5010a094c03b84eb053606cca00872f253208d41d78395072203621d7c1c918310a6e27581c90536065446f869d075e4e4c1c782c70d610ebe34e825309d601dca00829b032a237c1ca81c9075e016c386871905a60e3c3d383af0e1a1c641698f7f032a529414284050d6201fcb93808514f10b4e04f82d28d3b13ac1b589b30d3a163c2c086991f821f54374469d8536009c275825300ee5004180836b070610445e6840500460cec37586e90cba11f4902899f0a22519452997c121764724152c5bb10e50a6e1ca84eb00ee5eb40ac815b271a0dac129940103920a6cb4b82a5071e1e9ca52828515cd0a9614d84eb04a601dca0097ad02b60dac1d794a5050a4c6416482a3288e2b2214dc36b004e0bac27581e5272601dcbd68159271a0dac129940103921f54514838f263203641528edd0d020f8c2db40f786d61ba203bc077027e04f40c888df11ba1ac203bc13f027a13ac0e483af04a6009c4d985b900360a6c3d48077248a1b749c483ab0e6101de1d781c905361e8412984eb027a04fc2dc8391004e26cc074801b0f5225941ca896f0d3a281c07b80768d3b251c94486990d3a0eac396496f8e5e4a64949894692cb094c1d781c909d604f409f85b9040e026c04f8965000d16e64d985b912dd30668c9838e982f52949804abfa37e43a2118c22d04622afa25cc4b90539259e84d900b213e5c344b346358c6a4092443c605152d0e2e36e88870716) (ReplayFast.packedGroup 6 0x18e44c68e0881bf037c23f8e1681bf351470480df0902386430f802717ae092c2ab8eb104ab11d45b940df890238646a280df1c12187c088802717ae092c2ab825509be11d40038e0f06da18fc0b48669047a072c7674a678c3a19a2320c47119e5058e36d865924fa0fd48f3816310ba5ed20ccc1990f9e190252dd6132cfe432a52ac769053929363f786c2947b0b341734a37a00e0acc84144f1a1da43bc27890f294632c9c6e78dad09ea370a512ccf31a06336427a8b04942727c480d4197832e48124ffcabf2209065e04b8099032e4a4223dc47b13e2114c4fcd131051643024f8d0290516405223dc47b21ed08a65c98d5304522c42130d4af04c10466a57811883f752bc0fd4413a95e104a086d4af021906a6a5781a8821752bc08549efa95e3aea25cd4af0971279ea57944a8b7352bc2dc49e1a95e2b1a070d4af01c1276ea578a6685bf52bc16f49d9a95e29324ebd4af15d9272ea5789d6937352bc5484971a95e25c22aad4af0aa91f16a5787c4936b52bc58442d1a95e0b4237dd4af0df5051ea57814684f352bc13c4321a95e0c82144d4af051103fea5780fe892752bc24949ada95e2a624d5d4af14612696a57926e933f52bc85745cfa95e173a34fd4af0d3d2656a5789f083e352bc0f84989a95e27e202fd4af00bd196ea57865a930f52bc4f34981a95e26024bcd4af136912dea5784b68c2752bc309496fa95e29aa237d4af08dd259ea5792f0840352bc1004965a95e2ff24acd4af289d1826a578608929f52bca1e4947a95e4ed24a2d4af27c11dbea57876e925f52bc9544917a95e2af235ed4af0d792456a57911c921b52bc5f54905a95e272a0cbd4af032d23fea578ed491f752bc5644725a95e1c9246dd4af1e5922f6a578aa0914b52bc51b488ba95e2a02442d4af13fd0506a57814080a752bc0294883a95e278243ed4af13110bcea5782f2858352bc160485fa95e276a42ed4af1289214ea57888a835752bc0d54845a95e217a41bd4af106d205ea578816902b52bc40a47f5a95e1fd23f7d4af0fdd20fea57890c8f4352bc3d04683a95e1a0a377d4af0ddd016ea57805a8a8b52bc2a2453fa95e14fa214d4af08510ffea5783fe853b52bc14e423da95e08f241cc1112579209ea578bfe903306fc4bc481388220712137d4af04de253a408ce9b27e2301473a47d78a460914a20925926b51ea66e88ca717962c9a3c5c01323b51dae01382e48eab00fc8e6472d859a4c621a4d2450eaa1f6439687b10aa60d24166938712364984b6e472d84ba1f640ae92cf06d21e9c39684eb28010d26a57825d0fb249141b487b10aa60b349c383490c251d564d9875500ee19fc1d14755936619fc1cd473980ee0e6a396d4af1efa196a17dd2cf06d21b743eb84e911fe1cb4a2182fb134917f6126863f01ae17f439e454fa95e153a399c7a51d951c06a5789ad22391bcea57825315111b560ae80188d6b2f8409a8db68d6705443e584c9122d0a6e17c829b06dd1a3603580068c8352bc9214325a95e0c92118d4af058a3d7498c83c1078608c430945f7a6320374172426b84d61d722c2c6d50b0a30a2204c9610811170e3278aaa8b7f094c12b836c8b7b500c75a45818d9a1c02281c7670ee2154a209c7330e6106e60dc84131819127620a8f708797119492641d1807607421d6c15128e50e9e3058560864b0984902430f85d6009c18741d183a23eda16cc6052a8909860888a9283f70c9479640dd877e07ec24080dd0c6618542e1847508fe044416c8007072e131420a920f18520f2c122807d165214846a841fb8902037431986150b8611d4087811105b2009c1df8007072e131420a920f03f65b8cb7c83a70b023d4a0fdc261020a120406e83ad0c660efc0888007082a1dec20087d305b211d4b48847f004e07ec504850309d9037608880dd081a1fe206ec3bf0222001c20a8401098a170c23a810f05b2009c24080ef01ba16f45c2873916f6190430f849d28da4f645d445bd81ba0444003841508ea043c16c96e304e616f40138b93172a2e2c161841f223103760888007082a13142e1847505b2120412580dd074e5b8c13985bd1a9634646a8934526ce58622dec111000e105408782d904c20eb41e186b2874f044400384c50b8611d416c848118fa33b46718c910b7e5864478839310ba5ae466240dd8222001c20a85c308ea043c16c8261075a16f420f93d901ba188cb718273074e17dc28f807d26de1fa455a45f79aba0b0c69043a78222001c20a96e30b8611d408782d904c20eb43e98397171a30a430985210fd201f206ec2d90b7a4f640888007082a441c20084c50b8611d423f810f090203bc1d38393072e127463a83cb01ba322463c8c2908aa1f1c0de8ddc893b146c52997c12176013c44143a78496001c26284810b7e12746578cf7074e32622dec111021e009c2de45c388ea11fc087811105b209840138481075a0efc0038415081a0f0c2fb868d0b861bcc6568cf5192e33ac88383a70b7b252499086b4874f107c9ec82c32e06146c85d85bd06820d6c1d346f38d1a0eb4240802704c20b64088810f08fe11d41df8007082a10341e186b30bed1ad68d685a502ee2e02359c6232dc608c47ae86128b871a341d68481004e098416c8111021e11fc23a83bf000e105420683c30bee2ee45c18be517da)))) (q (q (ReplayFast.packedGroup 6 0x15342a5977688571114215431d8a9a381c2a384711c1507a620c8411067607a44fc89ff0382113c104898e83d3120c19d9319072207a490282a9070a349c19f83591a665f0c6a941e9882e130498c831d08e6022c208833b090627fc883839103ae094c0ec8d6b03d2156c29789f112e205740af8a5f067e0d646f7455b8556124442285870b1e057483841e989064c640e38411067627fc883839103ae1cbc94c81e911820aaa0f4c31d0116076419d852f13e2571c20d898f03d22792297c0ab070a577a26ec9b3098f0214041896914ed120e2608411063a0cec94884c709ba105c24144dd8676104418e9291098e0e4490282a9070a4f72263d2050381120e19d8abb09064512260c2e5063b044406e831d004e488a18ec0dd0982043c240833b000e0c7420a802709020cec8da93ef0dba188c319876f2809130619d96e306762a5223dd0e908a643da0ccc53f03321b021e9c6fd2e05075e27381d6873b4d94bd642518022006c5d941f1849a5caa0ebc02708fa5c840eb813f027a09440f888dd004e11f4172425183ae06440c7800683af09445f1851108e20ce40eb847d04a60e441df81b500fe06cc26e8419046a05744d683131ba2369c6e58dcf1b6e370c50c87fe86273c2c76296290e6a5c2a128c47d0dd1075e23e877501b21b020e1ce6b028d070623d89fe82e71dd436040b188e2100c2028856815f0aec025400f801e09445d38d7b06ae3252007cd85001e360c0588c2d07a602bc6c7804b163a09445d387bd0a3e325403a91c31a3902c66bd804b163a02bc6c78251174e02c43168646816309445d385211012495cb0b8d1c815f003c6c18251174e13040258b1d04ca156c0578d950eea35ec6168d85026a1394c188a3b0a22075c6c640af8ab6012c58e80d704a22e9c23e8d851b221eec30d946b124a203c9fb8c94801f003c238847d1b12131c6c8400f9af6012c58e8d8f0f9634740078615073a362c05784c10db6012c58e82dd08e636440b9972d1b2a18e43e683f70539003e1288ba700962c7412383b7112e23e449c93c112a6144468e84c105ba1b6c00780b102e636543e687450f02195414e4173937e3612058c7cb00962c74057cd8901ae4edc6c2400f80962c741288ba7048e0edc44b88f91272254c68e87cb0a8e230c407882d112621c444783a5076a28bc5198d81062607643008d8901ae51fc93d93b7015e02c403681730fd607040e1800f11da21bc297460180960ed423982e6873b012c1288ba7163a0544264935119290c4e6c083b504a22e9c260804b163a0b7461686b3026a56dc45c8d8b1b1a144436d839d0e861f34ba1829d0d4e1ae435d86550626210c6c48d7f1b2231041f39470898f012c58e85fd1b090ece0af82530de60ecc92942b18832153a128c25100962c7423e8d8f049e131c6ca87bd08e636146c4851f0ac223dc40682b11a39131e23e8d8f098217c4275804b163a11cc6c28d8901ae131c6c187cb1a3a012c9db8b1c898f1304025836b072e5f8c003858501963254a518a128983012c58e82510982093c30044c1898e360c1288d9300962c7423e8d8f1a3a1f0c2398d851b1202dca3f880d11ee1584290851f09811c0e965841c8c5b01d464a44c784a2131c300c47d1b1d131e2638ba72b9a364a263c04b163a09343008d93234a225c4078d8512a64f342908513098e30b46c68d8b039622f406888331a3918066c98c9506b235ea2adc4711b11130661683d3872e3652128c04b05c9037e5fa97ab18b9012e06f804b04a2009c5bf82490902340c672899308ea33ca128c04b01be009c1e9847f04a213042ad8e7b0c3a11d4b928e528ab7130406f804b07a6180423a932f0ab64a2c71346018902187cb0544c18c02009c06f82dd00960f4c23f82510222130430f862d0f5e11d438147af86a250c2381c2510f925a84b7f88970c7e23e47278e532cee2fa2316c7cd09be1b6c1fb8007053a0ceca0444c18c021f3416e80df08fe044424083b5004e38cc6c28be106ba41b49e68511098a278c00387030db60fdc2604601804e037c02583d308fe094424083b526121ebc44a8921004e11d45ba863f266e5b1471b43d388fe12046c880df004e2fdc1ae811105ba39dc9e68953098a57f47348511000e1b6c1e98e7f0e060fdc3e684c18f02180459d43d38902272471a425184a209245fa404b81be0b7468e84c1190211fc2408d650f92009c5cb862d112e23e4124835d1ac6012c4cc8d688097009c24084751ac635946ab93cd07a6176402544c1890235943e48027172e3204316889711f209242608d6908fe358c4ccc9991a9913063538c810222130435c86bb12aa261c381c6b90d762554003871d27c623ea260c027172e09242408d651ace13043814a6985320ad21a9c353178a0cf45da435386a60d1c6cd498d8d6a310a098c1311b6d254614e8743129d037e06e80de8cd31eec4a84255914a23fa0c3cdcf2bf639f206fcd8301be351401384811c322f5c0c396791c2e092c704861f04a9061e0c38e1b004e4c242408e191b5a1dd43608e1d0d5e1874319802706ee45b20c3c027261238ec23f802717ae30fc2408e191c361f04b3c8e17030e148470440df9b5a351406f8c3f07460e6423f84811c32385c3e387450f9a009c5eb8669053a3bb436d8de51d62523a334c4811c32) (q (ReplayFast.packedGroup 6 0x3da4bcd8f7b08aa38ca296c0010a92151c20b84151d563de424a88b3115e1ff4475807b1eb62f347bd86c108aa1d4c29648e7af3a21be76185270ec622f42a6854908e211f43ba8bd91ef621bc7308e2b0c36398a45ecef50a9a22f4238847f1c4e153447388d715dd239e2a680b9016a2c4a45ed79d0002151c45e8c4903be17147ba48bd88ea151c45e8af311af02dc61448bd88ea151c05c89fc90af3b0c2a5854710ae22e46338bc108ea38f405a8b56917315342a5847f08e2313c71480b51691215e3b1854d0a92152c42b88b908e214d472d48b98a92152c2a38e83178214dc2398e3d1d1218ccbcf8e8490af1d8c2938f7510ae15342a5847d08e21dd412c86331c522974105486f8a6a072c12c820a90af144476187950a92152c2a38e831c7a2f040e5845508e611d41058e8516ae095cb968e1e8ec7149c3b148338d021eb23f5c3fd1df114be24182df115e14bc7d147639dd61d8c20683fd1e4a0b7c79747ad8ef615623b1c4111d451ba61fe8f208d934c8c7b3469189061d8a293c5271e4116ce34085798b9a0002295c0010b6218142d086308a4f4c8c0004495a9ae120c75e411d8d22047424a44d58b460f7a060c6e9285100063648001081a0304000840f1e7e10441fe8f2f0a4e135475e85b31d59149e78685b31df1135679282df8a96151c0bc93a3090503060878001081e030479b411fa502031c0c8819d0fe90306000840f081a1044060811f1e7e1a2c2a4854b05be1354a4d8f8689ab121c2bc42df87fa000208fcf3f00023af475b85b307fa3ab2060c0c1115220c40008411081e152c7598fa929720ff47c240c1800210342078f3f0a96151c46a88311f463ea437a84d502da5442000c52705be030401a80011e7e3ccc3d68f3a81831fac16f811f00023cfc2a485471d9a3dec7ba87591066239c060852a90673cfc45480011ef60b7c7ba88331ed21d64293854d0a92151c2418f6708ca394c72884211cb1149e3f582df023e000479f85271d9a3dec7ba8eab1066106c7b4483388925de2293c2df0a4e3cca3ffc4171d45149e0008f3b1e7e16a4227852711d6228c1ec47eb8fd6043c08f88328fd70b7c08f87eb0ffd1eb62d487ac8fd700d43f547ff821e3b323f5c10f1e7e16a408f80011dce3b7c3d6c44f0f5a149a3d7c09d0136215a3b1c4191d550b7e36482092a3e1b22102c043040a0b7c08046f9806a00ec74f43e1885622d41f046c9823e3b0a359c1071305112e2a6854b2be9023e047854d0a92112cbbd87fe8af315342a58579115e1acc45e8f8c8d67152c2a386f529ae133cbc48f848af3152c2a388cd11b25e4426786f51f51047e2bc811f081a3c8208fc0011e7615e479f854d0a961acc3648f21081e10447c68ebd009e0fb445788ad119a22dca968f9b081e5e447d4811f0cf211547dd46c987fa100c7bc46b38d660ff479f85791e5e1bd42a685490a96151c26788d523c6231ca9697911ed23db423294db0cf23d1c22a82b31eea13dc6ac46b39e7e15e479786f50a9a152c2a386b31ece133c46a91e3118e54b4bc88f811f0a047c33c84551f111ace79785b38dea152c2a3886e8af3000479f80390b661b242bc86b31f6a3e1c37484c08af316cc2bc8f3f0072000437c87631f1d1be62d4895f0072114c260889d114622a447594d71f021be42938f888df315242a384f70aca3902364c5b30072000479f8fb7113a22a433c84531f7e3e3c20c84831d7d19e62a3860108e238ca300c54d1c4d16ce2bc8f3f0b52257c01c80010a9a152420184011f6e18044518fbf1f3623ac229852708ca16cc7dd46019e7e16a44af8039000215342a48fb70d66228c7da8f9511d6114c29384651f6216ce27b8e2a8af33cfc01c979300023eac260889d115215e47c2840308023ea43598fa28af3535c24184339f52106475940019e7e102c2198f210af2000401c97931e5500062a6854b1dae5e4cbc88001006a232474e88ab080a0fb476845799e7e102c2198f210af21a042d4854b0b0e2f3476485b3082a100420b8ee31da2271c74e45b38a96151c17b86c91db618c476386f90c0a133c76988d523c6024a24cc4850b6613642b28c230931161e2a685470c0115e679f84331e4216a42a685470af2168431987530f5e161c300c47f08ea394a2c3c6050c620bdc20b840113a219e42a58bcd0b6611c42c384f71f763e2475c89c71ec116ce24289d309b215ac4b245a18a9a151c240860108e611f471680b7169515e63408f3f08663c842d4895f0c661d4c3d7877f1f3110ce20685b308163cfc1fe840f08660b6445c4433881e0ff42d9854d0a92152c2a387eb1f0e3b447c6808f0dea133c46a88d723c624ac04984331e9215e4aa587530b411fae208854d0a961faca6b88bd87da013c75e47eb915e22b446c88b7012623b43f588bd1e9d23b67a588bd8d021b223f5c54b0a8e1faa45cc54b0a8e3e6c7c08f950dea21be53694d690af3d1c0498f689067044474e466f8cde3192359c54b0a8e1aca3ffc5490a8e112cbbf47eb8dea133a3d7c5490a8e249c228970c8ec73edc374d21329ad1ace3b18fb68cab3a8c1478f368c5b1e542a48213043e1e242a3877523823a349628b588c0315342a3847d08e6356a2c3c7950a92084c10f87890a8e39046b78b5909563a32297c8cd2ef913062d394c88907) (ReplayFast.packedGroup 6 0xa2610f88c91156103c208849484b72324455800500024c8ca6b86911ef1087e002854d0a92152cbbe848f091a002c08a857707e622bc46c854b0a8e13440b680b081cb4ecc77740b180123e440048001298e3bd2002c54d0a92152c058848f091a001410f40b18a9a152c46488cd1156228c1f583ed0ade55ca047c57307bd002600480b107b63b0c04780390a9a15242a580e5091e123410fc00b0ae628841f640e5811e02c41ed8ec3007215342a588c9119a22ac451956907d5002605883db0002087c12d80090ad20a242b280e5011e3c047d182df018210ca058c001043e096c00485690512159c2b280e5011e0f5c761854d08ca4dbc43e8405016211f418283e11e023e8c7598fab02f2114c5ef43e18002002412d847d060a1594072808f1d860f847828fb508a65e021f0c0010012087c232825b08fa0c14072808f1d8615341f087571e1d0f86000800904b611f41828405011e3b0cbc0978b08a63afa144c4f726fe0a221edc08f043e0024761800108e211f42e68f8f08a6180212dc21f001200042a6847108fa173426d8e26843f087c22580e51d86023c01c85490a8e096c7cc8efd03be14a447588a307b5096e10f844b1d86023c01c978323c622741ed421f8012087c2998511011e3b0c12d84472f06478c44e94491d86023c22380090072000435387950f1e15341f08e271c724d3423b8e3484b700240478ec30a9a096c7ce8453063b11c4713425b8012087c2998bd8843f00242b2808f1d8600042a685490a96087c22384531f3a16c43bc8e651ca2096ca7b86db1329087e2a48e308013087c00485c50001087e0048ec3043e1204239854d0a8e314471680b51695087e2a68547063a38b42a3821f063a3b0c004847513e90c76000844b0b9a136a10fc21f08ea5e7210fc0091d86151c109c9fd1a9d0026bce80e5011e0f5c00086a70f2a1e4c2a48213043e1e242a5854700123d3422084db1c8238f40e5965313de082c5a18257063a1fc444b8895101e248423997a507ea390c72288750cd6545c262941c888320cc0004009af3a000400487790a55096e3bc85b1090219f4326867b0d7a2f34a844009800251a4bce84730a2207640478ec300021a9c3ca878f0a96151c29b825b088238f47218e4707ea00247ce934d0b46257a004cec3011e00e42a6854b0b4e130430e895f113a577c0048f8084b714dcbce84730a22151c2328d7101ca023c00086a70f2a1e3c3c485471e1e3e3c0608e770eb639ea072c08f1d86000407284b904b6111c229844b1f3a1de4261452b88e618ca261c2070a85096e25c825a8977232c08e44b988e203942a6847d0882389a225c08f1d86111c2288f988883023c7618001088e114c2288f9d060a3e62072c0e508820004a22844b258e0512225c00108820394a2287752902087627286c0825f49840eb94ee81cb15342a38e53088216cc26d84b9025e00042a4854708ce11a423280e5043a52a4a318dfa843b12e409980010d4e1e4c109821d0f12151c6f694631f4a47fc27f8501098a0b044f5833b1c8a47b45f240e588ca11a423384410b66136c25c8133011e0f5c0008547097652a427f850101ca10d454684c30a56112c36d853f0f0a00fc51f452b8a8e2a3425c8001284e1e8431285ad147d112e2a38e4500021a9c109878908962f92261c13300021a9c10987890a8e131416089eb1c8a598c5f244bb88ca11042d984db097204cc00086a704261e242a384bb098a14ac26186db1c8a598c2708be48a5711042d984db0a8e04cc25c84bb098a000435382130f12057c5f2966309be391225dc5490a8e12ec25e87a5045a142c73744b98a96151c71e4441897211c42a585471cce110425c84650002549c2d0444ba2fe598a220cec1097211a4233844102663b0c4f5852d0a56112a296c4c500021a9c2a482130f12151c7208be51bda13ecb3182c11c89112e00084b908d23b044f584652a4e04bc0478ec308a63e3c7d58f57023a2324455848308963afc6018f4289735e7409780012a4e12e429685650b435ed494344b98a5a4dbc3f485a10ad2159c42b937f06fe12e22d0c001011e3b0c2a685471c5a100c22985bd0ef218142d097a890af023c761854d0a662f6420185bd0eaf114c71345bd9d86023c01c8fab1eae3efc08e933d09a911060009527088214b429ad1f70802518a296cec30a9a15242a58e5b178214d445c44418002549c23294631d86152c2a3847108ea38f45ab80b5040e319a097c0010a96151c8d984412a4e1d5c009812f08ca11c4a318e66825f10f42bf812e888300048d992d510ae004c34c8441255e1b9c2de852d2f3a16f600091b30d324b5442b801308824abc0b486e7024604cc761821d0f12151c23384712e22504cbd2885d098a14ac36087d31c46136c5f285bd0639136e0478ec308a611447de44418a92152c2a3948d0882119423884da90af4b548e695ab072a01dc36044dba8c63a0a220c0010a9a15242a585470882397c72d93ff09b647da3b1c1f9047914b621e94450c110026004978c8a4f1da447d408f80021d8c4738473011e0c147bd8ec30ec6149c45e886f11ce11cc047825b0a92151c7378e770a6e50ca12dc5471c65023e3b1885711ce0fd47b38475136621bc7618527117a076477a80010a8e3dd47a697a50a5a49f412d8693011e))) (q (ReplayFast.packedGroup 6 0x294c2dd920d113a22a4a5b84170a350b4e259896e859f11c434c8301004653041c983830efa1c5c13c825b04e213143be87730ed20b3c4a4923105a6193437842d3898a1dcc3b4810d0582155453984b32e06479c35842cf887e0dfc2bf87c484f31a6413c8289060509e613c8289802a473a13cc3930b6a1a64138827911d209e434c830107260e0c2da941b0efa1dcc3b482710f62043478f870706563e5c0a5937f07d20b9a13cc699060216d43be87730ed209c442187b10f663c7a12dc1610195087e2a9924e82c31a641ca83032a4a0e5c1ca92d50d321df452c8227301e0c0c01181611b664a6c17f810d06560eaa0b0c699072a0c0c17f801d00461dcc3b4839702c23c4c1918279028e0eac076c2cf01da2b3a0b0c699072a0bfc1818161072e087c086872d066d087e1ca86990606008c17f8161043e256412c839704e20cac7cb85b505d6481400f4259858e0aa210fc39525aa1a643be8303002a007413886750ee60e5c0b886990606008c00a82710f66473c157894915765c0c6a640ed8c9a03b2102c32b0ba60a1400e883682e31dec35c86bb040a05c20c5c9b3108505c60c5821f0efa1da447d86bb021a1f3412c82390db61ec41cb877504b6001c20889491e2205c4878425b8316087c3be876911f61aec08687cd04b208e41ca87b10db60e5c3ba929b04b65c54615426fa39e0054a8142598f9a1ec40fc81ef04b204f409f85b9136625ccbf7812f0479096612c86db10a60414433800684b72394b8142598022006c00e85b929dd08ae02997848317087c3b483970d721aec0e3818b11f600241758107000d087e3b486b90d760b04102c1c703170aec16e895482e305c4beb4139859259ca09bc22f0efa082a097c191031e064c00340018002197a08ec001120504363b98a5482031df47a640418082473a058d3ef06aa02c41a4847918f60cf463b40e585aa184a060c8a5050902c663a8d2527de0d541a283491a45024e19d8de92e5246d2047c15d0de500b65528944801326cc35c86bb1086149c3b486bb13661ae442182c10faa26cc421829d0db21ec4340800920c2120420d800680131b642408aa30136277490295bf003d00160e589b680074c640c5836c8003000c792800108023cba000c0c100120014000803b0a96151c26a802d114605b40bc817b11b23a9c09b84ce805b0014000803b0a96151cacd84d4801310140018f248003000c00480010dd2531c7b34005800600b400287eb1de90016004800503ee023c01191a90011023e00481f7012600240fb8027272d0016016808f001200144d980b101ca07b4029896881cb00b4002802700124e5c058c0090002025c04c8a41107e46cc9f594c70f5e3db425d8f5081270404004408f80061b24000402d8012000404786970126010c95780b101ca00b43fa815f04065a7a016c009008626cc092812f0059039612f82592d3d02c6004812501ca02c40fb91a881cb00244d98125008603a4bce40b1801202c411682d2816300240008697255e010c26289cb107e080c25f40938012043c04784c50012039474f810d096a3c3c08e85110162024a08ec009098a043425a8f0f08e23c242278600821b039474f80031df21314004854d0a8e5e640868f0f179a2b040da8ef3019606048e0852b17d90436bce80031df2152c2a3846507ea3bf42228e3c81632a2c45a842a811f000c0588ef9080a023a072c003080a3be2047c0b100063be404784031e19023e0588e9f0df23c0404780e503023bca072c0010a92152c4a1889d2396231c247811d022a3bc4b4b8315063e0392047c54b0a8e023c26840b1816203060018f3708063c92047c5490a96235446c88c71146023c24640b1818202c40048109804e1b8a060c0b10012010c1158f65001102c675185a30a96151c01a83df11462364268816d000b4a04004400382720f9c00180b1083a0014795800902120304004803d1dd61b8ca5840c1821a000c0608f36821b02c409c8f71000a3db4004810d1d560b7c4188ef4821b02c40018f7929ae002445688b70f5e4812001c0031e76000c00480ab0cf615e4a6785870c5a032a001c4190005024e0048efd021a3c22001c0010b5a02c4002800900063db47558697090622b445b82051eea04347b480931e8e09bc36142058162002409c8f71000a3db433c82df08923bd47b4935900021a5c2d694a909fe14fc3614003800a000c10f8205089e19e210fc5a7006a2884241420580123acc75c810d1d5d000e2a6854b0b4e1114215800323c60fb444e960e8273001479580b11e42105c102813900021a5c00486c30e3e1c6c7b184951d7a22cc01a87fd0caa53cca98816d1e1a010ca5842058272000434b85d90b4616eca6b88a91216105c36186eb0e3e178432a8f1c827300042ce85ad02720814454889d12461ffa09cc0010b623cec0008009088a113c10f81391f31087e004810d1e6502c600085b525960022002c001090e087c00280b126463c14208852f1d6d02c62068005800a096c0588ef484b75df446488ab043e00147b8849d040b105c24a40b1843e00147b8848707ce002410280b1023a23244558483082e3aaa058c009008604cc00085490a96151c7a891b302464b548e69463016252340eb8e82843f001410f88c91156096c1448ef505be3aaca6b84191ef1) (q (ReplayFast.packedGroup 6 0x464a19ec083010a293a196c3bf25110c8605a88d68627310c56a8c28861f051471d9086860b59540a29086860718cc36e876f15610c065708bf717ae564c5f442f98832001a179d51d21dd0b9e0f7876285bf14941bd899b10b10b7612680d70f0e4e5216ac03b2bad0b4e88090ff21f6436450d90b4859f0ab492e83d0852b28dc8494291a11e4b9c8974289853a0e1c40a427999ca09debfd8d0084eb182c2b1426b87fa221c2c98ae504d62a5c30186332ace009c06e8271a7da0dda135c411000d096e2548d628137026c1d5421591b6072c2e74211849e17aa07ec0d501fa4d1c9ea420f8dea00cc8d141f788322a520f6c3831e15073639c83a283470a0446d838d23f900d601c80351f85065e3e587bd1bc5063e1cb818f032e26cc0d1829305e5068e19d818f02e2068a0cbc18f067605c40cb81a395620e5c472419786760e5c17581111529063e1cb930882df1d9c3b8829c82d7207c4119257101a1b1a0b0c27528f621ec4248290826313a41b489f70832510a095c7bb025624dc13586ff129a1e44ac8412b8f76247c4a5946e819309741b5922d1eed0226111917c8033097400c81b3046a018490a92b70b12174c2be934305b601ac139812b014e0154044857d0b12029c02a8ec51ba228646cd8dcf194e0d3414a401980ba068c0d0818f1366032400c8391176d03260d0818f00ba1d5406481b704fd032602e803f0346068412e89b301920b2c48a40c9807e476a04bc39108bd0226262806129464adc2c482cb2686097490a83bf04ba1314030840702560c4a030c25d02ba200a022c5532bc500b668b8cc3068632c2004cc1116fd000e34287d5032e000c24095250196277403089b30012001c20e870302de0114551857d287e1ca49c980c912fe0a142df8097047a0eac1b5816a801311cc34087d5032e05840018481019654944ee8411007a0c9420d80892ac600b494c89b512c60d2403b80091472540c002953925da07a41e88130832f000c030867303ca5b7c192816f883a16d438141618702000e0b08061081a13ac33b8681041e1c4c39387d513661c9435882db00061514399955282c31034240819713ba007c5d88481032e007c34289dd005a00240b094a5249d058616d86850d021f54016870b001213141cd922b130213944c580c7ab5247aa016c48113ba1f54397802d032e007a04cc72b154a1b748fe40658902032c343867707fa026403284730802100c2028061018e058416d97af06ed058624082db13ba2c7c1fd85d110fa0584bd68f0306e9058611a889e818f1ac404cc405155901962008405000e080c240811e80c312040308043080211cc03294df2a26031cbc28097013210a4ba3406588e61004030804303ee07b4115974700ca08d40c889e680cb120429c40618902549420280cf08e6018420097850b320024a5283fb1e0e5d1c3ea816108fa19dc14e83bf06da47dc93197f10cda0e6a030c48100ca01844ac94de82d319dc14e41618c120f2a093c637224d047e021811e822711a413b410f8b524832082c139102a008c12c896681db093c3e18075099a0d8c6b69459263a1e5c10c821502dd03965bb82e480a7039434c941b0ef6043c0b493fd00aa03b40298161020a1d5408981cd2c4a0f0400a81270366220a0e6c69928360394087816927fa0154076805305d64c64072847d01da1dec34c941b021e05a49fe805500a605841cc82f92b5e0414327810d0dce0cac4d380851471044e08280ed077e0c8c98c830f0c9e0432082c69928360394087816927fa01540768053020a0efc191825b02190416072800680a7044420e8113020a11d402996cb047903b6138877d0ee61dec0b487b3021e039434c941b0ed2555ca60839507260b5434c8301004653041c1871727fa03b420e82d3264e25246a68de91c12310c71885852e0620641b893a11c6503b634c8301003a008c914955701da124c20284bc81db044407696db075505a635d80e50ed21a6413881690a7e1c24341871d12aa5ee400341698d7605c408780e50ee61a641388169039a53041c982dd0d321dcc072810f02e205a40e683010ef61aeca60802307261df4138810d12e60bac239874c839b1aec07287730ed21a6413887b11df62e6a0b4d41b02221fe420e839905a6044c0828475060208ac1908730821f039434c87730ef61da42da8279021e0a24180410f82221a6436182710f62255436f40e581ca0b3c262869928361df43bd80dd05a6043c0898105047a05a41969503021a052c23f840d06fe0732072c2110ef6039413c82cf05ce096e33b82ea84230844b0380e5877e1a64b12812700461df41c9980f04221dec13c825b059e506c1e0896726fe09644a487730ef61da46a680e52e0508461678211072609741b292d5082e5ca2108c2cf0ef609e40b0869928361dcc1cc821105be0b9e086832b148e0baa16fc7ab0cee28f49c54211935606ac33b8ace81cb0cec47186dd04220f0407242dd908624c216ac88b04b50b3e34c8301059e0b4e089810512cd0b3e34c830100461df4914941b0ef6096c13c82cf1e46353434c941b0ef6096c3be8301004648a413c94c1059e3c8c1c9838323661da4be091c905aa0b0416942d58d320c0400e802301da19dc8c9856b09090b4e3bd93fd21761b0c2ce87730ed204342aa82d30946) (ReplayFast.packedGroup 6 0x13ac04283490be2265c16d864f136a1b6415182c7044e08dc16b42c78cca24540d9822f058e46cc41e42a7810a26cc275808305d6097448a80eb09090a8e15382a307d60e8206cc03901b111a6172803d0bbe10149c7442986d6105c39743c9836e528a189c03f092a560a184cd050e4617b2057c0dd015d0b9e1738928856f0cbc12a42779c1238dcae68e3284e3048ca298039029109ae1df908684b70b343094251862611dc23c42399e161264249420b810e082a115d45d08d1082e6b281f9810e35a430d8d4c83df359c5a98e7d1cae3a043698c608397401c186902c833303fc528413f88de087a09ecc11057903fe07f812f072e03fc09787751a02144c67f87751a0202bc58291bd03961d0c66c87cb05d64c6464087cf0c9e02dc14e84b32b464db49ca84c5112e0344407823d12b203e412981f916fe09c4808412f827a03fc13b81d7025e144466c8b050bae4c2423e8d030bfa190209ec0ff04ee075c2888be30722341c5bf8c81198e188439d84e5194e1314682828306b61ee43ae894b126e465426c8cfc825f11fc13c40ff81fe30742928d0681ff47846808c1d0a2211fc9668b7f0c8203fc2728d05160a08fc06b847d1a061f0431f84ab190103fe5f1847d08e22c1405a8a2481eb0f2462040e18072094c10587b5047208bc07040e9b06e03e2073c5d92e0608c42584097873212dc1d140599366094201cc13d027e04bc01c88df11ba0e4498c4039856e03fc097813d027e094c01381ef047a2374172803900b2265c3604059807210a40978253027a04fc0f7823d11ba211402c8203056e0e6c01382e5091e03fc04b8441285601f44cb8dd1194e0d346cd407d87da160c18489bc80730adc1cd8429025e094c09e813f03de08f446e88450406016424780ff012e110401c80e700fa1cd468240e7840e10a40978253027a04fc0f7823d11ba211402c820314a20adc25d407d86860d6465c40398f561e941038429025e094c09e813f03de08f446e884500b2080c52882b707360f0c24780ff012e1104a1589b301d2075c37580c904561a7c7aa885101ce03d43858199239e01f41c28277007103d61f6858306121a2c86280f521c901f637587ab0f4a06648e7838504ee09aa02cc13d025e03fc09f825303de08f446e82b70736025c220820703ae01645e987d900fa1e943d586db0d3e3d5412d90f280fb04f409780ff027e094c0f7823d11ba009c4cb82e480b304f409780ff027e094c0f7823d11ba0adc1cd80970882009c1728847132e009c09e813f025e094c0f7823d11ba0b9415b839b01fe025c220884701920f0c103842903ae26cc3d287ab0d3e3d5412d805912d25fbc4c2898f1901016602c854f00fa3202220d42f27150ade097813d027e094c1cb931911ba110207fc3bf027a04fc98c88dd01fd025e0f78253056e025c4d24429827a04fc097825303de08f446e80271f150fce3d28428866f0fcc19b44bb83ae2e4225cd1a3170e43c225bd2df0e4112d63278a3880f701ec952950487c31f341f0418386ba060a089c1d7188503b62ed80ec8207040c0894137844e04da102c79d040907ee11681fa88271b6420944a9804e12a2168c2c505a10e1e3048504820f041c94e4259a3920e1a04fc09f04b1043e240810e89671a6c25b438b86ce0e2a1e7c1fd12e10f261e483ce8763212c1d840018cc200020c1c249030512c64fc90f68953089c4dc449d8f9a181a0dbc15d036d09b613685c6833b041c48240ff833a03fa144ca2906560a2224cc309061a4212179c2f321ad12564ec89288927425487383071e15123e1df9702891b0efc0464483877e0fb680d83ed2059068e1ea81a2867b26cc19e808518020e3a23ccad7164911de23b831281730c8458c80b915ed11de19080b9161911a60268d5288cb4eec9ab44519382510410b89b111e5112e12793848893147cb4c44478f7a45da222c2450a461874533878d270510be6218145085d11060f7823c887f57544b644338db65e543ea83f711de1aec421829c85330a647bf41778a365c0c0bb8294885f1ad4843442b86ee0dbc12f8a64885310dc196441b8c3619a2203c1070195100e186909286ab168c1aa43fba7160fce97586e12ba90fb6184901887d71f343b483e18d7620921edc7a51e32196c19a42d3ad12262201cc2d3007240a451a9014879706440ce823c806b00d47f08031203906860d083f8814f15f42c486d9014d0e368e483870822469a1c3d01d006e4222135d7c12176294c1c285bb2819046e327864b0c9a4c44b4640af815e4c62087c64f0c9a58da05dc681090a105c2c9408d870e43cc80d97030d0202ec40990e908a2431c046863313a21dec87c8927113a22a48f1810f0b560bdc87a90f3082e10047ef90eb2a6652e422d84a3255e43bc44d8a2321d9043e340863313a20b64337863121da245c2fa842f29a6116c27784f12b0212c441d8593090902ee05d826b2e0502eeb8186810f5a43a480d838721e61144863808d14ae046cb8190f9021e229c40280bb01de1a043198a1518850e1e908970284d71a04206826a87031824b6e850486f71fbc9aa43758d0207021b8c50322dd0d9606e83650fa61dfc1e0867109090d965e68007081a0e5c065800713a21dfc242849930624b3444d902104c50d56a87940b09a90d1612e806115ba))))) (q (q (q (ReplayFast.packedGroup 6 0x75c73b824f0f96012c0f88e710a26158447e8899015e2d443e5886483e3012c0eb8e77137e39fc0f891c085d3062468142bfafca340a131c04b03cf14441318e7703ce06f41c98e0483cf02bc5a88d65016609040f3857b127e20ac26287c3101a39f407c836b0d19098e28880af16a202d42998e71037e02bc5a88b9f01ae098a13bc277015e2d4405a8ee083d707ac6b241f1809607c413bd2cd1ced07c605781f10a4209dc7028393265e386213bc521015e2d4405a841f0e8626cc0de96a3127e525c26287b70f961f0c4158e191cfa203445d836b08261164a3f86151caa10d42304249815e28520f8ca1518bd07ae1cb8d03015e2d4402580b71cfe021c15c885911f207ac0eb8e77049e111a0f5c859101e02bc5a881eb17ed06265a8804b03e2062405b8d6483e307c462f8b5106ba09343ba8e7f0f7e0eec44b880f0492098e2388e5483e3012c5a880b503e1092603a824d24f507c61ae8b51049a0afc5a881eb80ea03e20c4c07506ba39dc5fd91a4830700e49584161815e2ce20a9c7830f1a19aa098c0392399044e3369379073103ee2f2803908ad03be141813d212903763af875120d102460a28a7d210d01c61ad826a8097012c1df80271b6e33949e9804b01222f8406e8b4100ea01c471983971c721ef454f8e2f1fbe106420b90f122fe0f0cb5640dd81ba012a048c3bf085d012e0388ce5004e36dc9e98e090122120402584751c6a38cc8d288971186389c920939f279a37ac1f384c51f4a278a048cce5004e36dc9e980711c6638248d28897101e2f841258b412b9201d42888493012238d44ae818304ee29844f18133131a02ac7a697a48123009c5f080711c66092c6728db727a638248d28897101e2d0403a80ee80e333940138be100e2382423f8b41012211f471a409180ea092407d4071812211f40138be1048e339403a8db727a638d403884711c4e18fc93d880b101e208449281131c721dd4621842f03d60d9c0a78dea822731146a640fb9376225c407927b063903be2398492812311fc5a0407181de009c2388262804f36dc0488e37069237ac672833f004e38e40388e09012238dc0648e2f06d613ac6728d4d0692001c6f5806b02c2003c16d8e3501eb18ccbb7402780e238240488e3706d6009c6728a85072e36dc33f80cb0b0a5d446f5409199ca01c470480911b6e0d6407d409181ea138471786cb098a024471980271682339471c824f1b6e0d648bc40f5812238cc0388e09004e2d0407a8e391a9a0d146218039072201847008db7063637aa07dc027077e0e5c0658585203503d66a68ce500e238246db83590dd6097401380f505ca1a041cb83930196156c24740f599ca01c47048db706b21f4c375802716820244719824f04ba0b6c2e1935f090a1a3c0758e2f107e0fd4c1191e70a0224ba048c0711c12009c5a08ce508fa075c2738e35188611c41208e2701ae18fc0488e39015a38dc1cf8925101e161407d40ad86d6001c20c86c4812311f471a84711c4e18fc0138b4101ae075c621941f1a9901c60138b4100e20624048847d1c6a4d7cac9831c8123009c1da82eb1c6601c471b8027168209340c48091112e203c1da80ad1c6601c471b8027168209340c48091112e23e42629560815b11cc0564071876a009c67284eb092201c41b486dd02624914ba382e900fe41b416687db0e7e1d0c7764071876a009c24a8ce5092237ac23b875300e238cc8d28897101e13ac0138b41049a0ed4056ce27092651fc836806b01561444255858480e312440138b41049a2a0c23e8471022638d471387c92d42035cac991d1103a225c0f8815302ae01c446180ad01e911de6f58ce50922009c5a0824d1c721efc1dd8893112e21e4461847708fa11c471a8e272b26310440e828d07ce11e223bce391c6612640358476895700e43da4499804e2d041268ce5092238e43df83bb112e203c1da8493092b11cc1754493968249ec713449186a236da23cd47b10d638ba23bc02716820934275939b188600e412980772f5e50047008db71c5e527c6f5446f92a6307a228c2cb148203021f5c47313110f8611890ce871f0d6c878438b84ba2a6a108c0d70c7e08421afc039144d07d6681868106be340c0fa80031a0507d61cb838b077e0b6c64082570faa258c11990cf081a105c13c801f14a2305c0fa89a487170e4412b82db09220e2c36d899e86bf11f4681410f821e217a03fc03900fd0d162918450831333941af8e3682d701d40c4813502d5043e17e810f13590b1e01c97ac83df02bc5e640a997c611f40eb825d03662b740da89b303de02141a280a902720b1c48683a0858f09740d9815900c21f7c0da8add08fa07bc1a289b3010a02a409c88370112016c20884a117c6075c41f87a5104e29bc2a0877d047244646db41ef97c611f43ef825d15ba02240da8061004e17dc23884190c564dbca2d823704aa10e416b8a3b0c7207ba110c5851426050c6798d03160a30746838cfd0442331a0f7c4a108fa075c01386c10b0a07bc163834a868b26cc04285f715a602a2163c2c7165640aa163d007060e0c3480c8345205908de2758007010a08dc27582f8846f13ac00383492842020c15189b325325b7c39787ef14720b5c011822f15ba131c8dc838f058e230411b86c5054d0b1e1f083a085474d0c4da42378106) (q (ReplayFast.packedGroup 6 0x2b403880a701b603a46198c5926fa0544a3e88f51042307403a82e281d3006401280ad076a2f5c06e80c9014e036c038814501d204d46e484c928fa23dc4068c1126525952074c0710f8e0ed45eb80e906760d9c4ef83ad19fa37249d68d5e81d30ed45eb908701d2132411993d31b9103a61da8bd728fa23d447988f71042495c40680e927ee2b440598c8081d3085c10c818501e2078206dc145076a036c5eb40a7815a00640a28025076a2f5c05380db98ba373409a83bf210e4f4c68040a7819201c43e38025076a00645eb80ad01ba26cc06d8393014e03a434e96551ad24bec46888f7042e20349fb815281d301c401280ad019226cc00c83b517ae037406d8393014e4e7448880f50fed036e03880db187a03a4631873b0892012a074cc330f8e1b6c1da8bd70fb20fdc60e829d00ea4f4c07486390bb20a5c33540db81b60ed45eb81331b4e37840a78d41275a331a099c0710f8e06f449f804a81b70d9c26f8f3c819302b400c8b2701920d9c04893d31609032659383b517ae2cc41a08975012102b60568b05015a2c5459380190fb201c49e98391072e0efc5aa80c90ab24dc406d86dd141217bc5ee40db966e2c9c59882ff05de435a064c3bf2edd02b61da801917ae0094056807101920e441cb80db01ea147c02540f5876a00645eb807500e21f1c3ec8dd327a62a7c73684df01d217641088e5902c60b92074c4df0fb227ecbf1897481b701d43e392fb11e6246406d91c30095036e6b48d410abe012a064c39700e232046838279269d02b61cb80251b9a358c03880191a024f4c73d8bd501e900961da801917ae01c401280ad01922d541238d0700ea1394238804b067239643768e748193032403887bb015a009400c804b03f2036c27284710672355c6b0888d124a51aa06dc04b076a2f5c12380b71342139423883391ca20ae498d8518819302b40648391166d032658a80710e7611c4c188b470a2218fc24440ad804a0ed400c8bd700e202b453e80c90f76036c2388c4d009618fc06b861b183a4afc9fb40db80e20ed400c8bd7004a02b406487bb14fa04d403884711b86012c595863f1551032663181351ba502b600c8145004a0efc84380ad1ba64f4c68340ad877e00640a29087015a30cc9e98c1c815b00640a28025015a34a4038861d019102b61da801917ae0efc0a29087004a4f4c1a080ac819318cc0658585202502b61da801917ae08fc3ec8071160a32e436e8c8107420b9406d80b319fe2684915865919e500961df804b0eea00640a283b517ae01c40658585004a29f40488b15164e0d0430f8b312026128420a8302804b012c1da8bd70eea0e4c2c28025047e032c0a280ad0c8e202492b80c92c620ebc6a040c98096191c40488550c3e1c52056c4e5202100965788c290c3e307403a80e88033006427480ad0032075c0c4401986d601fc038801906920dac3ec8af1187231743e3824f05ca30740648393186630f419f813311ea158c262802482670bbc438887906225a143538a1f18b1032662e80a79852318c959934e80330b940538133019235a45aa80b31a0e0dac2758007003211a420c8a12814f13ac099802586d6001c00c841911de10a405386bb004a0a9a099c1d909d204cc00780ad030d04cebb995c70a220dac27483490192076415d8585015204cc0c6882b101a079c1c9877d0a66190ca15848283cf2d5412093c6819307643a980c90313061c216800e830f5dccae3851106d613a41a4825d0fb2138c0038083010a10641518471046e300411040c9869201c417282bb02a603240c38b4f1ac60904059841b0095061e39d81bd288211149c187d724da23c44798a0d142234d430b86192436220492b89190da2213ca42863d05e224020a9c0711902111468040c985ca1d4c0ec825d0fb201c40a98b4f1c06358c12080db016639bc4d08e53019203ac32c88271841054e17280710a460d243dd875306d609743ec9441088a23d447988f7141a284469a8b151a8221e448c89211a520cfc0c3959f06fa2ccc0a986390c7618f430c84ad252e03ac35386ab143e20d46af8827119e508c176830b22e60bca0c3c5d909d608dc003929907060cf2038c0af16a207ac62f8d031b9e0624038818706d6097c0f3977305f6571c6fa804b067e0ca20f3c18704be079c73f41878312340c6e781eb03e101c613181871cfa01c40c44263831207ac62f80af16a235941318e7f05be012a12fc263031107c67a2814527a609aa0c4c0af16a207ac62f82411c32373c6818351076e225c416818917ee09dc73f82bf04be139c0f842bf83d6317c73b82bf05d3148402542bf9c3239dc681918f1b9d09de0578d031c3209dc5a881eb18be09046e78351076e225c92380b5009509de0f58c5f0a4a012a131c1eb18be02bc131804b019609da0f3c1eb18be35940578b51068a39da038c1eb18be02bc02580cb00e2079c13b407183d6373c5fb81451e8a01c20c3c1eb030e1b040a28f45212907c60f58c5f015e2d449668a3b0a2239c4835804a83d702bc18e831b015e2d440f58bf703ae39dc12781f10a221ef42b088fd113200e412983b5057e39f4275940102fe24b215fc0af16a207ac5fb81d71cee093c0f885110f7a158447e8899057d07ae05781eb05d2386218eca151cfd07c60f8831b83d638620f8c0af16a2) (ReplayFast.packedGroup 6 0x7c2408149032206ca0a4c3bf072e1f3c16d8093021e1a0404783930efa5a7415580bb09c21632087c7cf01261da40b440938d0a043c1df81490f9e024c1df839704ba0b6c0d1810f0726105c48d926108be493a0a4c417081a007a087c093077e0e5c12e82db021e001c01f848107d504be24790cf070a5c2c85d410f81260efc39786810726001c10c839704ba0b6c04787cf0902018408783d504723744208825904a20d2c0b78846818f1f3c239895081270b6c06380930d6211f409784ed0f9e0264523412f85b61ac41cb83c10126031c1c987cf00ce0f5452340cba80e0c12049c2db01261a041c9808f0f9e120435883970ff211f493a9291055204bc11c80ca825f19dc40a40cb8e5e17043b290cf2ca9031e20684110ff102ee01497030609024e16d81c70289023e06782090902032c240808f01261f3c340839500061dd40e3820303fa07cc1cb95250c9e553c1bb8815148205741ce80eb05961314206953f013725e4063409384c253d2047c481011e0014065408f8f9e12043408b6101965494003839500061dd40e381fd03e60e5c262840d0c9e007c40a82cb12b21a1404d92170472023c2cb90ab28ea024c1e8409b8ed20adc086408f8d02485c2db87410e8626a491f91e680ef0574002818280b71dec06583ec808337e46e983431d01009e8f982c08047175401440058176094c02081c900b60014013803913661a040428411082e11cc56e84c7011e008c03b83910cea46b498c86870cee4dbc514833c80ef1a04240812e808301dc24089b30176010404d839705b60014013803908fa1a042088417083243c40308309294612c44ff81c1089e571c4c7409b882e026c03b80bb010612044d9808512fe0014013825300721a0456e84c703662904aaa91bb0ba6104448e8233025f0274ae383d08137105c05d84811366131c011800500722b740428027082211cc04d8681235a18ac25a81c7073501de00280270d02104400180f4800b009c05d803913661a040a487d500ee020c02085f108e613ac4da84c70e5e4a64208800300460dd40b8838d031e04bc0ce80050c5605bc640419d917e4464315816e8293052410a83911bd1052605d8253090206740a483c9270e162423986fa8293067402e80bb13660b6c6f48085029106760ce81c703d1067605d825300720b6c0ce8de883d3009c05d825308fa1a04240806b03d2090c0ae92eb0882259c2399636848704bc68284812572280c3e191c3108d085605d8253007206760ae93ca831f0b6c1cd415584720b0435f4027804e02ee23e86810902105c0c790f104860b6c12b839125220674154848f01760854b6140bb831e090c12b819d09024a4416d87dd07220aa4340848f0832104423980bb02aa3202121c481252253d40c7841708fa1a042398411048646b405d862b0a220234a324243a1e211f48bf82158d0e1064878847d13f63c420c7c4170d0a19dc343823f0d0e10442028685031e105c34084810cba0b6c12b839125220c4c0ce82a904b2090c0fa97e3042a07a2121c6850d021974a0390bb219e294cbe086fd054908fe98488e525321ec2020c4e10072020c0204233a1e211f4340970314b5088687897031731086616d825d0ab5085e1c1884d04030e0c0824191807e26220b7d7c12176433c1aa866282ab46b40e0843b09f646c20a4c2cb011d011e023827082231a4c3f7810d07860e6a07bc0390625036605a93f280d300e4b29405f8296008c02f404581fe02dcc14404195ba0eca00ac0d9008205642068411058e010400a804480831f54020821706d2302a022c4110faa085c020811106d248a4207840d239e475c394928f08e611f42bf84372b762a9a020c40f042e26cc02080f701b21f542088045008e00e40d28191264a03ec0a49261272611f429e83fd08e615fc0118945087a01a2022c21703de01044d980f701b2103c0aa8411000605b4375838d043258a42cf804507fa05ba022c76d0e4a4e343ea836923fa0b14022820106d61db441e8725251d086610b80d906d60cec288847d0f45055627580d907fa055401c954682ab01042078217136603dc06c8411251e000c1c6939302aa16743ea836906d60cec288816d0dd611f42a1825304aa1e8c0b7d6292116556c13492aa82ab0104207821703de26cc07b80d908221f54001836b067614440b686eb081a4c948eb939308fa0ff41c68011128a05543d140f78e1a1c642da816f0fde2304a52859a81b303dc10b4041881e010427581e4808316d410b871f0cee1e9c9928041239e036494780130efa29fc2a185410a1e11c44a34217881e13ac39785b50ca10836a3c830483ff4b7c1e6849c81bf051406f908683f3187c12141f1a25a409c2299102828f27840a341eb8c5e3a2c28e41e797c204d462141e1a8861b74017948a837b00bc398418d806646220c4c61b08c9061e01c818e830b080c4eb41818e8e29c2098c1312b55044602381308177044415680bb055a0834302841708e60bdc318416390c243da0a9c5cb203505469fd93d303fd053eb7a90f8826701d463e412d8c220fa2077c14501dd03d623d901a8037006c009958281e302f466b40e98a36433c0c09702805f106454a8685005d02b631f80ac81b70b5484440c981ae04b2056c7c10cd5029e1758019819200941da801917ae))) (q (ReplayFast.packedGroup 6 0x406009872e81230814ba182d527c501a6bee96190f22141a02fc53700d1015602a87cf011e105c00f86812612383496493ff0b8a252421e84390236017a02ac6c1002201540a2819b06be0ffc090875527fe4c1c41e405588fa001c206801f081a05140cf92610d82023c02a93ff0d02024492782c508a20754239877d2ffa1f6c4a48a511a990246360809100220e62048c08f000a060c01c81008113004c3e681fe80271df43b487cd03160e743d8817f0d761da40c588fb05821f3414e86d902e20e741c687b10db6004c02990f10122022435c92af24c2055c08790f282af142c0c0803f2519043e0b880130fb502260b8839d071a1da43e6818b0f6223ec14e86db00260b0402990f101220224b9386d921de06d487890d7256e42cc50d80cd880a43aa044c171073a0e343b487cd03161ec447d829d0db6004c160805321e2024404481b50d72308c285804b0d6609bc5594091828a0c3c06f809126fa421c8d281350756224c44b889117e221e441688552d0a0e545cb881b01662fcc14c82b480270e743b4818b05820c443e6829d0db623ec3d8838d02e2055c3be97730ada014c1a982232ee60514025951f1566473c137847102c6004c066843b021d055e3b487cd03160a7436d88fb0f620e740b88161187e379470982410752055c1d697730a66012c70a81bf08e211f4707807101ae18fcb2543ad91ca0c3a0c5c6b90d76062c053438d871a37341ce8dad02e230cc257804a871b05c4619839d08fa012c15480b508e20e321d5d67117890e760088018872b2f4409a8c3c85a705742204227844e0b4a049c28b0125036612080d8863b17c41ca42038f360c7208fc203023d040e050810283f708940fd436580721a5206ec16d01b90d2e143911886832de400f4329aafa08e2107c6a7041d0c763d383da85ef00441de42d98652547a12fc039073905a63438168848b0914120825e85630b3414440e580b60a1c206868103de13942b28bd909ce1dd4a8f80e506ca4c22143c59300b5030695b928d0181044e998947c80b7044c20b8113082a016c102c681014d016eb40868104921a049078113081a5a0420581ef00ce0e4c02d80b904a20d541ac80e59566012a02dd6810d020a1c48b840b022613140f781530b92100409f80e5040a016c6518c75193e32b49b48c12850f1a040e9c3410bed044e340863310661a040f792bb05ee19bc18e81d3050e0c441cb951f022609441588dd082270a1c34082f70cde20cc0f792bb063a074c16c920f06ce0ac4089845d204d044eaa8866d022649ac24142b18696164479c42878d0220cc0f782f70cde4aec18e828703a70ac439740b98172310c6a980b303a50c96884830d211106f63ec81bc82672f84099812e846b11b4b4641fd83560e5c00c86c083570efc00240eba18a0acc80c40db93da036a04dcacd064a0efca8f81f30406000c1d6809b03560e7204dc3ad159a1a1c1d586b10c9e0b7c19283bf2a3e07cc104820303fa07bc11a84a901d613142068f0701350eb6566800323b10eae23e8acc873f08844ad8e6c815f26cc4e6405b815e016a0c0c9b30301032605780c8804b02bc01240dd815e0372053c0af014d0e2e4d9838a812302bc0484019815e006211bc0af046d0b4e05782d2872b26cc21940b9815e02e2128c0af04a10c06057830081cb02bc072411f815e047a17ac0af05e908a60578228871b02bc5184213815e084a1b4c0af28410d9e057858486bb02bc3d44355815e1c3a1a8c9b30e010d264d986d4868302bc2e14339815e0eaa194c0af079d0c764d98ab6863702bc21f4317815e1f92188c0af2d5d0c2e057875e861326cc2864095815e0252182c9b311610c0e05789ae85ff02bca8942fb815e24ca179c0af13390bc605789dc85df02bc47042ed936647c20e7c9b3039d0bae057927485cb26cc48a40c5815e0312171c0af14f90b7e057952485ab26cc4bd42c7815e2c8a15fc0af2bd90ae6057958a856f02bc96b42ad815e2b82155c0af12ed0aa60578b26854f02bc59042a5815e2cba151c0af15b50a5e0578afa84ef02bc57e4271815e2bfa134c0af1601098e0578b1484c302bc58d425f815e2c5a123c9b30b35090e0578af0846702bc5824221815e2d5210cc0af166108560578b52841b02bc59b41e9815e2d320e9c0af168907260578b2c838f02bc58341c1815e2c920dbc0af15d5068e0578b0a833b02bc57a4191815e2bda0c7c0af15e505960578b3482bf02bc5af414f815e2bba0a4c0af15f104fe0578484825f02bc58841298c3e012a092d6e3005e053c7f7410f988e115496940bb824a00fc1af94b081270c5c02b804880cf02bc175401185b6024c01783bf08fa023c3e7868109020e4c0298769017605940338011036e4a44154810f0442501c8d8812e821f11f4276401185b6024c02983bf01762ae41c980670ed205941e0847d072e1f3c00393df003e04fc309821f03a6004436184ed24c2234a05dc681012600bc08786930f560efc1cb87cf05b60f041ea876907261df423e808f0176261ca84800708220524a848128829305144cf8149060a2e3c106414984b205bc2464129800e12044d981290106021453887db131e1c3c81340bb88e6043c049858d0d02023c1df839705b60e4c3be87cf2d3a0aac05d815f07820f5434986c30b6a) (q (ReplayFast.packedGroup 6 0xbca008c00500be204c00380030d02252400f847d002213ac1b880550b89004600180050d02204c4a4805f000e100423e807b0dd613b40088bbd0a6a1b9c0cd82a080230044360407b800a01e4047828f1026000c340894908fa197468280130a8607d40478079051e11f400180050d02204c4a4805f000e3414009853b0cee0b043a586870e16262c262801f0bb2250403d87e6811f001440980030d021a140c64079800a1a04001805f10261692032c0030d0205847f6405f8822012600280030d0200d688c804a800b11cc002401d810a020c0e781030351001601a801d00be104434280050c560124001806500f2012c559936f0fd21a1c0b48551065620f203ccc8100060dd4025406580920074002847d00be00d42088c811852105c8788685083e000c00882db0206019450983750426352c6aa8a4b1a31019616d87dd00924e1c02e816700f2174c1c089b517321e84030405f806a105c208806b08fa1a14002801d0092107c0588c290fba004416d82450206019402f811b270e4c542e983dc80bf02c4001805f1ad60dd4bf187ed2d85019614b8c7f01fa31ca02fc00314260dd4128833f1a6500d600e81c5003a007c08d8035000a012400380b10fba004416d807901264c54a03891b2bf2089c4f5403588fa0074024805f006a1b74409801f000e01e427582db00c900d6342801d000a012401a407781fe025417d80b508dd00d623e80030d0219740038c29098a103401a8c8102a643a410982510172241c87b80f50ae1017e23e8005003a0124001865d000e30a4206801f02361a1c0b48951129e4dbc3a78ab3011d0016342801d00be0014409801e80bf012400e841f04e6017c002800718fe13141618c7305b602c423e96b480bf012400e800500061a040a9805f08fa001c262807705b602c423d932a80ef012400e80050cee017c343827324b6107c0018079263201dc00882570316024c309942526de3f7c5598132812701e43d8860d182e4c4421e405f9026007623e83bf0d62193c315801d230a18340b4879d01260b5c071843b045e1a1402f80a12a9e0c8c41e40a18c560efc358864f003a4614306804902d21e74049833b0d0223ec0e681bb2e85024e9ed837680bf000c02f832d07360a6c1f9401d823600743ee83c505b6078c0fd8609070e043a00ec11b0c564c6400e837706da1f5405e401d82361a04050836f003a029493984fd24b6251c04b401d81420dbc98c862b018e1b644e186d701260074a95883c818f02841b787d50236253c4a8922b0735028698c862b064e0c7c13e809302d2298c41e4093a4b6094c22840798502192413f4065800e13147ef96b505de01d458140558072094c1a040498006110c0248093011a01543ea86770d0a4c640328417046e08fa032c04908861a040018685217601543758093083e1974003851b0c4613142f1890b121e22a43fd840114a6013ca99840d006a5f0454e807901fe011405b8a5105ba019202ac0930092110c001808d261237a405080071bd24c2403b839907461d140be87cf0d0211cc23e840d003e015408d8289012e1fa441e40a18886024c03b804907320e8c3a2817d02ba0214041821b015e031c17680a106560ce2049c0490886000c340865d0d0a4c6485d8093082e10140d083f908e610445298259010a020c0d381952f8216ec0e789d510e606a421e86eb033e1afc02981371079024e024844300064c64343867708e6024caa7837707622f0c1cc805f0735024e22180490d0a4c64343867708e6024c1b680bd87621ec45e187430735024e23984eb039a031c048831d0db2005453d841c80930b6c35886850022110c0018681011a11f402480070c4601ee34080030a3642ec32e840d080200d4be0910714a62a7403d80ff052a130c528404988861a0400183c10d0a42ec23e808d05b600443ee81ab0206101420b84730822294c86786fd009201744da821f01722ebc9b79026809319743408003217616ec88390cf0dfa177448591cb115205bc331838500ae024c9108a0f00920c0c68284a3062a1cbc9f59193206d02561348953038d023e502812e8007000c04d81808007026c00140658aca3372001c003019e001c0478681081a1a1c33b801f08e611f403282f105be02f416d839104ae087c927827f030a0a248b7874905b2268c17b97290b2e08e40a685091ba2121c04a80c92b52238a064c6811fbe0f440df8be119461a846de40bd800e103400f847d08e61a1c06784c526320b2c0ea826d017a074c9268609065e256205ec317011e02ac1638e23032e158c06488fd01e202f4a728cfa83ab0bc42398007081a007c34388ff0b2e37a40e9c00700961034340874907a106fe5df82a500ea32c20b0c1611f8502460098090833f160c37a90ce833713e40b4418b972a0b0c5c5416f84b205ba0c1cfdf03023f7c2038fdf080a060c09f8417031613740e9896a83073f7c0c1818b803648120c1c1d72a3d0606002840682ff43a42088fde82e31134218403783be00dc27941578e7647d2097cd4f1aaa04bc50086451a7d047e025811f03ae0d9a08fc15709ce0a1c08f902a824304844a44157823e055c273834a82af16bc1fe803309ce055c991811f203e40b400680fb81f6408a0b0c44d1fc9055e143811f024d04861df92870efa0732087d7b10479) (ReplayFast.packedGroup 6 0x2c02bc565000d007600e801523b100760118013277e1b744ba8015804614cc00a847108321df400585690aca016402b890d1386007404d8411011500769bf8439025a007200ac023012200542b281b5077e10aa048c0230ad215940d88057121a11c442d815d036a1074388954e80af015c01180330aca1d24045c34b0095015e06a82c9004615a42b284110362524c32b865302ba14cc9c68817036a026c00a80330f561df43b6830507c6091c35289ad072610aa011c023007711c4072402380461f4496383f923b213940488be30eea008c3e892c7028a10aa011d2cd004500de975938b00a64b7a011c03b0046103c01b9309081a2f8a01bc0130939008e01d802300320542011c7d10eea008c3c0804b2a3e11c45c64023807600dc02980230eea1f44b4e951f08e200a4a1a83312a0608b40a584391292238a01dc775085e547c4098ab2806f02243e892c708e200dc3ba80570ed200a447f87f30075015e3e892c70eea05140448471006e4b7c210894f005200342179087059e0024028840f081a43e41078b5c80a3588c6e8403780a21f4401b8225065e08b43b4825b021900de01b833500a6014623887d10f021dd4409804b2a3e2e3201bc7d125be1b8436e86e501c24f7c963877508e200dc01dd3ff085e0f449268ab2806f1f443ba930904ca0e4c168814d0ce2032c471951f0b96066200dc0d318f9002e208841708120a1c606800d003644948829091226600dc5158a1d2da605ecb728405113a002c08a85770d12447c88688a929f9006e2088417050e1cbc006801b064a00140258453089e0a443a481ca8037105c204801a806f4244186913280371cbc6e8400d8176421c035817f0076105c14390f70b4e0f7c45388050036060c1eb80f52036106487a840521d600dc3538add0106021444e91dd11420f1c00690c70462029402290b304ba01841e182c904ce015c1728ad30fde022c08587e1022e435a01bc4190176421c035817f003605b401d8417050e43dc2d383df11462364878896109a602ec843806b02fe006c0b690f907ca435c20b90f1080a43ac252815b21dd006e035801b0306406a00dc06b02fe02ec8438417050e0f5c23d90f100360bac02880cd006a07f40f3400d9226169c01d85f90fc6482c01b8a2d056653ac314866103b600340ab40cd87ae11ec0559087007643dc2d383df1146236487c80cd218e5c0c3f18a2d084e20a409a86af09ad033611c81ed2ab1014620b828700d605fc1eb847b015602ec843803b21ee169c1ef88a311d643c406690f900a243cc52b8759026e1ada028c06b02fe0bac87890870b4e00ec1ef889d118e228c48490f901e643bc8f188a7027601449828161093d014687790f91e36421c34486a3092e5b4c0e890d71b960144417413b82ce43ba079d6e5175a132c4e240cd882e0a1c035817f05d602ec843803b21ee169c1ef889d118e478c878813b02d243bc07990d702ea0332079c4a701e60de43f190c682d34c5c0b097f082770f5c23d9087007643dc2d383df114e201487980370276431c08b80f321ad059e24d93f502c313bc0b890ec81770c4c20b828721ee105c143803921e201ac0bf85a702c20f6444e88c7080a43ac3aa90d702ea02ec877416182fe0f5c0c180f482bf1bac58783630ec1054e3e082110dfa07720a6c35501720d64128414380722d9a034c10317422e742ed824f00d104fe0388e591cf645d411041378a6213345f04129825201c2099c253007206ca097c12f127a23e4ab08232825f46542c08cba804b09ec68240038006009200cc003003101c60018070814f000c05341278006340a090c0030491046e001820a821f000c115410380063592061c003018503f60018f44809b000c02640fb800609d2078c0030601038600185f281ab000c3b540d3800608a2067c00306b9032600183a680ff000c03f40c780062caa05ec0030b9102d60018142810f000c04340b180060ae2052c0032ad902860018d708133000c61a4097800636a204ac0031b89024e00181c8811f000c0ce407b80062eea03cc00302bd01de0018dde80cf000c6294065800631ba02fc00318d901560018dbe8093000c7254045800617da01ac00300cd00ce001846706fe14cc09f401f81ae4fda008c003027d003606a80d3053d00162019134800700441df801100060db400f84c506ee1f54342943f00260124002864f06f50016358801080070044358800d00220efc00f84c5000600141d181cd250e0382002c64f001a00142da87cf00262932002c04b0d020034008800500060482006c00500061a04025911900be012c002806507fa012c34280050d0200340199130801b011400883bf00be007c262803504be553c025800500061a041468bdb063e003405c86f52236113489a400d803e131434280030d0240ac31a902d203e374400680fb05c1011600883bf00be007c262803504be11f402586850676000c68280770c6900d602f804b006a000c00a801f098a12ac00883bf0d02007c262868503ca025a01ac00500061a0488c401f800a1a040018035081a012c00280030d02049a008c04b000a000c3408011235a103402f80068023001402f8079011e0a3c4098007098a007c2ec847d08e6000c34086870022273c37b8d0509d64b7404c86dd05b6482450b8cb7008a)))) (q (q (ReplayFast.packedGroup 6 0x4a6c56c406380460aec03b801122ba44ec8b485a3299a0f7a02cc07707a642ea01ecb5b10aa29a201dc093149226b2019c00521ed009e038899104290046008800917b200d4008803b000600f40198009004e0164bdf906680b3103401dc0590076001a02cc03b046200d401986a7007a106403e800a806700cc01dc03d067607bc02282c500f500ce01d8011001208c4b408011001200f4013858300f600bc85d932300c6433c37e8059007e00d407b803301150166008803d00e603a499a804e807700f402c80950076160c34c941b002200d40228265059a0b2c2ba9192807700ec0084095802200241c182d12b65016600880930012221402c40638012087202cc001007a08c402c8295060e01ea02cc0eb02c500ce1e183bf00b2154c01983bf050a4adc78b806307160b9a036c81114a10046008840501622ab2008c0270022479c022403d80da00f40c2803500aa0efc20582df2a3e129c1cb80010236058a01ec035012a01b4017921916fa0f0c1e083bf008a001c4da82cd007a06b43f782bf00c2030412a857d22510256a63806d806a01145be82cb01360f0c1e0806d012708e4000409196d20d8c634408796da3092036c9670561017619d806c8087017424589db015d009e0138043010e547c09086c0810f00d41df8043010e009c017807729ba01ec20b862301221b04943800914a203fc675818723c1024601a83bf00ee011416683c3078205dc027891b035e4b24aaa82550afa1da435e4087804e00d4021802f00ee53741df800710d20f8403d90bb0dfa021c05c81292055021e0fe8034804f00d4021802f06d2009c1df800700ba26d2013c03500060da40218013008a0b3403b94dd0e16009c1c3808700f6294439f80030026050c000804f06ae09e2043c71f002601dc16f8b7d00aa129c000808702c5022600094250a29010e021803529ba022403ec07707860f0402282cd05960ffc03e408b80ee02e4087902a80fb01ec19d8001051201f2044d4dd00ee01ec2c18295061a000203dc48f006901de01d805a8087027416f921d26b2010c04d803507860004144823880db01941cb80190d8101961cb800116fa0194b40811b00090196206820916fa0154000823903e60e5c12b82df2d020c6c02591f90b1e27a202ac3912a3d01466178c6b279e0192027c2bd006900c61ac81268043000c00486c101dd0006038805108e200046d680031ba202243dc82a90012012c0638dc301ae18fc0678a8f1866075c5da4001800200c43e4804e8003225c40782a9000201440048021186e370406c84711b8d00860288895124200c400080551886189c010405580620aa49d5804a809f2194154403180a20004154800900ee0264238937b012a225c40780d900a900862388c3080030144238805103ae00240008bbf0122371a000cdc300da37443df81d9055209341d280d7011618fc2ca84f510ca008430e861b112e223c44a880f1186248493d9377188202b4018804f017e53442dd880111520fc4365800106c101b63df805103ae0aa427294890a22024c06b807b0dd60aa412683b508ca01b430d846a81270aa41268095031236d2048cdc100a2002403b82a90bfe17f46e8833b068e13940f08da480db0aa43df873d0bfa564c40e8a43148a2f8403a806c81171efc15480d700a2075c03dc07b0b16049a036c0d70c7e1f2412683a5112e223c44a880f1186248493d846328d601b42dd86190c2e50442f087371216047445486cf07e1022602880091ba5016694c802f140d01460288d2880af1b341a6805680531b3418a86eb028a00a41b98705210e176c09e40578bb61c12028c2a91b9a014403882e9122101466e68051006a02641cb807701260e4404b873b08960152028c03500ae01440db83970549014602b803500b20e5c6588057006a01641cb8dcd0f8e370405b8051177e2e448e24051806a0efc1cb80571b8201446e6807f172237442ed81f880b300d41df805100b2304c6e6805b04a2547c4f98c431dee07e430f828f01cd016601a8057186e37341e183bf00b61d0c128951f1886187c8238c1300b214441be828f1ded01663c08089005e37442ed902880af3734154934f0ea62e42028c035077e3734125824f0546024c0db839707220a94153861d04ee0144211894d1242199c03f8dd080a30a946e6851f038100ce36e81bd17cd008e0068fde803b0aec022401580fa0232004c02300124c840118015001214cc238811f26fe1fa41e540158046159400a80090a6600cc084841108e200743ba878b08760d2c6a6403380ae008a00ec0232422008c00481190aca1dd4094877d01620be408084b9017240aa00ac023001215942ae400980a20efc028801d002a008c2b282870012012c1bb840f0e22026c486803317010146004801500461594843805126122394009984680a3008c00e8419002a15943ba82bd0e920d9c5e340098046007420c80150aca1dd402582e30012014402c82bd0e920c845e3405988e21dd417180230096159471d808b00b20a4ca45408b85c638ec984805880a300bc00e400988e21dd400a801d0bb20cec04882e301fa03c400c805101162104004408b8116370a048c33b08e21dd400a82e301fa012c71d85fd1b862fa4045c1351899016607e800d21e23f7c2fe817917d1007600e80230efa) (q (ReplayFast.packedGroup 6 0x20c030815d006e005e00b8203007a0e82025c035098a009420b802310da246cad6884721f1008e0099407004601d4034404780ae34f2014c0290069011637e91308083474c889400f9802003a01fc237001d00f619e800e806f0d24007402b96b6003a010c0e3001d007e0018172803301c46148d671abe358c122879e802f00fc098401380263404640803516fe007c00b84cd0079005e00c8d04802700d4001801316fe0084044817305065a0405a83bf22d9004e01a839700260efc640801f00520402009c13d028a2dfc044826a801700d400b80b30026002c0ec951f00b602848154013806a01ac00580b3048203e41a2880d11ee004c07d80c9003e07643fb8405005607ac7d2834f077e0032015c04503b2021412e802b05fe031446e883f0bf500ae008841910ed004e01a800b03b2004c022808504ba0dac11b8c010741004e01a802900d602cc005801103b2041c43b81270fee3bda005c035002602cc0ec801707260efc0058001077e0f043e98b7d007e120c100942b0076231200bc01f0ff1004e0588035002200bc00f8007001a01ac0598ac31426016c3b4877d00260e4c1e0804102724a6c04f810d0222011c01b8083010a01141a88f83024e341405e801706122ddc0a98de70056145c715404783b20504562804e808300bc00f90cf00b2341201dc00100224bac0ae82d3066e014c17f803a807b0efc1c7800080530efc0fb402780720c4c0034025804a007c273840d00721e2c02d8c2906ca009c0918029100e00f40f8877700824464760823513d5010640a8393006900f60128039003e30a42738029100e103402d84eb06ca21b4ad685431896409a014c01f1a99009e01281a500720d94000802706ce0fb2013c02509ce0d9400f840d00b600e461484eb1a9a201c94381f0804b02c401a8145072e007c00c95ad0d82501c87c401b89ca1364273801f009e040c238800900360094013861b1a8a351cb918d56804f040c1308d491af217fc6ae402582060af46b38d5f04c6256c640401b88e2006a005c4190015007e01a8015803e012c0128055008e0efc1c9800110da0054194808c802b00941e183bf003e012c02a8077002a085cb814015804a0e4c025886d07860efc00a401f8052155c02380250726150c012804b06760e4c436800109d600a40238417003e246c11c80010aae1c5c40880710082009c9a7805c803f00941e1804b072601540148557003e011c03b803d042e481c036403d804a012c19d839310da0f0c00ac4eb003e0044975803d13d6005411d8acb260d005600a8000807b00041c48014807701dc2c18295061a5c0a012c01900a20efc01e84eb0076000401480710f8e007c03b8011082e1df401b86a7002213140928d05004a04ba01dc3bf007501761a18218807700f4275825d0fa6007c20b805d123600ea02ec001008e00443c58193066e50ac0e1801580ee024c5be801480a300a42ab801f09d900f60388029009613ac028803d044213149e780b300ba01cc007405d8aae04fa01ec557008e13140a48c71007a093c0398c250bce315a028c047098a01c430e8051187a090c4ab824f001e60cc0398c4c80a318749ce887f0419012e0148557003e0064276403d80a20522014c03d0052012c00c8e78807b01c402e80290096011400f8047098a00042ed801106b20bd473386cb0e0a017c01e893480bf0d642ed86cb0e0a24ec49080ad1ca501760148d010097007c02384c509ce017c031804b00e2008430e87b90bb60d8c095805d0d5a1aa403a806f03d20aac1dc8a0b0c7e18ec31e83ee8097018c02f800900ca049c03c836300950196031805f09ce002400f8047073e0082031c4e7009d017e273804f000608540018d05098a018a014c067077e00a42738047082e3f7c60e8b6300ea090a014c4e700060024023833b010e019403b8011082e3414014805e80cb011c032802080cf011c62e406586b20002014c61d2e09007e02384df09c21364014804f003e063c60f8091009701d402e401f80e2011c0148243098a011c26f84d900521384027801f07ea116c03b801128fa4f3c47b880d1886547c20a80b70c3e417481a907b23ca03e200fc0dd003e049c02f80671112023a00fc01f18363154076814e803f3074b0c88f7101a179c00f81908053138415e84d909c20c2c26f8047098a012c03d806500e2586447a893700fa00a465c407d80e203b418c821880cb0194038407b80221092032cd050f8e37dc15b92512c39018e0b5800080971364270804b008e0efc06f405d877e008a025c4d909c2137c008833b0baa057c9d28b0e808f0e4402381390786095c0828001077e0484031860f02aa011c1c8809f2536017403b8039040e1bbca2989490095018e1c880470786095c1df82af00c600e44314063820a000409080110472028c436928709be1c2c1998146808f011420b82bb00c600041df805d00ee00444be848f0cc600542c1851b061a0a540dc8401040e011c5298a512f8203fc2f44063808a00bc35383bf00ba048403b80110576105c092851b0cc642ec3cc91cb121610043608a530dd6204ca5a97c080bb04840ec84c5002202ac2068b7d00aa0114039841701b6026c02e820900ca3f7c01796e1024e43a487990f501fe2b7c03188a30c3a23ac2988cfb22ea068a039c01116b6) (ReplayFast.packedGroup 4 0xd400b800b000a005400080070026003419f83570032303c1cb8b6a803300d40028017002a00a4bf18101179d001601a8017002a00043a980050006006c30e80190099007e0068006803700d400b801501022f8c03b8001205602cc05b8c43003e081c0194019800e008c093400580e200d43a98017002a01dc00880010c3a001400e80070106449c860802500361abc00c4025806a01dc000803902660e4401b816302b20bf200dc035002e00540038085001a01ac00e825d001600441d0800f007e00ac6828c6918aa0a2c1084005806a005c30e801500ee00440008005002612c401780270065001601a80170c3a005403b80110002001c009800d107212c40178004803301dc89a90f7005e011200bc035077e00d400c801b010209940018009003a001c0069407108e075c054815d002d006e00d801880470d64006401984c600d41df8035014e00f402d80010032001c0069407108e008c061802500820e4c79e90ca808335e41ac8c8c804b00d4081806116fa0974003806b224e409408981dd01a2204c20c87ed07fe441c0218040804735cc1ac8c86803300d4053803d0206131401284170046138448d88471ac651f447a8937008e0e5c00c8c80808f040c6bc8047191900f601a80a7077e0f043a9801d0096001c0069407108e))) (q (ReplayFast.packedGroup 3 0x440008005001e00740038d05010a020c19f816500c24bac3f6800980422a1a002c00300020ab41ab8012800700d400b807700020054002800b0012000c00d8081102601340068049006203d2006c035002e002c0018009002a006c02680050002187c003802319e1002e01a80170016001400a801100020064375801d000e00341a183590026020c0128397072630541fd8060804b004c01680371849006601a80170016001400a80110002006412e801d000e0034041800f1a0a0cfc01283970fa60e4c61d803b020a4baa012cc71006e37fa007c035002e00540038085003a0974014807f007e040400783a08033) (q (ReplayFast.packedGroup 1 0x5c00a8005003e00d400b801500060044000835b06860d641568271003a001c03092eb0fda02140418008800b00d400b8015003e00d400b80150006) (ReplayFast.packedGroup 0 0x1a83bf006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37151 : (runProg 6 (evenMask 217) (s37151,get4 s37151 0) p37151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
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
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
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
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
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
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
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
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h42 h82 h84 h86 h88 h90 h94 h100 h102 h104 h106
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37151 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,Z6876,(R u1 Z3 1)⟩,⟨(R u94 Z713 94),(R (R Z4277 u86 86) u102 102),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5046,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u113 Z2727 113),(R (R (R Z5673 u42 42) u102 102) u106 106),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z172,Z3589,(R (R Z7037 u18 18) u82 82),Z172⟩,⟨(R Z965 u84 84),(R Z4592 u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R (R (R Z5201 u42 42) u84 84) u86 86) u106 106),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z5852 u42 42) u106 106),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u88 Z382 88),Z3767,(R (R Z7252 u18 18) u82 82),(R u88 Z382 88)⟩,⟨(R Z1285 u90 90),(R Z4773 u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2339,(R (R (R Z5294 u42 42) u84 84) u106 106),Z2339,Z2339⟩,⟨Z3094,Z6147,Z3094,Z3094⟩⟩,⟨⟨Z585,Z4036,Z7761,Z585⟩,⟨(R Z1471 u30 30),(R Z4931 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2527 113),(R (R Z5447 u42 42) u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3224,Z6571,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3434,(R (R Z6909 u18 18) u82 82),(R u65 Z27 65)⟩,⟨(R u15 Z741 15),(R Z4304 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1873,(R Z5070 u84 84),Z1873,Z1873⟩,⟨Z2773,Z5747,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z233 65),Z3635,Z7116,(R u65 Z233 65)⟩,⟨Z1048,(R (R Z4652 u42 42) u106 106),Z1048,Z1048⟩,⟨Z2135,(R (R Z5224 u84 84) u90 90),Z2135,Z2135⟩,⟨(R u113 Z2956 113),Z5960,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3829,(R (R Z7281 u18 18) u82 82),(R u65 Z437 65)⟩,⟨Z1370,(R Z4814 u90 90),Z1370,Z1370⟩,⟨Z2363,(R Z5326 u86 86),Z2363,Z2363⟩,⟨Z3114,(R (R Z6195 u18 18) u82 82),Z3114,Z3114⟩⟩,⟨⟨Z605,Z4092,Z7851,Z605⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z4950 u86 86),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u49 Z2543 49),(R Z5518 u90 90),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3251 127),Z6628,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,Z6977,(R u65 Z65 65)⟩,⟨(R u15 Z760 15),(R Z4374 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,(R Z5157 u102 102),Z1923,Z1923⟩,⟨(R u63 Z2815 63),(R Z5807 u102 102),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z275,Z3684,(R (R Z7186 u18 18) u82 82),Z275⟩,⟨(R Z1153 u24 24),Z4698,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2240,(R Z5245 u84 84),Z2240,Z2240⟩,⟨(R (R Z3014 u90 90) u106 106),Z6028,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R Z506 u90 90),Z3866,Z7390,(R Z506 u90 90)⟩,⟨Z1397,(R (R (R Z4869 u42 42) u102 102) u106 106),Z1397,Z1397⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R (R Z5356 u42 42) u86 86) u106 106),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3152 127),(R (R Z6232 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4138,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z4980,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2608 49),(R (R Z5558 u90 90) u102 102),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u63 Z3269 63),Z6713,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3539,Z7011,(R u65 Z127 65)⟩,⟨(R u79 Z792 79),Z4454,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2001 u40 40),(R (R Z5176 u42 42) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2870,Z5829,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z335 79),Z3738,(R (R Z7223 u18 18) u82 82),(R u79 Z335 79)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z4744 u42 42) u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u100 Z2277 100),(R Z5267 u84 84),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u127 Z3057 127),Z6088,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z3982 u84 84),Z7663,(R u79 Z550 79)⟩,⟨Z1413,(R Z4904 u84 84),Z1413,Z1413⟩,⟨(R Z2478 u40 40),(R (R (R Z5398 u42 42) u86 86) u106 106),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3201 u30 30),Z6479,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4210 u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1737 u42 42),(R (R (R Z5022 u42 42) u102 102) u106 106),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2671 u36 36),(R (R Z5591 u42 42) u106 106),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3317,(R (R Z6754 u18 18) u82 82),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3393,Z6885,(R u1 Z8 1)⟩,⟨(R u94 Z717 94),(R Z4282 u86 86),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u100 Z1853 100),Z5052,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2738 113),(R (R (R Z5718 u42 42) u102 102) u106 106),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3595,(R (R Z7043 u18 18) u82 82),(R Z188 u84 84)⟩,⟨Z978,(R Z4600 u102 102),Z978,Z978⟩,⟨Z2095,(R (R Z5205 u84 84) u86 86),Z2095,Z2095⟩,⟨Z2912,Z5859,Z2912,Z2912⟩⟩,⟨⟨(R u104 Z392 104),Z3774,(R (R Z7256 u18 18) u82 82),(R u104 Z392 104)⟩,⟨Z1292,(R Z4782 u84 84),Z1292,Z1292⟩,⟨Z2343,(R Z5302 u84 84),Z2343,Z2343⟩,⟨Z3099,Z6155,Z3099,Z3099⟩⟩,⟨⟨Z589,Z4052,Z7766,Z589⟩,⟨(R u94 Z1481 94),(R Z4936 u84 84),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2531 113),(R (R Z5481 u42 42) u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3235 63),Z6587,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,(R (R Z6914 u18 18) u82 82),(R u65 Z31 65)⟩,⟨(R u79 Z745 79),Z4320,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1886,(R (R (R Z5081 u42 42) u86 86) u106 106),Z1886,Z1886⟩,⟨Z2778,(R Z5790 u102 102),Z2778,Z2778⟩⟩,⟨⟨Z244,Z3642,Z7164,Z244⟩,⟨(R Z1070 u86 86),(R (R Z4660 u42 42) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2204,(R (R Z5229 u84 84) u90 90),Z2204,Z2204⟩,⟨Z2966,Z5984,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z447 65),Z3842,(R (R Z7286 u18 18) u82 82),(R u65 Z447 65)⟩,⟨Z1381,(R Z4820 u90 90),Z1381,Z1381⟩,⟨(R Z2370 u42 42),(R (R (R (R Z5333 u42 42) u86 86) u90 90) u106 106),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3118,(R (R Z6204 u18 18) u82 82),Z3118,Z3118⟩⟩,⟨⟨Z609,Z4100,Z609,Z609⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4960,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2549 49),(R Z5529 u90 90),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3255 127),Z6663,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3512,Z6981,(R Z87 u82 82)⟩,⟨(R u15 Z764 15),(R (R (R Z4396 u42 42) u90 90) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1932,(R Z5161 u102 102),Z1932,Z1932⟩,⟨(R u127 Z2834 127),(R Z5814 u102 102),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3699,(R (R Z7192 u18 18) u82 82),(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 Z1159 88),Z4714,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2249,(R Z5252 u84 84),Z2249,Z2249⟩,⟨Z3018,Z6055,Z3018,Z3018⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3875,Z7424,(R (R Z510 u90 90) u106 106)⟩,⟨Z1401,Z4877,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5372 u86 86),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3163 127),Z6315,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4160,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4987,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),(R (R (R Z5566 u42 42) u90 90) u106 106),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3273 63),Z6721,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z139,Z3553,Z7025,Z139⟩,⟨(R u49 (R u1 Z830 1) 49),Z4466,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2007 104),Z5188,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z5840 u42 42) u106 106),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3745,(R (R Z7228 u18 18) u82 82),(R u79 Z344 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4751 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2287,(R (R Z5280 u84 84) u102 102),Z2287,Z2287⟩,⟨Z3068,Z6096,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z557 79),(R Z3994 u90 90),Z7685,(R u79 Z557 79)⟩,⟨Z1430,Z4917,Z1430,Z1430⟩,⟨(R u104 Z2495 104),(R (R (R Z5402 u42 42) u86 86) u106 106),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u94 Z3210 94),Z6539,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z696 u30 30),(R (R (R Z4228 u42 42) u84 84) u106 106),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1783,(R (R Z5029 u42 42) u106 106),Z1783,Z1783⟩,⟨(R u100 Z2681 100),Z5606,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3324,(R (R Z6760 u18 18) u82 82),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3399,Z6896,(R u65 Z19 65)⟩,⟨(R u15 Z728 15),(R (R (R Z4287 u42 42) u86 86) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5057 u84 84) u86 86),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2745 113),Z5730,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3615,(R (R Z7050 u18 18) u82 82),(R u1 Z206 1)⟩,⟨(R (R Z991 u18 18) u24 24),(R Z4610 u102 102),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R Z2107 u42 42),(R (R Z5213 u84 84) u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2932 49),Z5869,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3810,(R (R Z7264 u18 18) u82 82),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1310 u18 18) u30 30),(R (R Z4790 u86 86) u102 102),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨Z2348,(R Z5309 u84 84),Z2348,Z2348⟩,⟨Z3106,Z6164,Z3106,Z3106⟩⟩,⟨⟨Z594,Z4064,Z7808,Z594⟩,⟨(R u94 Z1529 94),(R Z4941 u86 86),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2535 113),(R (R Z5491 u42 42) u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3241 63),Z6600,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,Z6928,(R u1 Z36 1)⟩,⟨(R u79 Z749 79),(R (R Z4342 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1896,(R Z5107 u90 90),Z1896,Z1896⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R (R Z5797 u42 42) u102 102) u106 106),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z259,Z3649,(R (R Z7175 u18 18) u82 82),Z259⟩,⟨Z1075,(R (R Z4672 u42 42) u106 106),Z1075,Z1075⟩,⟨Z2218,(R (R Z5234 u84 84) u90 90),Z2218,Z2218⟩,⟨(R Z2986 u42 42),Z6000,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z455,Z3854,(R (R Z7290 u18 18) u82 82),Z455⟩,⟨Z1388,(R (R Z4831 u42 42) u106 106),Z1388,Z1388⟩,⟨(R Z2374 u42 42),(R Z5341 u86 86),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3122,(R (R Z6216 u18 18) u82 82),Z3122,Z3122⟩⟩,⟨⟨Z613,Z4114,Z613,Z613⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4968 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),(R Z5538 u90 90),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3260 127),Z6675,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3525,Z6996,(R u1 Z100 1)⟩,⟨(R u15 Z768 15),(R Z4412 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1942,Z5168,Z1942,Z1942⟩,⟨(R u127 Z2846 127),(R (R Z5818 u42 42) u106 106),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,Z3716,(R (R Z7198 u18 18) u82 82),Z300⟩,⟨Z1167,Z4724,Z1167,Z1167⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5256 u84 84),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u63 Z3031 63),Z6067,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z519 15),Z3879,Z7433,(R u15 Z519 15)⟩,⟨Z1405,(R (R Z4886 u42 42) u106 106),Z1405,Z1405⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5387 u86 86) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3175,Z6411,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z658 79),Z4174,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4995 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R (R (R Z5570 u42 42) u90 90) u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3293 127),Z6729,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z153,Z3566,Z7029,Z153⟩,⟨(R u113 (R u65 Z857 65) 113),Z4500,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5192,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u88 Z2889 88),(R (R Z5844 u42 42) u106 106),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z354,Z3758,(R (R Z7233 u18 18) u82 82),Z354⟩,⟨Z1248,(R (R Z4761 u42 42) u106 106),Z1248,Z1248⟩,⟨Z2300,(R (R Z5284 u84 84) u102 102),Z2300,Z2300⟩,⟨Z3082,Z6119,Z3082,Z3082⟩⟩,⟨⟨Z573,Z4002,Z7739,Z573⟩,⟨(R Z1443 u90 90),(R Z4922 u84 84),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2510 49),(R Z5412 u86 86),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3215,Z6551,Z3215,Z3215⟩⟩,⟨⟨Z704,(R Z4242 u84 84),Z704,Z704⟩,⟨(R Z1789 u36 36),(R (R Z5036 u42 42) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2690 100),(R (R Z5632 u42 42) u106 106),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3341,Z6775,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,(R (R Z6904 u18 18) u82 82),(R u65 Z23 65)⟩,⟨(R u15 Z735 15),(R Z4296 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5064 u84 84) u102 102),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2764,(R (R Z5735 u42 42) u106 106),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z225 65),Z3619,Z7066,(R u65 Z225 65)⟩,⟨Z1023,Z4628,Z1023,Z1023⟩,⟨(R Z2130 u106 106),(R Z5219 u84 84),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2947 113),(R (R Z5886 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3823,(R (R Z7270 u18 18) u82 82),(R u1 Z415 1)⟩,⟨Z1363,(R Z4797 u86 86),Z1363,Z1363⟩,⟨Z2356,(R (R Z5318 u86 86) u102 102),Z2356,Z2356⟩,⟨Z3110,(R (R Z6184 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨Z601,Z4074,Z7815,Z601⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z4946 u86 86),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u113 Z2539 113),(R (R Z5512 u90 90) u102 102),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3247 63),Z6615,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,Z6967,(R u1 Z42 1)⟩,⟨(R u79 Z753 79),Z4356,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1918 u102 102),(R (R Z5120 u42 42) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,(R (R (R Z5801 u42 42) u102 102) u106 106),Z2806,Z2806⟩⟩,⟨⟨Z267,Z3671,(R (R Z7180 u18 18) u82 82),Z267⟩,⟨(R (R (R Z1102 u18 18) u24 24) u30 30),Z4684,(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨Z2235,(R (R (R Z5240 u42 42) u84 84) u106 106),Z2235,Z2235⟩,⟨Z2992,Z6015,Z2992,Z2992⟩⟩,⟨⟨(R Z483 u42 42),Z3861,Z7333,(R Z483 u42 42)⟩,⟨Z1393,(R (R Z4852 u42 42) u106 106),Z1393,Z1393⟩,⟨Z2390,(R Z5349 u86 86),Z2390,Z2390⟩,⟨(R u63 Z3127 63),(R (R Z6224 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z617,(R Z4126 u86 86),Z617,Z617⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z4975 u90 90),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2594,(R (R Z5553 u90 90) u102 102),Z2594,Z2594⟩,⟨(R u63 Z3265 63),Z6688,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3533,Z7000,(R u65 Z115 65)⟩,⟨(R u79 Z788 79),Z4440,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1948 u40 40),(R (R Z5172 u42 42) u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2852 127),(R (R Z5822 u42 42) u106 106),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3729,(R (R Z7217 u18 18) u82 82),(R u15 Z320 15)⟩,⟨(R u88 Z1216 88),(R Z4735 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u100 Z2273 100),(R (R (R Z5261 u42 42) u84 84) u106 106),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u127 Z3049 127),Z6080,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z539 79),Z3885,Z7648,(R u79 Z539 79)⟩,⟨Z1409,Z4894,Z1409,Z1409⟩,⟨Z2466,(R Z5392 u86 86),Z2466,Z2466⟩,⟨Z3194,Z6448,Z3194,Z3194⟩⟩,⟨⟨Z671,Z4184,Z671,Z671⟩,⟨(R (R Z1733 u36 36) u42 42),Z5006,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2647,(R Z5574 u90 90),Z2647,Z2647⟩,⟨(R u127 Z3297 127),(R (R Z6748 u18 18) u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3575,Z7033,(R Z164 u36 36)⟩,⟨Z941,(R (R Z4526 u42 42) u106 106),Z941,Z941⟩,⟨(R u104 Z2065 104),(R (R Z5196 u84 84) u86 86),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u104 Z2897 104),(R (R Z5848 u42 42) u106 106),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3762,(R (R Z7237 u18 18) u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨Z1273,Z4767,Z1273,Z1273⟩,⟨Z2327,(R Z5290 u84 84),Z2327,Z2327⟩,⟨Z3087,Z6135,Z3087,Z3087⟩⟩,⟨⟨Z580,(R (R Z4022 u42 42) u106 106),Z7746,Z580⟩,⟨Z1447,(R Z4926 u84 84),Z1447,Z1447⟩,⟨(R u49 Z2518 49),(R Z5417 u86 86),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3220,Z6559,Z3220,Z3220⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4258 u86 86) u90 90),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1808,(R (R Z5040 u42 42) u106 106),Z1808,Z1808⟩,⟨(R u49 Z2707 49),(R (R Z5637 u42 42) u106 106),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3355,Z6828,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,Z6878,(R u1 Z4 1)⟩,⟨(R u94 Z714 94),(R (R Z4278 u86 86) u102 102),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5047,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2731 113),(R (R Z5689 u42 42) u106 106),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3591,(R (R Z7038 u18 18) u82 82),(R u100 Z176 100)⟩,⟨(R Z966 u84 84),(R (R (R Z4593 u42 42) u102 102) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2076 104),(R (R Z5202 u84 84) u86 86),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u88 Z2903 88),Z5853,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u104 Z386 104),Z3769,(R (R Z7253 u18 18) u82 82),(R u104 Z386 104)⟩,⟨(R Z1286 u90 90),(R (R Z4775 u84 84) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2340,(R (R (R Z5295 u42 42) u84 84) u106 106),Z2340,Z2340⟩,⟨Z3095,Z6148,Z3095,Z3095⟩⟩,⟨⟨Z586,Z4038,Z7763,Z586⟩,⟨(R u94 Z1478 94),(R Z4933 u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2528 113),(R (R Z5457 u42 42) u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3232 63),Z6572,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3436,(R (R Z6911 u18 18) u82 82),(R u65 Z28 65)⟩,⟨(R u79 Z742 79),(R Z4310 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1874,(R Z5071 u84 84),Z1874,Z1874⟩,⟨Z2774,Z5748,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z237 65),Z3637,Z7129,(R u65 Z237 65)⟩,⟨Z1063,(R (R Z4654 u42 42) u106 106),Z1063,Z1063⟩,⟨Z2189,(R (R (R Z5226 u84 84) u90 90) u102 102),Z2189,Z2189⟩,⟨(R u113 Z2958 113),(R (R Z5963 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3830,(R (R Z7283 u18 18) u82 82),(R u65 Z440 65)⟩,⟨Z1371,(R Z4815 u90 90),Z1371,Z1371⟩,⟨Z2364,(R (R Z5327 u86 86) u90 90),Z2364,Z2364⟩,⟨Z3115,(R (R Z6196 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨Z606,(R (R Z4094 u42 42) u106 106),Z7852,Z606⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R Z4951 u86 86),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u49 Z2544 49),(R Z5519 u90 90),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3252 127),Z6655,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,Z6978,(R u65 Z66 65)⟩,⟨(R u15 Z761 15),(R (R Z4385 u90 90) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1929,(R (R (R Z5158 u42 42) u102 102) u106 106),Z1929,Z1929⟩,⟨(R u63 Z2820 63),(R Z5811 u102 102),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z284,Z3686,(R (R Z7187 u18 18) u82 82),Z284⟩,⟨(R Z1154 u24 24),Z4700,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2241,(R Z5246 u84 84),Z2241,Z2241⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z6035 u18 18) u82 82),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R Z507 u106 106),Z3868,Z7392,(R Z507 u106 106)⟩,⟨Z1398,(R Z4872 u102 102),Z1398,Z1398⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z5364 u86 86) u102 102),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3153 127),Z6287,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4140,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z4982 u102 102),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2610 49),(R (R (R Z5559 u42 42) u90 90) u106 106),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3270 63),(R (R Z6714 u18 18) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3540,Z7012,(R u65 Z128 65)⟩,⟨(R u79 Z793 79),Z4456,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2002 u40 40),(R (R Z5177 u42 42) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2880 u40 40),Z5831,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3739,(R (R Z7224 u18 18) u82 82),(R u79 Z340 79)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4745,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2278,(R (R Z5277 u84 84) u102 102),Z2278,Z2278⟩,⟨(R u127 Z3061 127),Z6091,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z3986 u86 86),Z7665,(R u79 Z551 79)⟩,⟨Z1414,(R (R Z4914 u42 42) u106 106),Z1414,Z1414⟩,⟨(R Z2479 u40 40),(R (R (R Z5399 u42 42) u86 86) u106 106),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R Z3203 u30 30),Z6483,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z693,(R (R Z4218 u84 84) u102 102),Z693,Z693⟩,⟨(R u100 Z1754 100),(R Z5023 u102 102),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2672 u36 36),(R Z5599 u102 102),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3318,(R (R Z6755 u18 18) u82 82),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3394,Z6889,(R u1 Z9 1)⟩,⟨Z719,(R Z4284 u86 86),Z719,Z719⟩,⟨(R u100 Z1854 100),Z5053,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2739 113),(R Z5721 u102 102),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z194,Z3596,(R (R Z7044 u18 18) u82 82),Z194⟩,⟨Z979,(R Z4604 u102 102),Z979,Z979⟩,⟨Z2096,(R (R Z5206 u84 84) u86 86),Z2096,Z2096⟩,⟨(R u49 Z2920 49),Z5862,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3793,(R (R Z7261 u18 18) u82 82),(R u88 Z393 88)⟩,⟨Z1298,(R Z4783 u84 84),Z1298,Z1298⟩,⟨Z2344,(R Z5303 u84 84),Z2344,Z2344⟩,⟨Z3100,Z6156,Z3100,Z3100⟩⟩,⟨⟨Z590,(R Z4056 u84 84),Z7768,Z590⟩,⟨(R u94 Z1482 94),(R Z4937 u86 86),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2532 113),(R (R Z5488 u42 42) u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3237 63),Z6588,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3455,(R (R Z6915 u18 18) u82 82),(R u65 Z32 65)⟩,⟨(R u79 Z746 79),(R Z4336 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1892,(R Z5084 u86 86),Z1892,Z1892⟩,⟨Z2779,(R Z5791 u102 102),Z2779,Z2779⟩⟩,⟨⟨Z247,Z3644,Z7165,Z247⟩,⟨(R Z1071 u86 86),(R (R Z4662 u42 42) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2209,(R (R Z5230 u84 84) u90 90),Z2209,Z2209⟩,⟨Z2972,Z5991,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z449 65),Z3843,(R (R Z7287 u18 18) u82 82),(R u65 Z449 65)⟩,⟨Z1382,(R Z4822 u90 90),Z1382,Z1382⟩,⟨(R Z2371 u42 42),(R (R Z5336 u86 86) u90 90),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3119,(R (R Z6211 u18 18) u82 82),Z3119,Z3119⟩⟩,⟨⟨Z610,Z4106,Z610,Z610⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4962,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2568 113),(R (R Z5533 u90 90) u102 102),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3257 127),Z6667,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z88,Z3515,Z6992,Z88⟩,⟨(R u15 Z765 15),(R Z4400 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1933,(R Z5163 u102 102),Z1933,Z1933⟩,⟨(R u127 Z2837 127),(R Z5815 u102 102),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3701,(R (R Z7193 u18 18) u82 82),(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 Z1161 88),Z4716,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2252,(R Z5253 u84 84),Z2252,Z2252⟩,⟨(R u63 Z3024 63),Z6056,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z3876,Z7425,(R (R Z511 u90 90) u106 106)⟩,⟨Z1402,Z4879,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5382 u86 86) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3164 127),Z6331,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4162 u42 42) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4988,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),(R (R (R Z5567 u42 42) u90 90) u106 106),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3274 63),Z6723,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z141,Z3559,Z7026,Z141⟩,⟨(R u49 (R u1 Z831 1) 49),Z4468,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2009 104),Z5189,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z5841 u42 42) u106 106),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3746,(R (R Z7229 u18 18) u82 82),(R u79 Z346 79)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4754 u90 90),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u100 Z2288 100),(R (R Z5281 u84 84) u102 102),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3071,(R (R Z6103 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨Z562,(R Z3996 u90 90),Z7686,Z562⟩,⟨Z1439,Z4919,Z1439,Z1439⟩,⟨(R u104 Z2498 104),(R Z5404 u86 86),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u94 Z3212 94),Z6540,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4236 u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1786 u36 36),Z5030,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2684,(R (R (R Z5618 u42 42) u102 102) u106 106),Z2684,Z2684⟩,⟨Z3327,(R (R Z6761 u18 18) u82 82),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,Z6899,(R u65 Z20 65)⟩,⟨(R u15 Z730 15),(R (R (R Z4288 u42 42) u86 86) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1858 100),(R (R Z5059 u84 84) u90 90),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2750,(R (R Z5732 u42 42) u106 106),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z213 1),Z3616,(R (R Z7051 u18 18) u82 82),(R u1 Z213 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z4612 u102 102),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R Z2108 u42 42),(R Z5214 u84 84),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2940 113),Z5870,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3813,(R (R Z7267 u18 18) u82 82),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1311 u30 30),(R Z4791 u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2350,(R Z5310 u84 84),Z2350,Z2350⟩,⟨Z3107,Z6168,Z3107,Z3107⟩⟩,⟨⟨Z595,(R Z4068 u90 90),Z7810,Z595⟩,⟨(R u94 Z1530 94),(R (R Z4943 u86 86) u102 102),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2536 113),(R (R Z5492 u42 42) u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3242 63),Z6608,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3462,Z6929,(R u1 Z37 1)⟩,⟨(R u79 Z750 79),(R (R Z4343 u42 42) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1897,(R (R (R Z5108 u42 42) u90 90) u106 106),Z1897,Z1897⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R (R Z5798 u42 42) u102 102) u106 106),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z261,Z3651,(R (R Z7176 u18 18) u82 82),Z261⟩,⟨Z1086,Z4676,Z1086,Z1086⟩,⟨Z2223,(R Z5236 u84 84),Z2223,Z2223⟩,⟨(R Z2989 u42 42),Z6007,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z459,Z3858,(R (R Z7291 u18 18) u82 82),Z459⟩,⟨Z1389,Z4832,Z1389,Z1389⟩,⟨Z2377,(R (R Z5343 u86 86) u102 102),Z2377,Z2377⟩,⟨Z3123,(R (R Z6219 u18 18) u82 82),Z3123,Z3123⟩⟩,⟨⟨Z614,Z4120,Z614,Z614⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z4970 u90 90) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2573 113),(R Z5540 u90 90),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3261 127),Z6676,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3527,Z6997,(R u1 Z101 1)⟩,⟨(R u79 Z785 79),(R Z4420 u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1943,Z5169,Z1943,Z1943⟩,⟨(R u127 Z2847 127),(R (R Z5819 u42 42) u106 106),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3722,(R (R Z7199 u18 18) u82 82),(R u15 Z302 15)⟩,⟨Z1171,Z4726,Z1171,Z1171⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5257 u84 84),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3036 63),Z6071,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z524 15),Z3880,Z7485,(R u15 Z524 15)⟩,⟨Z1406,(R (R Z4887 u42 42) u106 106),Z1406,Z1406⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5388 u86 86) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3177,Z6412,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),Z4176,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5003 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),(R (R (R Z5571 u42 42) u90 90) u106 106),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3294 127),(R (R Z6731 u18 18) u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z155,Z3569,Z7030,Z155⟩,⟨Z917,Z4504,Z917,Z917⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z5193 u84 84) u86 86),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u104 Z2891 104),(R (R Z5845 u42 42) u106 106),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z364,Z3759,(R (R Z7234 u18 18) u82 82),Z364⟩,⟨Z1257,Z4764,Z1257,Z1257⟩,⟨Z2318,(R (R (R Z5285 u42 42) u84 84) u106 106),Z2318,Z2318⟩,⟨Z3083,Z6123,Z3083,Z3083⟩⟩,⟨⟨Z574,(R Z4014 u102 102),Z7742,Z574⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z4923 u84 84) u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u49 Z2511 49),(R Z5413 u86 86),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u94 Z3216 94),Z6552,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4244 u84 84),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1791,(R (R Z5037 u42 42) u106 106),Z1791,Z1791⟩,⟨(R Z2695 u84 84),(R (R Z5634 u42 42) u106 106),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3351,Z6777,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,(R (R Z6905 u18 18) u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z736 15),(R Z4298 u86 86),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u100 Z1864 100),(R Z5065 u84 84),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2767,(R (R Z5736 u42 42) u106 106),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z226 65),Z3620,Z7108,(R u65 Z226 65)⟩,⟨Z1025,Z4634,Z1025,Z1025⟩,⟨(R Z2131 u106 106),(R Z5221 u84 84),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2952 113),Z5950,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3826,(R (R Z7271 u18 18) u82 82),(R u1 Z424 1)⟩,⟨Z1364,(R Z4798 u86 86),Z1364,Z1364⟩,⟨Z2357,(R Z5319 u86 86),Z2357,Z2357⟩,⟨Z3111,(R (R Z6185 u18 18) u82 82),Z3111,Z3111⟩⟩,⟨⟨Z602,Z4076,Z7817,Z602⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z4947 u86 86),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2540 113),(R (R (R Z5514 u42 42) u90 90) u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3248 127),Z6619,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,Z6969,(R u1 Z44 1)⟩,⟨(R u79 Z754 79),Z4360,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1919 u102 102),Z5125,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2808 63),(R Z5802 u102 102),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z269,Z3675,(R (R Z7183 u18 18) u82 82),Z269⟩,⟨Z1129,Z4686,Z1129,Z1129⟩,⟨Z2236,(R Z5241 u84 84),Z2236,Z2236⟩,⟨Z3002,Z6016,Z3002,Z3002⟩⟩,⟨⟨(R Z484 u42 42),Z3862,Z7341,(R Z484 u42 42)⟩,⟨Z1394,Z4853,Z1394,Z1394⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5350 u86 86),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3128 63),(R (R Z6227 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z618,(R Z4128 u86 86),Z618,Z618⟩,⟨(R Z1629 u30 30),(R Z4976 u90 90),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2597 49),(R (R Z5554 u90 90) u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3266 63),Z6691,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3534,Z7001,(R u65 Z116 65)⟩,⟨(R u79 Z789 79),(R (R Z4444 u42 42) u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1977,(R (R Z5173 u42 42) u106 106),Z1977,Z1977⟩,⟨Z2855,Z5823,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z328 79),Z3733,(R (R Z7218 u18 18) u82 82),(R u79 Z328 79)⟩,⟨(R u88 Z1217 88),(R Z4737 u90 90),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2274,(R Z5262 u84 84),Z2274,Z2274⟩,⟨(R u127 Z3050 127),Z6083,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z543 79),Z3886,Z7649,(R u79 Z543 79)⟩,⟨Z1410,Z4898,Z1410,Z1410⟩,⟨(R Z2475 u40 40),(R Z5393 u86 86),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3198,Z6455,Z3198,Z3198⟩⟩,⟨⟨Z682,(R (R Z4190 u84 84) u86 86),Z682,Z682⟩,⟨(R (R Z1734 u36 36) u42 42),Z5008,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2665,(R Z5576 u90 90),Z2665,Z2665⟩,⟨(R u127 Z3298 127),(R (R Z6749 u18 18) u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3577,Z7034,(R Z165 u36 36)⟩,⟨Z960,(R (R Z4528 u42 42) u106 106),Z960,Z960⟩,⟨(R u104 Z2066 104),(R (R Z5197 u84 84) u86 86),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u88 Z2898 88),(R (R Z5849 u42 42) u106 106),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3763,(R (R Z7248 u18 18) u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨Z1274,(R (R Z4768 u84 84) u86 86),Z1274,Z1274⟩,⟨Z2329,(R Z5291 u84 84),Z2329,Z2329⟩,⟨Z3088,Z6136,Z3088,Z3088⟩⟩,⟨⟨Z581,(R (R Z4024 u42 42) u106 106),Z7747,Z581⟩,⟨(R Z1468 u30 30),(R (R Z4928 u84 84) u102 102),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2524 49),(R (R (R Z5424 u42 42) u90 90) u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u94 Z3221 94),Z6563,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z710,(R (R Z4260 u86 86) u90 90),Z710,Z710⟩,⟨Z1817,(R (R Z5041 u42 42) u106 106),Z1817,Z1817⟩,⟨(R u49 Z2712 49),Z5643,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3357,Z6840,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,Z6881,(R u1 Z5 1)⟩,⟨Z715,(R (R Z4279 u86 86) u102 102),Z715,Z715⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5049,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u113 Z2732 113),(R (R Z5690 u42 42) u106 106),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3593,(R (R Z7040 u18 18) u82 82),(R u100 Z182 100)⟩,⟨(R Z967 u84 84),(R (R (R Z4594 u42 42) u102 102) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5203 u84 84) u86 86),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z5857,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3771,(R (R Z7254 u18 18) u82 82),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1287,(R (R (R Z4777 u42 42) u84 84) u106 106),Z1287,Z1287⟩,⟨Z2341,(R (R (R Z5296 u42 42) u84 84) u106 106),Z2341,Z2341⟩,⟨Z3096,Z6151,Z3096,Z3096⟩⟩,⟨⟨Z587,Z4040,Z7764,Z587⟩,⟨(R u94 Z1479 94),(R Z4934 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2529 113),(R (R (R Z5474 u42 42) u102 102) u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3233 63),Z6579,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3437,(R (R Z6912 u18 18) u82 82),(R u65 Z29 65)⟩,⟨(R u79 Z743 79),(R Z4312 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1875,(R Z5072 u84 84),Z1875,Z1875⟩,⟨Z2776,Z5752,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z238 65),Z3639,Z7135,(R u65 Z238 65)⟩,⟨Z1064,(R (R Z4656 u42 42) u106 106),Z1064,Z1064⟩,⟨Z2191,(R (R Z5227 u84 84) u90 90),Z2191,Z2191⟩,⟨Z2961,(R (R Z5964 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z441 65),Z3831,(R (R Z7284 u18 18) u82 82),(R u65 Z441 65)⟩,⟨Z1375,(R (R Z4817 u90 90) u102 102),Z1375,Z1375⟩,⟨Z2368,(R (R Z5329 u86 86) u90 90),Z2368,Z2368⟩,⟨Z3116,(R (R Z6199 u18 18) u82 82),Z3116,Z3116⟩⟩,⟨⟨Z607,(R (R Z4096 u42 42) u106 106),Z607,Z607⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4952 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),(R Z5520 u90 90),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3253 127),Z6656,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3508,Z6979,(R u65 Z68 65)⟩,⟨(R u15 Z762 15),(R (R Z4387 u90 90) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1930,(R Z5159 u102 102),Z1930,Z1930⟩,⟨(R u63 Z2824 63),(R Z5812 u102 102),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3688,(R (R Z7189 u18 18) u82 82),(R Z294 u86 86)⟩,⟨(R u88 Z1156 88),Z4710,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2242,(R (R Z5249 u84 84) u102 102),Z2242,Z2242⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z6036 u18 18) u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3873,Z7395,(R (R Z508 u90 90) u106 106)⟩,⟨Z1399,(R Z4874 u102 102),Z1399,Z1399⟩,⟨Z2401,(R (R (R Z5366 u42 42) u86 86) u106 106),Z2401,Z2401⟩,⟨(R u127 Z3154 127),Z6292,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4144,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u88 Z1649 88),(R (R Z4984 u42 42) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2621 113),(R Z5563 u90 90),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3271 63),Z6715,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3542,Z7014,(R u65 Z129 65)⟩,⟨(R u79 Z794 79),Z4460,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2004 104),Z5178,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2881 u24 24),(R (R Z5838 u42 42) u106 106),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),Z3741,(R (R Z7225 u18 18) u82 82),(R u79 Z341 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4747,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u100 Z2285 100),(R (R (R (R Z5278 u42 42) u84 84) u102 102) u106 106),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u127 Z3062 127),Z6093,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z3988 u86 86),Z7683,(R u79 Z555 79)⟩,⟨Z1426,Z4915,Z1426,Z1426⟩,⟨(R u104 Z2491 104),(R (R (R Z5400 u42 42) u86 86) u106 106),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3208,Z6492,Z3208,Z3208⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4220 u84 84) u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5025 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2673 u36 36),(R (R Z5601 u42 42) u106 106),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3319,(R (R Z6756 u18 18) u82 82),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3395,Z6891,(R u1 Z15 1)⟩,⟨(R u15 Z726 15),(R (R (R Z4285 u42 42) u86 86) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5054,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u113 Z2743 113),(R Z5723 u102 102),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3613,(R (R Z7048 u18 18) u82 82),(R u1 Z200 1)⟩,⟨Z980,(R Z4606 u102 102),Z980,Z980⟩,⟨(R Z2104 u42 42),(R (R Z5207 u84 84) u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2921 49),Z5863,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 Z394 104),Z3794,(R (R Z7262 u18 18) u82 82),(R u104 Z394 104)⟩,⟨Z1304,(R (R Z4785 u86 86) u90 90),Z1304,Z1304⟩,⟨Z2345,(R Z5307 u84 84),Z2345,Z2345⟩,⟨Z3101,Z6159,Z3101,Z3101⟩⟩,⟨⟨Z591,(R Z4058 u86 86),Z7774,Z591⟩,⟨(R u94 Z1483 94),(R (R Z4938 u86 86) u90 90),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2533 113),(R (R Z5489 u42 42) u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3238 63),Z6591,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,(R (R Z6916 u18 18) u82 82),(R u65 Z34 65)⟩,⟨(R u79 Z747 79),Z4340,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1893,(R (R Z5095 u42 42) u106 106),Z1893,Z1893⟩,⟨(R Z2800 u102 102),(R Z5792 u102 102),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z249,Z3645,Z7166,Z249⟩,⟨(R Z1072 u86 86),(R (R Z4664 u42 42) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2212,(R (R Z5231 u84 84) u90 90),Z2212,Z2212⟩,⟨Z2976,Z5995,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z450 65),Z3847,(R (R Z7288 u18 18) u82 82),(R u65 Z450 65)⟩,⟨Z1383,(R Z4823 u90 90),Z1383,Z1383⟩,⟨Z2372,(R (R Z5337 u86 86) u90 90),Z2372,Z2372⟩,⟨Z3120,(R (R Z6212 u18 18) u82 82),Z3120,Z3120⟩⟩,⟨⟨Z611,Z4108,Z611,Z611⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4964,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2569 113),(R (R (R Z5535 u42 42) u90 90) u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3258 127),Z6668,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3517,Z6993,(R u1 Z91 1)⟩,⟨(R u15 Z766 15),(R Z4404 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1934,(R (R Z5165 u42 42) u106 106),Z1934,Z1934⟩,⟨(R u127 Z2840 127),(R Z5816 u102 102),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3703,(R (R Z7196 u18 18) u82 82),(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 Z1162 88),Z4718,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2261,(R Z5254 u84 84),Z2261,Z2261⟩,⟨(R u63 Z3025 63),Z6063,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,Z3877,Z7428,Z512⟩,⟨Z1403,(R (R Z4883 u42 42) u106 106),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R (R Z5383 u42 42) u86 86) u102 102) u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3165 127),Z6332,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4164 u42 42) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4989,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),(R (R (R Z5568 u42 42) u90 90) u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3291 127),Z6726,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z146,Z3561,Z7027,Z146⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4488 u42 42) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2019,Z5190,Z2019,Z2019⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z5842 u42 42) u106 106),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z349,Z3749,(R (R Z7230 u18 18) u82 82),Z349⟩,⟨Z1235,Z4757,Z1235,Z1235⟩,⟨(R Z2291 u106 106),(R (R Z5282 u84 84) u102 102),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3073,(R (R Z6104 u18 18) u82 82),Z3073,Z3073⟩⟩,⟨⟨Z565,Z3998,Z7687,Z565⟩,⟨(R (R Z1441 u84 84) u90 90),Z4920,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2503,(R Z5406 u86 86),Z2503,Z2503⟩,⟨(R u94 Z3213 94),Z6547,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z702,(R Z4238 u84 84),Z702,Z702⟩,⟨(R Z1787 u36 36),Z5032,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2685 100),(R Z5621 u102 102),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3328,(R (R Z6762 u18 18) u82 82),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,(R (R Z6901 u18 18) u82 82),(R u65 Z21 65)⟩,⟨(R u15 Z731 15),(R Z4290 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5060 u84 84),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2753,(R (R Z5733 u42 42) u106 106),Z2753,Z2753⟩⟩,⟨⟨Z218,Z3617,(R (R Z7052 u18 18) u82 82),Z218⟩,⟨(R Z995 u24 24),(R Z4620 u102 102),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2109,(R (R (R Z5215 u42 42) u84 84) u106 106),Z2109,Z2109⟩,⟨(R u113 Z2943 113),Z5871,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z406,Z3814,(R (R Z7268 u18 18) u82 82),Z406⟩,⟨Z1341,(R (R (R Z4792 u42 42) u86 86) u106 106),Z1341,Z1341⟩,⟨Z2351,(R Z5311 u84 84),Z2351,Z2351⟩,⟨Z3108,(R (R Z6172 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨Z599,Z4070,Z7813,Z599⟩,⟨(R u94 Z1536 94),(R Z4944 u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2537 113),(R (R Z5493 u42 42) u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3244 63),Z6611,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3464,Z6930,(R u1 Z39 1)⟩,⟨(R u79 Z751 79),(R (R Z4344 u42 42) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,(R Z5112 u90 90),Z1911,Z1911⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R (R Z5799 u42 42) u102 102) u106 106),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z262,Z3661,(R (R Z7178 u18 18) u82 82),Z262⟩,⟨(R (R (R Z1097 u18 18) u24 24) u30 30),Z4678,(R (R (R Z1097 u18 18) u24 24) u30 30),(R (R (R Z1097 u18 18) u24 24) u30 30)⟩,⟨Z2229,(R (R Z5238 u84 84) u102 102),Z2229,Z2229⟩,⟨(R Z2990 u42 42),Z6008,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z471,Z3859,(R (R Z7292 u18 18) u82 82),Z471⟩,⟨Z1390,Z4836,Z1390,Z1390⟩,⟨Z2378,(R (R (R Z5345 u42 42) u86 86) u106 106),Z2378,Z2378⟩,⟨Z3124,(R (R Z6220 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨Z615,(R Z4122 u84 84),Z615,Z615⟩,⟨Z1606,(R (R (R Z4972 u42 42) u90 90) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2575 113),(R (R Z5551 u90 90) u102 102),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3263 127),Z6683,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3528,Z6998,(R u1 Z103 1)⟩,⟨(R u79 Z786 79),Z4422,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1944,Z5170,Z1944,Z1944⟩,⟨(R u127 Z2849 127),(R (R Z5820 u42 42) u106 106),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3725,(R (R Z7201 u18 18) u82 82),(R u15 Z308 15)⟩,⟨Z1174,Z4733,Z1174,Z1174⟩,⟨(R Z2267 u36 36),(R (R Z5259 u84 84) u102 102),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u63 Z3037 63),Z6072,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z525 15),Z3881,Z7574,(R u15 Z525 15)⟩,⟨Z1407,(R (R Z4888 u42 42) u106 106),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5389 u86 86) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3182,Z6428,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z660 79),Z4178,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5004,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),(R Z5572 u90 90),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3295 127),Z6736,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z158,Z3572,Z7031,Z158⟩,⟨Z922,(R Z4518 u102 102),Z922,Z922⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R (R Z5194 u84 84) u86 86) u90 90),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u88 Z2892 88),(R (R Z5846 u42 42) u106 106),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z374 u24 24),Z3760,(R (R Z7235 u18 18) u82 82),(R Z374 u24 24)⟩,⟨Z1259,Z4765,Z1259,Z1259⟩,⟨Z2319,(R Z5288 u84 84),Z2319,Z2319⟩,⟨Z3085,Z6131,Z3085,Z3085⟩⟩,⟨⟨Z578,(R Z4016 u102 102),Z7743,Z578⟩,⟨(R Z1445 u84 84),(R Z4924 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2514 49),(R Z5414 u86 86),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u94 Z3218 94),Z6555,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4252 u84 84),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u100 Z1796 100),(R (R Z5038 u42 42) u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2700,(R (R Z5635 u42 42) u106 106),Z2700,Z2700⟩,⟨Z3352,Z6819,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,(R (R Z6907 u18 18) u82 82),(R u65 Z25 65)⟩,⟨(R u15 Z737 15),(R Z4300 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1868 100),(R (R (R Z5066 u42 42) u84 84) u106 106),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2768,(R (R Z5737 u42 42) u106 106),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z227 65),Z3632,Z7113,(R u65 Z227 65)⟩,⟨Z1039,Z4636,Z1039,Z1039⟩,⟨(R Z2133 u106 106),(R (R Z5222 u84 84) u90 90),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2953 113),Z5955,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3827,(R (R Z7279 u18 18) u82 82),(R u1 Z426 1)⟩,⟨Z1366,(R (R Z4806 u42 42) u106 106),Z1366,Z1366⟩,⟨Z2358,(R (R (R Z5320 u42 42) u86 86) u106 106),Z2358,Z2358⟩,⟨Z3112,(R (R Z6187 u18 18) u82 82),Z3112,Z3112⟩⟩,⟨⟨Z603,(R Z4086 u102 102),Z7846,Z603⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z4948 u86 86),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨Z2541,(R Z5515 u90 90),Z2541,Z2541⟩,⟨(R u127 Z3249 127),Z6623,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,Z6972,(R u65 Z62 65)⟩,⟨(R u79 Z757 79),Z4368,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1920 u102 102),(R (R Z5131 u42 42) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2811 63),(R Z5803 u102 102),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z270,Z3680,(R (R Z7184 u18 18) u82 82),Z270⟩,⟨(R Z1150 u24 24),Z4692,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2237,(R Z5243 u84 84),Z2237,Z2237⟩,⟨(R Z3012 u106 106),Z6019,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z486,Z3863,Z7342,Z486⟩,⟨Z1395,Z4855,Z1395,Z1395⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5351 u86 86),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3140 63),(R (R Z6228 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4132,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z4977 u90 90),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2598 49),(R (R Z5555 u90 90) u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3267 63),Z6695,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3536,Z7007,(R u65 Z117 65)⟩,⟨(R u79 Z790 79),Z4448,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1989,(R (R Z5174 u42 42) u106 106),Z1989,Z1989⟩,⟨Z2859,Z5824,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z331 79),Z3735,(R (R Z7221 u18 18) u82 82),(R u79 Z331 79)⟩,⟨(R u88 Z1218 88),Z4738,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2275,(R Z5264 u84 84),Z2275,Z2275⟩,⟨(R u127 Z3051 127),Z6084,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z544 79),Z3976,Z7650,(R u79 Z544 79)⟩,⟨Z1411,Z4900,Z1411,Z1411⟩,⟨(R Z2476 u40 40),(R Z5396 u86 86),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R Z3199 u30 30),Z6464,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z686,(R (R Z4192 u84 84) u86 86),Z686,Z686⟩,⟨(R Z1735 u36 36),Z5010,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2668 u36 36),(R Z5581 u90 90),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨(R u127 Z3299 127),(R (R Z6751 u18 18) u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3578,Z7035,(R Z166 u36 36)⟩,⟨Z961,Z4538,Z961,Z961⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R (R Z5199 u84 84) u86 86) u102 102),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u104 Z2899 104),(R (R Z5850 u42 42) u106 106),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3764,(R (R Z7249 u18 18) u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1282 u90 90),(R (R Z4770 u84 84) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2330,(R (R (R Z5292 u42 42) u84 84) u106 106),Z2330,Z2330⟩,⟨Z3091,Z6139,Z3091,Z3091⟩⟩,⟨⟨Z582,Z4028,Z7757,Z582⟩,⟨(R Z1469 u30 30),(R Z4929 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2525 113),(R Z5425 u90 90),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u94 Z3222 94),Z6564,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4266 u86 86),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5042,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u49 Z2717 49),Z5648,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3359,Z6846,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3392,(R (R Z6884 u18 18) u82 82),(R u1 Z6 1)⟩,⟨(R u94 Z716 94),(R (R Z4280 u86 86) u102 102),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u100 Z1852 100),Z5051,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2733 113),(R Z5717 u102 102),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3594,(R (R Z7041 u18 18) u82 82),(R u100 Z185 100)⟩,⟨Z969,(R (R (R Z4596 u42 42) u102 102) u106 106),Z969,Z969⟩,⟨Z2083,(R (R Z5204 u84 84) u86 86),Z2083,Z2083⟩,⟨(R u104 (R u88 Z2905 88) 104),Z5858,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u88 Z391 88),Z3773,(R (R Z7255 u18 18) u82 82),(R u88 Z391 88)⟩,⟨Z1291,(R Z4780 u84 84),Z1291,Z1291⟩,⟨Z2342,(R (R (R Z5297 u42 42) u84 84) u106 106),Z2342,Z2342⟩,⟨Z3097,Z6152,Z3097,Z3097⟩⟩,⟨⟨Z588,Z4048,Z7765,Z588⟩,⟨(R u94 Z1480 94),(R Z4935 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2530 113),(R Z5478 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3234 63),Z6583,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,(R (R Z6913 u18 18) u82 82),(R u65 Z30 65)⟩,⟨(R u79 Z744 79),(R Z4316 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1885,(R (R Z5079 u86 86) u102 102),Z1885,Z1885⟩,⟨Z2777,(R (R (R Z5789 u42 42) u102 102) u106 106),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z239 65),Z3641,Z7150,(R u65 Z239 65)⟩,⟨Z1065,(R (R Z4658 u42 42) u106 106),Z1065,Z1065⟩,⟨Z2203,(R (R (R (R Z5228 u42 42) u84 84) u90 90) u106 106),Z2203,Z2203⟩,⟨Z2965,Z5983,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),Z3832,(R (R Z7285 u18 18) u82 82),(R u65 Z446 65)⟩,⟨Z1376,(R (R (R Z4819 u42 42) u90 90) u106 106),Z1376,Z1376⟩,⟨(R Z2369 u42 42),(R (R (R Z5331 u86 86) u90 90) u102 102),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3117,(R (R Z6200 u18 18) u82 82),Z3117,Z3117⟩⟩,⟨⟨Z608,Z4098,Z608,Z608⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z4959 u42 42) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),(R (R (R Z5525 u42 42) u90 90) u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3254 127),Z6660,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3510,Z6980,(R u65 Z70 65)⟩,⟨(R u15 Z763 15),(R (R (R Z4394 u42 42) u90 90) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1931,(R Z5160 u102 102),Z1931,Z1931⟩,⟨(R u63 Z2826 63),(R Z5813 u102 102),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3697,(R (R Z7190 u18 18) u82 82),(R Z295 u102 102)⟩,⟨(R u88 Z1158 88),Z4712,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2248,(R (R (R Z5251 u42 42) u84 84) u106 106),Z2248,Z2248⟩,⟨(R (R Z3017 u90 90) u106 106),Z6043,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z3874,Z7411,(R (R Z509 u90 90) u106 106)⟩,⟨Z1400,(R (R Z4876 u42 42) u106 106),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5371 u86 86),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3162 127),Z6311,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4156 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4985,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),(R Z5565 u90 90),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3272 63),Z6719,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3543,Z7015,(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4462,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2006 104),Z5179,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z5839 u42 42) u106 106),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3742,(R (R Z7226 u18 18) u82 82),(R u79 Z343 79)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4749,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u100 Z2286 100),(R (R Z5279 u84 84) u102 102),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u127 Z3063 127),Z6095,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),Z3992,Z7684,(R u79 Z556 79)⟩,⟨Z1427,Z4916,Z1427,Z1427⟩,⟨(R u104 Z2494 104),(R (R (R Z5401 u42 42) u86 86) u106 106),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3209,Z6535,Z3209,Z3209⟩⟩,⟨⟨(R Z695 u30 30),(R (R (R Z4226 u42 42) u84 84) u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1765,(R Z5027 u102 102),Z1765,Z1765⟩,⟨Z2678,Z5604,Z2678,Z2678⟩,⟨Z3320,(R (R Z6759 u18 18) u82 82),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3397,Z6893,(R u1 Z18 1)⟩,⟨(R u15 Z727 15),(R (R (R Z4286 u42 42) u86 86) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5056,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2744 113),(R (R Z5725 u42 42) u106 106),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3614,(R (R Z7049 u18 18) u82 82),(R u1 Z201 1)⟩,⟨Z990,(R Z4608 u102 102),Z990,Z990⟩,⟨(R Z2105 u42 42),(R (R Z5208 u84 84) u90 90),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2930 49),Z5864,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3799,(R (R Z7263 u18 18) u82 82),(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R Z1309 u18 18) u30 30),(R Z4788 u86 86),(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,⟨Z2347,(R Z5308 u84 84),Z2347,Z2347⟩,⟨Z3105,Z6163,Z3105,Z3105⟩⟩,⟨⟨Z593,(R Z4060 u86 86),Z7806,Z593⟩,⟨Z1499,(R Z4939 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2534 113),(R (R Z5490 u42 42) u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3239 63),Z6595,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z35,Z3458,Z6920,Z35⟩,⟨(R u79 Z748 79),(R (R Z4341 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1894,Z5101,Z1894,Z1894⟩,⟨(R Z2801 u86 86),(R (R (R Z5796 u42 42) u102 102) u106 106),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z250,Z3647,(R (R Z7173 u18 18) u82 82),Z250⟩,⟨(R Z1074 u86 86),(R (R Z4668 u42 42) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2214,(R (R Z5232 u84 84) u90 90),Z2214,Z2214⟩,⟨Z2978,Z5999,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z452 65),Z3848,(R (R Z7289 u18 18) u82 82),(R u65 Z452 65)⟩,⟨Z1387,(R Z4825 u90 90),Z1387,Z1387⟩,⟨(R Z2373 u42 42),(R (R Z5339 u86 86) u90 90),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3121,(R (R Z6215 u18 18) u82 82),Z3121,Z3121⟩⟩,⟨⟨Z612,Z4112,Z612,Z612⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4966 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),(R Z5536 u90 90),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3259 127),Z6672,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3521,Z6995,(R u1 Z92 1)⟩,⟨(R u15 Z767 15),(R Z4406 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1941,Z5166,Z1941,Z1941⟩,⟨(R u127 Z2841 127),(R (R Z5817 u42 42) u106 106),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3704,(R (R Z7197 u18 18) u82 82),(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 Z1165 88),Z4720,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5255 u84 84),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u63 Z3030 63),Z6064,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z518 15),Z3878,Z7431,(R u15 Z518 15)⟩,⟨Z1404,(R (R Z4885 u42 42) u106 106),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5386 u86 86) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3166 127),Z6339,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4168,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4990,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),(R (R (R Z5569 u42 42) u90 90) u106 106),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3292 127),Z6728,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z149,Z3563,Z7028,Z149⟩,⟨(R u113 (R u65 Z856 65) 113),Z4498,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2029,Z5191,Z2029,Z2029⟩,⟨(R u104 Z2888 104),(R (R Z5843 u42 42) u106 106),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z353,Z3756,(R (R Z7232 u18 18) u82 82),Z353⟩,⟨Z1236,Z4760,Z1236,Z1236⟩,⟨Z2295,(R (R Z5283 u84 84) u102 102),Z2295,Z2295⟩,⟨Z3079,Z6107,Z3079,Z3079⟩⟩,⟨⟨Z569,Z4000,Z7733,Z569⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z4921 u84 84) u86 86),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u49 Z2509 49),(R Z5408 u86 86),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3214,Z6548,Z3214,Z3214⟩⟩,⟨⟨(R u94 Z703 94),(R Z4240 u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1788 u36 36),Z5034,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2687 100),(R Z5623 u102 102),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3335,(R (R Z6763 u18 18) u82 82),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R (R Z6902 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R u15 Z732 15),(R Z4294 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5062 u84 84),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2755,(R (R Z5734 u42 42) u106 106),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z221 65),Z3618,Z7056,(R u65 Z221 65)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z4624 u42 42) u106 106),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2121,(R Z5218 u84 84),Z2121,Z2121⟩,⟨(R u113 Z2946 113),Z5872,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3816,(R (R Z7269 u18 18) u82 82),(R u1 Z414 1)⟩,⟨Z1343,(R Z4795 u86 86),Z1343,Z1343⟩,⟨Z2352,(R Z5312 u84 84),Z2352,Z2352⟩,⟨Z3109,(R (R Z6176 u18 18) u82 82),Z3109,Z3109⟩⟩,⟨⟨Z600,Z4072,Z7814,Z600⟩,⟨(R u94 Z1542 94),(R (R (R Z4945 u42 42) u86 86) u106 106),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2538 113),(R Z5510 u90 90),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3245 63),Z6612,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,Z6965,(R u1 Z40 1)⟩,⟨(R u79 Z752 79),Z4348,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1912,(R Z5114 u90 90),Z1912,Z1912⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R (R Z5800 u42 42) u102 102) u106 106),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z263,Z3665,(R (R Z7179 u18 18) u82 82),Z263⟩,⟨(R (R (R Z1098 u18 18) u24 24) u30 30),Z4680,(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,⟨Z2231,(R Z5239 u84 84),Z2231,Z2231⟩,⟨(R Z2991 u42 42),Z6011,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z481 u42 42),Z3860,Z7295,(R Z481 u42 42)⟩,⟨Z1392,(R (R Z4842 u42 42) u106 106),Z1392,Z1392⟩,⟨Z2384,(R Z5348 u86 86),Z2384,Z2384⟩,⟨(R u63 Z3125 63),(R (R Z6223 u18 18) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z616,(R Z4124 u84 84),Z616,Z616⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z4973 u90 90),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R Z2593 u82 82),(R (R (R (R Z5552 u42 42) u90 90) u102 102) u106 106),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3264,Z6684,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3531,Z6999,(R u1 Z104 1)⟩,⟨(R u79 Z787 79),(R Z4436 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1946 u40 40),Z5171,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u127 Z2850 127),(R (R Z5821 u42 42) u106 106),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3726,(R (R Z7215 u18 18) u82 82),(R u15 Z309 15)⟩,⟨Z1181,(R Z4734 u84 84),Z1181,Z1181⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5260 u84 84),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3045 127),Z6079,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3882,Z7644,(R u15 Z531 15)⟩,⟨Z1408,Z4890,Z1408,Z1408⟩,⟨Z2454,(R (R (R Z5390 u42 42) u86 86) u106 106),Z2454,Z2454⟩,⟨Z3189,Z6443,Z3189,Z3189⟩⟩,⟨⟨Z669,Z4180,Z669,Z669⟩,⟨Z1712,(R (R Z5005 u42 42) u106 106),Z1712,Z1712⟩,⟨Z2645,(R Z5573 u90 90),Z2645,Z2645⟩,⟨(R u127 Z3296 127),Z6746,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3574,Z7032,(R Z163 u36 36)⟩,⟨Z940,(R Z4520 u102 102),Z940,Z940⟩,⟨(R u104 Z2064 104),(R (R Z5195 u84 84) u86 86),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z5847 u42 42) u106 106),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z375 u40 40),Z3761,(R (R Z7236 u18 18) u82 82),(R Z375 u40 40)⟩,⟨Z1260,Z4766,Z1260,Z1260⟩,⟨Z2326,(R Z5289 u84 84),Z2326,Z2326⟩,⟨Z3086,Z6132,Z3086,Z3086⟩⟩,⟨⟨Z579,(R (R Z4021 u42 42) u106 106),Z7744,Z579⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z4925 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u49 Z2515 49),(R Z5415 u86 86),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u94 Z3219 94),Z6556,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z708,(R Z4256 u86 86),Z708,Z708⟩,⟨(R u100 Z1799 100),(R (R Z5039 u42 42) u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2706 49),(R (R Z5636 u42 42) u106 106),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3353,Z6827,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3433,(R (R Z6908 u18 18) u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z739 15),(R Z4302 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1871,(R Z5069 u84 84),Z1871,Z1871⟩,⟨Z2769,Z5739,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z232 65),Z3633,Z7114,(R u65 Z232 65)⟩,⟨Z1046,Z4640,Z1046,Z1046⟩,⟨(R Z2134 u106 106),(R (R Z5223 u84 84) u90 90),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2955 113),Z5959,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3828,(R (R Z7280 u18 18) u82 82),(R u65 Z434 65)⟩,⟨Z1369,(R Z4813 u90 90),Z1369,Z1369⟩,⟨Z2362,(R Z5323 u86 86),Z2362,Z2362⟩,⟨Z3113,(R (R Z6188 u18 18) u82 82),Z3113,Z3113⟩⟩,⟨⟨Z604,(R Z4088 u102 102),Z7848,Z604⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z4949 u86 86),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2542 49),(R Z5517 u90 90),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3250 127),Z6624,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3503,Z6974,(R u65 Z63 65)⟩,⟨(R u15 Z759 15),(R Z4370 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1922 u102 102),(R (R Z5141 u42 42) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2814 63),(R Z5805 u102 102),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z272,Z3682,(R (R Z7185 u18 18) u82 82),Z272⟩,⟨(R Z1151 u24 24),Z4696,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2238,(R Z5244 u84 84),Z2238,Z2238⟩,⟨(R Z3013 u90 90),Z6023,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z496,Z3864,Z7358,Z496⟩,⟨Z1396,Z4857,Z1396,Z1396⟩,⟨(R Z2397 u106 106),(R (R Z5354 u86 86) u102 102),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3151 127),(R (R Z6231 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4134 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z4978 u90 90),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2606 49),(R (R Z5556 u90 90) u102 102),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u63 Z3268 63),Z6703,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3538,Z7010,(R u65 Z126 65)⟩,⟨(R u79 Z791 79),Z4450,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1990,(R (R Z5175 u42 42) u106 106),Z1990,Z1990⟩,⟨Z2860,Z5828,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z334 79),Z3737,(R (R Z7222 u18 18) u82 82),(R u79 Z334 79)⟩,⟨(R u88 Z1228 88),Z4740,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u100 Z2276 100),(R Z5266 u84 84),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3056 127),Z6087,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z545 79),Z3978,Z7651,(R u79 Z545 79)⟩,⟨Z1412,Z4902,Z1412,Z1412⟩,⟨Z2477,(R (R (R Z5397 u42 42) u86 86) u106 106),Z2477,Z2477⟩,⟨(R Z3200 u30 30),Z6476,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z689,(R (R Z4200 u84 84) u90 90),Z689,Z689⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5021 u102 102),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2670 u36 36),(R Z5585 u90 90),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨(R u127 Z3300 127),(R (R Z6752 u18 18) u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3579,Z7036,(R Z167 u36 36)⟩,⟨(R Z964 u84 84),Z4542,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z5200 u84 84) u86 86),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u88 Z2900 88),(R (R Z5851 u42 42) u106 106),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3765,(R (R Z7251 u18 18) u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1283 u90 90),(R Z4771 u84 84),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2338,(R (R (R Z5293 u42 42) u84 84) u106 106),Z2338,Z2338⟩,⟨Z3093,Z6140,Z3093,Z3093⟩⟩,⟨⟨Z583,Z4034,Z7759,Z583⟩,⟨(R Z1470 u30 30),(R (R (R Z4930 u42 42) u84 84) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2526 113),(R (R Z5436 u42 42) u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u94 Z3223 94),Z6568,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z712,(R Z4270 u86 86),Z712,Z712⟩,⟨(R u100 Z1846 100),Z5043,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2719 49),Z5652,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3366,Z6861,Z3366,Z3366⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37151 ok37151)
