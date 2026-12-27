import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s19849 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102266661453876) (lf 57349) (lf 57349)) (node (lf 125355399856260) (lf 6789167505832317108232) (lf 125355399856260) (lf 125355399856260)) (lf 122060489179290) (lf 3490065)) (node (node (lf 900803497552822404) (lf 136355548954736) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64325255864371) (lf 76973599457292) (lf 64325255864371) (lf 64325255864371)) (lf 15638257863) (lf 3293523)) (node (node (lf 10805715085) (lf 9298140911126400680014) (lf 10805715085) (lf 10805715085)) (node (lf 138001260109995) (lf 891802893421166628) (lf 138001260109995) (lf 138001260109995)) (lf 16175194345) (lf 12080144436)) (node (node (lf 51129237020685) (lf 14966734898) (lf 51129237020685) (lf 51129237020685)) (node (lf 15638012041) (lf 101162855055416) (lf 15638012041) (lf 15638012041)) (lf 70926889558109) (lf 123155503644696))) (node (node (node (lf 729663413244969092) (lf 131953610063926) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1053944579064422562) (lf 9127477256) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 794719) (lf 3490079)) (node (node (lf 13624369291) (lf 8043681235024925491252) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407855638) (lf 1044932977064558612) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 13282196222757368004680) (lf 3514795)) (node (node (lf 10182836931262867980292) (lf 14966390792) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138550948823196) (lf 1044925281288912932) (lf 138550948823196) (lf 138550948823196)) (lf 13724918087124272316468) (lf 1080973872671359048)) (node (node (lf 86441664369572614215221262) (lf 122609103372362) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1679437) (lf 111058459918410) (lf 1679437) (lf 1679437)) (lf 2056439) (lf 8265123213309972791320))) (node (node (node (lf 1543577607) (lf 138551351017536) (lf 1543577607) (lf 1543577607)) (node (lf 96218744414351) (lf 6567779557548658819084) (lf 96218744414351) (lf 96218744414351)) (lf 942181) (lf 3309875)) (node (node (lf 702640716170477700) (lf 8265060179407863906358) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 66524279136309) (lf 127550328897556) (lf 66524279136309) (lf 66524279136309)) (lf 7181262891) (lf 3457393)) (node (node (lf 7896026202252887867526) (lf 778260) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1581217) (lf 891806190882308138) (lf 1581217) (lf 1581217)) (lf 2039929) (lf 112159850332176)) (node (node (lf 2214830105) (lf 14966227052) (lf 2214830105) (lf 2214830105)) (node (lf 12470512453668972421186) (lf 127551134335080) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 8658034753) (lf 6862972507520915324956))) (node (node (node (lf 40133852209159) (lf 123159127523406) (lf 40133852209159) (lf 40133852209159)) (node (lf 30240126951443) (lf 765688910251900940) (lf 30240126951443) (lf 30240126951443)) (lf 7047258149) (lf 3162439)) (node (node (lf 13892706443) (lf 8855355999663247949896) (lf 13892706443) (lf 13892706443)) (node (lf 1116998273120780468) (lf 765702103854563364) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 7449731119) (lf 3391869)) (node (node (lf 1269787) (lf 90167201751076) (lf 1269787) (lf 1269787)) (node (lf 1035945575865450695) (lf 11946049586) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 2056315) (lf 8265060158517142978576)) (node (node (lf 15100813465) (lf 1044909887320129544) (lf 15100813465) (lf 15100813465)) (lf 1843401) (lf 3187075) (lf 8043744272225569259548)))) (node (node (node (node (lf 286739) (lf 113261777895476) (lf 286739) (lf 286739)) (node (lf 10847144912192639614982) (lf 8560054936911655288840) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 68725987057755) (lf 3277077)) (node (node (lf 5033271307) (lf 7527082325669036064814) (lf 5033271307) (lf 5033271307)) (node (lf 31339638464533) (lf 90166127788052) (lf 31339638464533) (lf 31339638464533)) (lf 16577781959) (lf 3359067)) (node (node (lf 1543675923) (lf 9298167939321234718810) (lf 1543675923) (lf 1543675923)) (node (lf 12953542813) (lf 909817291930681380) (lf 12953542813) (lf 12953542813)) (lf 7852679251) (lf 13422362659)) (node (node (lf 10478164980977407000588) (lf 12348547128) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99740291233317385855918146) (lf 1044936275868319800) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 14020102025499227553884) (lf 6862999526919656341528))) (node (node (node (lf 2483101701) (lf 109963645616186) (lf 2483101701) (lf 2483101701)) (node (lf 7315218469) (lf 9127755784) (lf 7315218469) (lf 7315218469)) (lf 1843423) (lf 3260709)) (node (node (lf 1946296333) (lf 8043699249423435006004) (lf 1946296333) (lf 1946296333)) (node (lf 101717107859607) (lf 101162317971476) (lf 101717107859607) (lf 101717107859607)) (lf 132506789388489) (lf 3260771)) (node (node (lf 5838675991) (lf 1004396184787566604) (lf 5838675991) (lf 5838675991)) (node (lf 516151) (lf 7305739406784581795878) (lf 516151) (lf 516151)) (lf 8121147479) (lf 6641512492847125954576)) (node (node (lf 1564833) (lf 1826898) (lf 1564833) (lf 1564833)) (node (lf 59929625468941) (lf 950354) (lf 59929625468941) (lf 59929625468941)) (lf 2023663) (lf 98966515908636))) (node (node (node (lf 4765048839) (lf 119860189937736) (lf 4765048839) (lf 4765048839)) (node (lf 12953444497) (lf 738667310877016076) (lf 12953444497) (lf 12953444497)) (lf 1892581) (lf 3506487)) (node (node (lf 918820095555379332) (lf 7527172407557188288576) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 35737953542169) (lf 127551134302228) (lf 35737953542169) (lf 35737953542169)) (lf 16846250155) (lf 3178869)) (node (node (lf 31337759285257) (lf 14966161428) (lf 31337759285257) (lf 31337759285257)) (node (lf 680003) (lf 11409260586) (lf 680003) (lf 680003)) (lf 70926621122617) (lf 136349106503696)) (node (node (lf 2214797329) (lf 7305541231908302716936) (lf 2214797329) (lf 2214797329)) (lf 47834326425623) (lf 17249050873) (lf 8855247889082935050268))) (node (node (node (lf 9740205138888510980100) (lf 119861129461846) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816619602099) (lf 828739305035202572) (lf 102816619602099) (lf 102816619602099)) (lf 1908965) (lf 3162443)) (node (node (lf 7600842263877932630150) (lf 9298167929425630068808) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1531963) (lf 801730899799851044) (lf 1531963) (lf 1531963)) (lf 16175194287) (lf 3359103)) (node (node (lf 10537361555) (lf 1004403883113906214) (lf 10537361555) (lf 10537361555)) (node (lf 1035945575865442438) (lf 97864320254002) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16980599027) (lf 7084252369413516525592)) (node (node (lf 303139) (lf 6567779555349635563528) (lf 303139) (lf 303139)) (lf 1646745) (lf 3293443) (lf 9150566931048665137180)))) (node (node (node (node (lf 1204357) (lf 131953475846196) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652258) (lf 801715507710803976) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 68725718605853) (lf 3490073)) (node (node (lf 5033517067) (lf 7527091336166825705524) (lf 5033517067) (lf 5033517067)) (node (lf 12416622771) (lf 91265639432212) (lf 12416622771) (lf 12416622771)) (lf 1908841) (lf 3244381)) (node (node (lf 5570453523) (lf 122606687084582) (lf 5570453523) (lf 5570453523)) (node (lf 16980074653) (lf 11006738468) (lf 16980074653) (lf 16980074653)) (lf 8255332403) (lf 14362632278)) (node (node (lf 87971467575436) (lf 122607895478328) (lf 87971467575436) (lf 87971467575436)) (node (lf 129206509478091) (lf 13288439878) (lf 129206509478091) (lf 129206509478091)) (lf 1007727) (lf 7527172385566955733016))) (node (node (node (lf 9463472261) (lf 109964048269376) (lf 9463472261) (lf 9463472261)) (node (lf 164933992218636) (lf 74774576070664) (lf 164933992218636) (lf 164933992218636)) (lf 1843297) (lf 3211559)) (node (node (lf 81000833945388945089052676) (lf 8043708256622689763380) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7010591510958326464662) (lf 13556596756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1080992019110461640) (lf 3211625)) (node (node (lf 10268893319) (lf 122604942409740) (lf 10268893319) (lf 10268893319)) (node (lf 1564855) (lf 891803992932794406) (lf 1564855) (lf 1564855)) (lf 16712130791) (lf 6862891436130552741904)) (node (node (lf 1564827) (lf 15571083368) (lf 1564827) (lf 1564827)) (node (lf 13758972044) (lf 15570141288) (lf 13758972044) (lf 13758972044)) (lf 9445859000902036996286) (lf 112160655638556))) (node (node (node (lf 13355786375) (lf 138551887888456) (lf 13355786375) (lf 13355786375)) (node (lf 12886327440) (lf 6272640659568023879692) (lf 12886327440) (lf 12886327440)) (lf 1925351) (lf 3350935)) (node (node (lf 3154255887) (lf 7896125303430559924288) (lf 3154255887) (lf 3154255887)) (node (lf 101717107974297) (lf 91270471270436) (lf 101717107974297) (lf 101717107974297)) (lf 68727060930637) (lf 3342709)) (node (node (lf 101715094462601) (lf 1004400584444756004) (lf 101715094462601) (lf 101715094462601)) (node (lf 1876173) (lf 93464663048234) (lf 1876173) (lf 1876173)) (lf 16712130793) (lf 6862999522521609830416)) (node (node (lf 6509830161) (lf 630578721870413832) (lf 6509830161) (lf 6509830161)) (lf 1108007568553853078) (lf 17249018097) (lf 8043681221830785957916))) (node (node (node (lf 84122371432583) (lf 138552827412566) (lf 84122371432583) (lf 84122371432583)) (node (lf 6863008549520194945170) (lf 891789699818504204) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7449944167) (lf 3391821)) (node (node (lf 1224988445433233416) (lf 8265105227498765598796) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11585104751532957843482) (lf 7453313358275015016484) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 8855513644349823500462) (lf 10939924496)) (node (node (lf 12550627475) (lf 122606687240230) (lf 12550627475) (lf 12550627475)) (node (lf 180324806475784) (lf 891813888537444408) (lf 180324806475784) (lf 180324806475784)) (lf 16846315739) (lf 98966247473176)) (node (node (lf 1351843) (lf 90169080578056) (lf 1351843) (lf 1351843)) (lf 1117015867253129368) (lf 3211529) (lf 98967723868206)))) (node (node (node (node (lf 1335431) (lf 109963377180726) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 828737105475076104) (lf 1400875) (lf 1400875)) (lf 68725718491165) (lf 3522845)) (node (node (lf 13624254603) (lf 8855274923874838855732) (lf 13624254603) (lf 13624254603)) (node (lf 101167217918116) (lf 93465736462356) (lf 101167217918116) (lf 101167217918116)) (lf 66527500738633) (lf 3408225)) (node (node (lf 29139004497941) (lf 1004396184519131144) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980025501) (lf 1044925280483508260) (lf 16980025501) (lf 16980025501)) (lf 68727597867061) (lf 15033172035)) (node (node (lf 221207) (lf 122608834936902) (lf 221207) (lf 221207)) (node (lf 981897982156300426) (lf 13556662346) (lf 981897982156300426) (lf 981897982156300426)) (lf 2105591) (lf 8855355973274968883224))) (node (node (node (lf 1155205) (lf 119859653066816) (lf 1155205) (lf 1155205)) (node (lf 11745452175) (lf 801717702841499660) (lf 11745452175) (lf 11745452175)) (lf 12987084341976450695200) (lf 3457327)) (node (node (lf 86321394720901) (lf 8855419039062914973748) (lf 86321394720901) (lf 86321394720901)) (node (lf 9076653868811560468630) (lf 15570108436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1925227) (lf 3244397)) (node (node (lf 14429642899) (lf 122606686879764) (lf 14429642899) (lf 14429642899)) (node (lf 1441222253865320504) (lf 97867943788586) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 16577880247) (lf 98965710602256)) (node (node (lf 1826967) (lf 950367) (lf 1826967) (lf 1826967)) (node (lf 999912930287337614) (lf 127550597431378) (lf 999912930287337614) (lf 999912930287337614)) (lf 8658067553) (lf 123155772080156))) (node (node (node (lf 13355901063) (lf 123158993305676) (lf 13355901063) (lf 13355901063)) (node (lf 131954281660560) (lf 7305676342096147333132) (lf 131954281660560) (lf 131954281660560)) (lf 1089999768121016482) (lf 3473729)) (node (node (lf 9731956871) (lf 9298140903429819285568) (lf 9731956871) (lf 9731956871)) (node (lf 106115288703129) (lf 7453250307880231714852) (lf 106115288703129) (lf 106115288703129)) (lf 110016824881924623630630988) (lf 3449251)) (node (node (lf 10805780617) (lf 11006631972) (lf 10805780617) (lf 10805780617)) (node (lf 98531217785703672605851654) (lf 828760194145517618) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 141303956185273) (lf 8043591143241168617488)) (node (node (lf 12953329821) (lf 891787497707831304) (lf 12953329821) (lf 12953329821)) (lf 1761433) (lf 17248952513) (lf 8265060165114212745244))) (node (node (node (lf 110511187435657) (lf 138553095848026) (lf 110511187435657) (lf 110511187435657)) (node (lf 8929061901273685835922) (lf 9396125708) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 7986798631) (lf 3490127)) (node (node (lf 9731956877) (lf 8855446073854818779212) (lf 9731956877) (lf 9731956877)) (node (lf 12550758555) (lf 7453376408669798318116) (lf 12550758555) (lf 12550758555)) (lf 1657386792662171752) (lf 1008895937198424092)) (node (node (lf 14698373275) (lf 122606955675690) (lf 14698373275) (lf 14698373275)) (node (lf 13490512009) (lf 127555697705016) (lf 13490512009) (lf 13490512009)) (lf 16846119099) (lf 109961363914776)) (node (node (lf 1351717) (lf 738665112927502344) (lf 1351717) (lf 1351717)) (lf 104576584825608357357961242) (lf 3293453) (lf 123156980039726))))) (node (node (node (node (node (lf 155653) (lf 105565196386356) (lf 155653) (lf 155653)) (node (lf 1026919682161262724) (lf 7453250292487068925960) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 137453853434010) (lf 3522833)) (node (node (lf 900803498022609030) (lf 138554572243056) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 29140480991253) (lf 765702099425329172) (lf 29140480991253) (lf 29140480991253)) (lf 15638257831) (lf 3359063)) (node (node (lf 10805715081) (lf 9298167932724164952142) (lf 10805715081) (lf 10805715081)) (node (lf 138001260109979) (lf 891802893958037540) (lf 138001260109979) (lf 138001260109979)) (lf 17248952553) (lf 12215148598)) (node (node (lf 10477894764999764770828) (lf 122607492546610) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15638012041) (lf 1044936275599786040) (lf 15638012041) (lf 15638012041)) (lf 68727329366109) (lf 131951596797976))) (node (node (node (lf 1089541) (lf 136351656640566) (lf 1089541) (lf 1089541)) (node (lf 1053937981793255562) (lf 9127559176) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 778331) (lf 3178789)) (node (node (lf 13624500363) (lf 9298059832039456702516) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407757334) (lf 97863783038996) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 136905372803303) (lf 3539297)) (node (node (lf 10182836931263069331460) (lf 122604673974280) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 138551351476380) (lf 90167738990628) (lf 138551351476380) (lf 138551351476380)) (lf 13724936101522781798452) (lf 1008926174237950042)) (node (node (lf 1319067) (lf 122609103437898) (lf 1319067) (lf 1319067)) (node (lf 59929625469003) (lf 753746) (lf 59929625469003) (lf 59929625469003)) (lf 2056431) (lf 9298140881439586730008))) (node (node (node (lf 2617319431) (lf 112163608428616) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971431) (lf 6789140486433576091660) (lf 131403384971431) (lf 131403384971431)) (lf 942183) (lf 3326259)) (node (node (lf 918813498284261508) (lf 7527172404258653405242) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737953558553) (lf 7248510996) (lf 35737953558553) (lf 35737953558553)) (lf 16040943819) (lf 3482023)) (node (node (lf 1253401) (lf 1826836) (lf 1253401) (lf 1253401)) (node (lf 2105537) (lf 891806191956049962) (lf 2105537) (lf 2105537)) (lf 66528440393833) (lf 119856431841296)) (node (node (lf 2214830097) (lf 630578715964833800) (lf 2214830097) (lf 2214830097)) (lf 12470512451469747699730) (lf 8657969249) (lf 7527082315773431414812))) (node (node (node (lf 40133315338245) (lf 131955220676686) (lf 40133315338245) (lf 40133315338245)) (node (lf 32439284424723) (lf 6789203536828359393292) (lf 32439284424723) (lf 32439284424723)) (lf 7852630117) (lf 3260743)) (node (node (lf 11745222791) (lf 9298077857433082495048) (lf 11745222791) (lf 11745222791)) (node (lf 1116994424628740248) (lf 765702104391434276) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 16175194347) (lf 3416479)) (node (node (lf 3959660571) (lf 122606553235492) (lf 3959660571) (lf 3959660571)) (node (lf 963883583378350214) (lf 11946262578) (lf 963883583378350214) (lf 963883583378350214)) (lf 8389615707) (lf 9298077826646756917264)) (node (node (lf 12953329809) (lf 74774038609928) (lf 12953329809) (lf 12953329809)) (lf 2040033) (lf 3195139) (lf 8265105201110486532124)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117659824472116) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 765686710691774472) (lf 100617059360903) (lf 100617059360903)) (lf 53332555816989) (lf 3293461)) (node (node (lf 2885804043) (lf 8043591159733843034158) (lf 2885804043) (lf 2885804043)) (node (lf 64325255864357) (lf 1044925280483049492) (lf 64325255864357) (lf 64325255864357)) (lf 16577781927) (lf 3391835)) (node (node (lf 1812111379) (lf 9150666047623862812768) (lf 1812111379) (lf 1812111379)) (node (lf 16980123835) (lf 11006525476) (lf 16980123835) (lf 16980123835)) (lf 7852679219) (lf 13423108168)) (node (node (lf 10478164982626875768844) (lf 14966784056) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 99740291179273090748661770) (lf 101162855268408) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 17181942010) (lf 7527082313574408159256))) (node (node (node (lf 1409392645) (lf 123157785346106) (lf 1409392645) (lf 1409392645)) (node (lf 7315218445) (lf 74772965376008) (lf 7315218445) (lf 7315218445)) (lf 1827035) (lf 3309861)) (node (node (lf 42333143965709) (lf 8265060178308352278580) (lf 42333143965709) (lf 42333143965709)) (node (lf 135802102669479) (lf 108857825738772) (lf 135802102669479) (lf 135802102669479)) (lf 136905372803273) (lf 3309923)) (node (node (lf 3691175955) (lf 1004413776973873164) (lf 3691175955) (lf 3691175955)) (node (lf 516143) (lf 101166210285606) (lf 516143) (lf 516143)) (lf 8121147447) (lf 8264825971336519286800)) (node (node (lf 1826977) (lf 778332) (lf 1826977) (lf 1826977)) (node (lf 1495245658989871116) (lf 15570108508) (lf 1495245658989871116) (lf 1495245658989871116)) (lf 2023647) (lf 100066027552796))) (node (node (node (lf 9597689991) (lf 123158724870216) (lf 9597689991) (lf 9597689991)) (node (lf 16174817455) (lf 8560027917512914272268) (lf 16174817455) (lf 16174817455)) (lf 1925349) (lf 3359035)) (node (node (lf 1171471) (lf 8043681241621995257920) (lf 1171471) (lf 1171471)) (node (lf 66524816023605) (lf 7785512980) (lf 66524816023605) (lf 66524816023605)) (lf 15772246187) (lf 3195253)) (node (node (lf 10330320810210796666888) (lf 14966226964) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1679561) (lf 127554758180906) (lf 1679561) (lf 1679561)) (lf 66528306077753) (lf 138548129792016)) (node (node (lf 4362346521) (lf 76974940848136) (lf 4362346521) (lf 4362346521)) (lf 12618104422856248672278) (lf 17249050865) (lf 9297969746852769595420))) (node (node (node (lf 9740205143286557491204) (lf 123159664394326) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 100617462112403) (lf 108861046964236) (lf 100617462112403) (lf 100617462112403)) (lf 15638241445) (lf 3244363)) (node (node (lf 1187857) (lf 9150666034429723279432) (lf 1187857) (lf 1187857)) (node (lf 11584834533905444192282) (lf 8560090981101837107236) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 16040943823) (lf 3383707)) (node (node (lf 10537361547) (lf 1004411579695415334) (lf 10537361547) (lf 10537361547)) (node (lf 1646665) (lf 1044932977870307378) (lf 1646665) (lf 1646665)) (lf 16980599019) (lf 8043483061248158040088)) (node (node (lf 319523) (lf 6789140484234552836104) (lf 319523) (lf 319523)) (lf 2039961) (lf 3318163) (lf 9298140883638609985564)))) (node (node (node (node (lf 1335429) (lf 136351522422836) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 801715508247674888) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 68725987057741) (lf 3391773)) (node (node (lf 9597722763) (lf 7379535397975390371892) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740197) (lf 801734195516096532) (lf 101716973740197) (lf 101716973740197)) (lf 66528037642343) (lf 3293533)) (node (node (lf 12013723795) (lf 122608834625599) (lf 12013723795) (lf 12013723795)) (node (lf 12953493661) (lf 11006804004) (lf 12953493661) (lf 12953493661)) (lf 7718199347) (lf 14631067738)) (node (node (lf 270363) (lf 13288333382) (lf 270363) (lf 270363)) (node (lf 113813212455051) (lf 13288505414) (lf 113813212455051) (lf 113813212455051)) (lf 974959) (lf 8043681219631762702360))) (node (node (node (lf 11074084997) (lf 112163071557696) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 74774576201736) (lf 1433647) (lf 1433647)) (lf 1585337444088922204) (lf 3326247)) (node (node (lf 86321394720907) (lf 8855364995867386429492) (lf 86321394720907) (lf 86321394720907)) (node (lf 9076653869361651925158) (lf 111057922768916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1117020816129425608) (lf 3309929)) (node (node (lf 12282175639) (lf 122604942622732) (lf 12282175639) (lf 12282175639)) (node (lf 1564847) (lf 11140956198) (lf 1564847) (lf 1564847)) (lf 16712130775) (lf 7526974222785304559632)) (node (node (lf 1826971) (lf 1564780) (lf 1826971) (lf 1826971)) (node (lf 12322920488879339945998) (lf 15570206824) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 2105473) (lf 113260167282716))) (node (node (node (lf 11208351879) (lf 113263388508236) (lf 11208351879) (lf 11208351879)) (node (lf 16107700398) (lf 7305658327697637818380) (lf 16107700398) (lf 16107700398)) (lf 1990887) (lf 3375425)) (node (node (lf 5301739535) (lf 8043699256020504772672) (lf 5301739535) (lf 5301739535)) (node (lf 136901614297269) (lf 747687705345048612) (lf 136901614297269) (lf 136901614297269)) (lf 8389533805) (lf 3252619)) (node (node (lf 10268893321) (lf 1004411579561197604) (lf 10268893321) (lf 10268893321)) (node (lf 1679493) (lf 93465736871978) (lf 1679493) (lf 1679493)) (lf 136905775456441) (lf 7527082309176361648144)) (node (node (lf 6510092321) (lf 738665108095533064) (lf 6510092321) (lf 6510092321)) (lf 1843415) (lf 17249018081) (lf 8265042150715703230492))) (node (node (node (lf 110511187370119) (lf 123159932829786) (lf 110511187370119) (lf 110511187370119)) (node (lf 8929061901273753084066) (lf 9395912716) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 7986815079) (lf 3490125)) (node (node (lf 1224996691971784716) (lf 8265123241897275113548) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12550824107) (lf 101166076067876) (lf 12550824107) (lf 12550824107)) (lf 1974385) (lf 10939990040)) (node (node (lf 14698111123) (lf 122606687453222) (lf 14698111123) (lf 14698111123)) (node (lf 180326886875144) (lf 111063023042616) (lf 180326886875144) (lf 180326886875144)) (lf 16846315707) (lf 100065759117336)) (node (node (lf 1368227) (lf 738665111182671880) (lf 1368227) (lf 1368227)) (lf 1794139) (lf 3260681) (lf 105564793733166)))) (node (node (node (node (lf 1204363) (lf 112162400469046) (lf 1204363) (lf 1204363)) (node (lf 3959808043) (lf 108860778528776) (lf 3959808043) (lf 3959808043)) (lf 12839492374438441861196) (lf 3408159)) (node (node (lf 11476787339) (lf 9297996781644673400884) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 93466273333268) (lf 1499191) (lf 1499191)) (lf 66528037642313) (lf 3440993)) (node (node (lf 83417800140907063963435012) (lf 1004411577682149384) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105565599989916) (lf 90167201988644) (lf 105565599989916) (lf 105565599989916)) (lf 13724936103172250681444) (lf 16107462768)) (node (node (lf 221199) (lf 122608835002438) (lf 221199) (lf 221199)) (node (lf 1053955576194228362) (lf 127556905664586) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 2105583) (lf 9298077831044803428376))) (node (node (node (lf 1351813) (lf 123158187999296) (lf 1351813) (lf 1351813)) (node (lf 16040452267) (lf 9395404812) (lf 16040452267) (lf 16040452267)) (lf 1585337444088922144) (lf 3162419)) (node (node (lf 112709673787525) (lf 9298140896832749518900) (lf 112709673787525) (lf 112709673787525)) (node (lf 1515577) (lf 884756) (lf 1515577) (lf 1515577)) (lf 7315742795) (lf 3285391)) (node (node (lf 12282159239) (lf 122607492284436) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705568800) (lf 801734199945347114) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16577781943) (lf 100065222246416)) (node (node (lf 1564815) (lf 1826932) (lf 1564815) (lf 1564815)) (node (lf 1071978770998050958) (lf 7785513042) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8658067521) (lf 131951865233436))) (node (node (node (lf 13356032135) (lf 131955086458956) (lf 13356032135) (lf 13356032135)) (node (lf 16107700368) (lf 93467883945996) (lf 16107700368) (lf 16107700368)) (lf 1876069) (lf 3506497)) (node (node (lf 11745239183) (lf 8855446067257749012544) (lf 11745239183) (lf 11745239183)) (node (lf 136902151184565) (lf 93469494558756) (lf 136902151184565) (lf 136902151184565)) (lf 1957999) (lf 3539321)) (node (node (lf 12416458905) (lf 14966620196) (lf 12416458905) (lf 12416458905)) (node (lf 98531217821732469624815622) (lf 828760195219259442) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 17249018041) (lf 8855247882485865283600)) (node (node (lf 15100813469) (lf 909801896485748744) (lf 15100813469) (lf 15100813469)) (lf 15101255881) (lf 17248821441) (lf 9150503880653881835548))) (node (node (node (lf 684626317392527492) (lf 131956428636256) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1482805) (lf 9396191244) (lf 1482805) (lf 1482805)) (lf 6912794663) (lf 3162451)) (node (node (lf 9731956873) (lf 9150593979034708475980) (lf 9731956873) (lf 9731956873)) (node (lf 16845856939) (lf 108862657576996) (lf 16845856939) (lf 16845856939)) (lf 1657395039200723052) (lf 11678277678)) (node (node (lf 8043618171440365453450) (lf 122606955888682) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13490512009) (lf 12348915768) (lf 13490512009) (lf 13490512009)) (lf 9298289549712696230074) (lf 112160387203096)) (node (node (lf 10773348927598900822020) (lf 738665113464373256) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 104576584825608357357895706) (lf 3375377) (lf 131953073193006))))) (node (node (node (node (node (lf 155655) (lf 109963242962996) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 93467615510536) (lf 1368103) (lf 1368103)) (lf 1126021967331803290) (lf 3178773)) (node (node (lf 900803498022609028) (lf 138555109113976) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 64324987412517) (lf 891802890870751252) (lf 64324987412517) (lf 64324987412517)) (lf 16040911047) (lf 3424599)) (node (node (lf 720655664502898824) (lf 9298140915524447191126) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9224227823600260169882) (lf 111061680865316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 140753663541480) (lf 12483584058)) (node (node (lf 10478164982626875818004) (lf 122607492825138) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1663051) (lf 101162318266424) (lf 1663051) (lf 1663051)) (lf 14020102025499227619436) (lf 136349643374616))) (node (node (node (lf 872488965) (lf 138550679928886) (lf 872488965) (lf 872488965)) (node (lf 1053944578863022218) (lf 127552476479496) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 778327) (lf 3195173)) (node (node (lf 1155085) (lf 7600977391653600460852) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 12348489748) (lf 101717107957927) (lf 101717107957927)) (lf 132506789404873) (lf 3162467)) (node (node (lf 1237015) (lf 122604674187272) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 6789167522324991524902) (lf 532543) (lf 532543)) (lf 13724936103172250566708) (lf 5756068777307456864272)) (node (node (lf 1319063) (lf 671807) (lf 1319063) (lf 1319063)) (node (lf 51132458688525) (lf 15570108498) (lf 51132458688525) (lf 51132458688525)) (lf 2056415) (lf 9298167903037351002136))) (node (node (node (lf 4764803079) (lf 113263120072776) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971407) (lf 7305649320498383061004) (lf 131403384971407) (lf 131403384971407)) (lf 942187) (lf 3359031)) (node (node (lf 918820095555379338) (lf 9298077849736501100602) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 66524816023607) (lf 7785381908) (lf 66524816023607) (lf 66524816023607)) (lf 16040943787) (lf 3506545)) (node (node (lf 13745439023113) (lf 14965948436) (lf 13745439023113) (lf 13745439023113)) (node (lf 581699) (lf 111062083518506) (lf 581699) (lf 581699)) (lf 66528440393785) (lf 123154966773776)) (node (node (lf 4362346525) (lf 6051162634893771505672) (lf 4362346525) (lf 4362346525)) (lf 12470512453668770955282) (lf 8657969217) (lf 8043591149838238384156))) (node (node (node (lf 40133852274697) (lf 136353267253326) (lf 40133852274697) (lf 40133852274697)) (node (lf 92487031301390908245950482) (lf 7305712370893166362636) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 7315693605) (lf 3424585)) (node (node (lf 13892706439) (lf 8265123239698251857992) (lf 13892706439) (lf 13892706439)) (node (lf 1116998273120780440) (lf 7305712384087305895972) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 16175194343) (lf 3506557)) (node (node (lf 6107144219) (lf 122606553301028) (lf 6107144219) (lf 6107144219)) (node (lf 1035941177416278150) (lf 11946328114) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 8389615675) (lf 9298167898639304491024)) (node (node (lf 15100813457) (lf 74774575480840) (lf 15100813457) (lf 15100813457)) (lf 1843353) (lf 3219847) (lf 9298122869240100470812)))) (node (node (node (node (lf 1106053) (lf 119858847760436) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 765686711228645384) (lf 127005875364007) (lf 127005875364007)) (lf 68725718605901) (lf 3408153)) (node (node (lf 5033287691) (lf 9297996778346138517550) (lf 5033287691) (lf 5033287691)) (node (lf 64325255864341) (lf 90167201529876) (lf 64325255864341) (lf 64325255864341)) (lf 15503777959) (lf 3490139)) (node (node (lf 3422724115) (lf 9298240000213807661152) (lf 3422724115) (lf 3422724115)) (node (lf 12550840477) (lf 11006607396) (lf 12550840477) (lf 12550840477)) (lf 7986896947) (lf 13422362691)) (node (node (lf 10537361549) (lf 122607895199800) (lf 10537361549) (lf 10537361549)) (node (lf 99740291233316286277107722) (lf 13288226886) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 1056879) (lf 7527136356769936703512))) (node (node (node (lf 2483134469) (lf 131953878499386) (lf 2483134469) (lf 2483134469)) (node (lf 7315169293) (lf 74774039117832) (lf 7315169293) (lf 7315169293)) (lf 1827031) (lf 3326245)) (node (node (lf 5167521805) (lf 8855355988668131672116) (lf 5167521805) (lf 5167521805)) (node (lf 100617327796375) (lf 108858899480596) (lf 100617327796375) (lf 100617327796375)) (lf 9150666052579048063176) (lf 3342691)) (node (node (lf 5838921751) (lf 9396019212) (lf 5838921751) (lf 5838921751)) (node (lf 1581247) (lf 828753598149492774) (lf 1581247) (lf 1581247)) (lf 7986667575) (lf 85771570872336)) (node (node (lf 1269911) (lf 1826908) (lf 1269911) (lf 1269911)) (node (lf 1495254455082893324) (lf 884828) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 1958111) (lf 105563585773596))) (node (node (node (lf 10134560903) (lf 131954818023496) (lf 10134560903) (lf 10134560903)) (node (lf 16174669969) (lf 738667311950757900) (lf 16174669969) (lf 16174669969)) (lf 1990885) (lf 3391803)) (node (node (lf 1140973579) (lf 9298059838636526469184) (lf 1140973579) (lf 1140973579)) (node (lf 66524279119897) (lf 6789149506826970382372) (lf 66524279119897) (lf 66524279119897)) (lf 1126030764498567338) (lf 3277173)) (node (node (lf 10330428900450345598996) (lf 1004393987374891044) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 15369609417) (lf 11409391658) (lf 15369609417) (lf 15369609417)) (lf 13872528070710259515448) (lf 6641611572038928285712)) (node (node (lf 6509830169) (lf 630578720796672008) (lf 6509830169) (lf 6509830169)) (lf 12618104422856248573974) (lf 17249050849) (lf 8265006121918684200988))) (node (node (node (lf 9740205143287027277830) (lf 131955757547606) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 102816619585683) (lf 8560181039900245147660) (lf 102816619585683) (lf 102816619585683)) (lf 1876133) (lf 3260747)) (node (node (lf 9346855575561) (lf 9298239987019668127816) (lf 9346855575561) (lf 9346855575561)) (node (lf 11585104751532957909034) (lf 801730900873592868) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 16040911055) (lf 3441023)) (node (node (lf 12550643867) (lf 12819152934) (lf 12550643867) (lf 12550643867)) (node (lf 57729259986953) (lf 97864320385074) (lf 57729259986953) (lf 57729259986953)) (lf 16980599003) (lf 8264843990133075312664)) (node (node (lf 352291) (lf 7305649318299359805448) (lf 352291) (lf 352291)) (lf 16711950537) (lf 3326211) (lf 9150593952646429409308)))) (node (node (node (node (lf 1138823) (lf 138550545711156) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 7305739390291907379208) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 53332555702301) (lf 3473693)) (node (node (lf 10403029131) (lf 7527109350565335220276) (lf 10403029131) (lf 10403029131)) (node (lf 12148170917) (lf 11408850964) (lf 12148170917) (lf 12148170917)) (lf 66527500755017) (lf 3318163)) (node (node (lf 12013756563) (lf 1004379691844468744) (lf 12013756563) (lf 12013756563)) (node (lf 16980123829) (lf 90166128164900) (lf 16980123829) (lf 16980123829)) (lf 16577880243) (lf 15033172003)) (node (node (lf 270359) (lf 14966898758) (lf 270359) (lf 270359)) (node (lf 129207314800843) (lf 1044943972449714246) (lf 129207314800843) (lf 129207314800843)) (lf 115457138689183988937637950) (lf 9298059816646293913624))) (node (node (node (lf 1122437) (lf 113262583201856) (lf 1122437) (lf 1122437)) (node (lf 11142328850567594852366) (lf 738667307118788620) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1585320401457348640) (lf 3457325)) (node (node (lf 112709673787531) (lf 9298086853637220974644) (lf 112709673787531) (lf 112709673787531)) (node (lf 9076653869361651925142) (lf 671764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1117024664621465800) (lf 3342697)) (node (node (lf 14429659287) (lf 122604942688268) (lf 14429659287) (lf 14429659287)) (node (lf 1581121) (lf 11141021734) (lf 1581121) (lf 1581121)) (lf 16712130743) (lf 8264843985735028801552)) (node (node (lf 1237135) (lf 884831) (lf 1237135) (lf 1237135)) (node (lf 12322920488879339913230) (lf 950380) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8658067577) (lf 117658213859356))) (node (node (node (lf 13355835527) (lf 117661435084876) (lf 13355835527) (lf 13355835527)) (node (lf 16107552912) (lf 6567806579146423091212) (lf 16107552912) (lf 16107552912)) (lf 1892515) (lf 3408193)) (node (node (lf 5301985295) (lf 8265060184905422045248) (lf 5301985295) (lf 5301985295)) (node (lf 106115288719513) (lf 6567806592340562624548) (lf 106115288719513) (lf 106115288719513)) (lf 7584194637) (lf 3375481)) (node (node (lf 12416393367) (lf 1004413778584485924) (lf 12416393367) (lf 12416393367)) (node (lf 125358017413252) (lf 1044928579286925354) (lf 125358017413252) (lf 125358017413252)) (lf 16712130745) (lf 7600869285471334072336)) (node (node (lf 10805813401) (lf 765686706262409224) (lf 10805813401) (lf 10805813401)) (lf 1761481) (lf 17249018049) (lf 9298059818845317169180))) (node (node (node (lf 84122371432581) (lf 131956025983066) (lf 84122371432581) (lf 84122371432581)) (node (lf 8929043885775664726162) (lf 9395994636) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 7047274567) (lf 3359055)) (node (node (lf 1224996691971784712) (lf 9150566957436944203852) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12550824091) (lf 828752497564123172) (lf 12550824091) (lf 12550824091)) (lf 62129856946281) (lf 10940022812)) (node (node (lf 12550627467) (lf 122606687518758) (lf 12550627467) (lf 12550627467)) (node (lf 1646791) (lf 12348702776) (lf 1646791) (lf 1646791)) (lf 16846250203) (lf 102264782405656)) (node (node (lf 1400995) (lf 738665111853760520) (lf 1400995) (lf 1400995)) (lf 51133398278219) (lf 3293449) (lf 109962840309806)))) (node (node (node (node (lf 1335435) (lf 117659958689846) (lf 1335435) (lf 1335435)) (node (lf 102816082649227) (lf 891787500258377736) (lf 102816082649227) (lf 102816082649227)) (lf 12839492372788972978204) (lf 3440927)) (node (node (lf 13624270987) (lf 7527136372163099492404) (lf 13624270987) (lf 13624270987)) (node (lf 31339772796967) (lf 891810587452260372) (lf 31339772796967) (lf 31339772796967)) (lf 13282196226605860044900) (lf 3473761)) (node (node (lf 10182836931263069331474) (lf 1004413776705437704) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 138551351525556) (lf 90167738859556) (lf 138551351525556) (lf 138551351525556)) (lf 112434676557187077582389300) (lf 16644333688)) (node (node (lf 188431) (lf 13556768842) (lf 188431) (lf 188431)) (node (lf 1053962173263995018) (lf 13556875338) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 2105567) (lf 9298086838244058185752))) (node (node (node (lf 1105927) (lf 131954281152576) (lf 1105927) (lf 1105927)) (node (lf 11745419407) (lf 76973061865484) (lf 11745419407) (lf 11745419407)) (lf 140752589668512) (lf 3227955)) (node (node (lf 112710479126669) (lf 9298167918430513791028) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737953558581) (lf 950292) (lf 35737953558581) (lf 35737953558581)) (lf 7315742763) (lf 3375473)) (node (node (lf 14429642887) (lf 122608834625556) (lf 14429642887) (lf 14429642887)) (node (lf 1441222253865320480) (lf 101166478721066) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 16577650871) (lf 105562780467216)) (node (node (lf 1826959) (lf 14966161490) (lf 1826959) (lf 1826959)) (node (lf 1071978770998018190) (lf 127550597431388) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8658034801) (lf 136349911810076))) (node (node (node (lf 1122313) (lf 136353133035596) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 765688908641288204) (lf 1466419) (lf 1466419)) (lf 7315726437) (lf 3522881)) (node (node (lf 13892722831) (lf 8043699260418551283784) (lf 13892722831) (lf 13892722831)) (node (lf 136901614280857) (lf 765702102780821540) (lf 136901614280857) (lf 136901614280857)) (lf 7584211023) (lf 3187075)) (node (node (lf 12416393353) (lf 122606553022500) (lf 12416393353) (lf 12416393353)) (node (lf 127007486189767) (lf 891810590002561074) (lf 127007486189767) (lf 127007486189767)) (lf 16712016057) (lf 9297969740255699828752)) (node (node (lf 10805780625) (lf 9126969352) (lf 10805780625) (lf 10805780625)) (lf 16711868617) (lf 9482761497348356702400) (lf 9298077833243826683932))) (node (node (node (lf 7379382255801213173892) (lf 136354475212896) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339638579237) (lf 76973062455308) (lf 31339638579237) (lf 31339638579237)) (lf 16040927463) (lf 3227987)) (node (node (lf 88520417976457) (lf 9298167931624653324364) (lf 88520417976457) (lf 88520417976457)) (node (lf 16845856923) (lf 891802892347424804) (lf 16845856923) (lf 16845856923)) (lf 1657395039200723048) (lf 12080021539)) (node (node (lf 1286173) (lf 122606955954218) (lf 1286173) (lf 1286173)) (node (lf 1908937) (lf 12348981304) (lf 1908937) (lf 1908937)) (lf 2072701) (lf 117657945423896)) (node (node (lf 98967120789636) (lf 91268592222216) (lf 98967120789636) (lf 98967120789636)) (lf 138003407790235) (lf 3408145) (lf 136351119769646))))) (node (node (node (node (node (lf 155659) (lf 112162266251316) (lf 155659) (lf 155659)) (node (lf 10847144907794593103878) (lf 765686709618032648) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 53332555817037) (lf 3195157)) (node (node (lf 1138699) (lf 6862999539014284247086) (lf 1138699) (lf 1138699)) (node (lf 64324987412501) (lf 11006148628) (lf 64324987412501) (lf 64324987412501)) (lf 16040911015) (lf 3490135)) (node (node (lf 1204243) (lf 9150593986731289870426) (lf 1204243) (lf 1204243)) (node (lf 12953542837) (lf 909817290856939556) (lf 12953542837) (lf 12953542837)) (lf 1990771) (lf 12886237248)) (node (node (lf 10478164982626875817996) (lf 1004411580903374904) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 58829979623499) (lf 101162855137336) (lf 58829979623499) (lf 58829979623499)) (lf 14020102025499227619420) (lf 138548666662936))) (node (node (node (lf 1409359877) (lf 105565599039546) (lf 1409359877) (lf 1409359877)) (node (lf 2885984269) (lf 9127690248) (lf 2885984269) (lf 2885984269)) (lf 778319) (lf 3227941)) (node (node (lf 1140957189) (lf 7896125296833490157620) (lf 1140957189) (lf 1140957189)) (node (lf 101717107957911) (lf 101161244229652) (lf 101717107957911) (lf 101717107957911)) (lf 136905372803301) (lf 3228003)) (node (node (lf 3691192343) (lf 1004392886252634124) (lf 3691192343) (lf 3691192343)) (node (lf 516155) (lf 93469628776486) (lf 516155) (lf 516155)) (lf 2023543) (lf 83572547584016)) (node (node (lf 1319055) (lf 778322) (lf 1319055) (lf 1319055)) (node (lf 59928551710733) (lf 884818) (lf 59928551710733) (lf 59928551710733)) (lf 2056383) (lf 9298239960631389061144))) (node (node (node (lf 4764852231) (lf 117661166649416) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 90169349013516) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 106994141370981130044981282) (lf 3424567)) (node (node (lf 918820095354028164) (lf 8855419042361449857082) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 66524279136281) (lf 127550597431316) (lf 66524279136281) (lf 66524279136281)) (lf 16846250187) (lf 3539313)) (node (node (lf 18143619751945) (lf 7248273428) (lf 18143619751945) (lf 18143619751945)) (node (lf 614467) (lf 11409178666) (lf 614467) (lf 614467)) (lf 70926621122665) (lf 131951059927056)) (node (node (lf 6509830173) (lf 6272523563778688778248) (lf 6509830173) (lf 6509830173)) (lf 65426781003847) (lf 8657838145) (lf 8264952078723155656732))) (node (node (node (lf 9739988966106397196292) (lf 138552290541646) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 92487031319405306755432466) (lf 101164465455116) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 7852564517) (lf 3539273)) (node (node (lf 13892968591) (lf 9298140907827865796680) (lf 13892968591) (lf 13892968591)) (node (lf 1116998273120764056) (lf 97867541135396) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 16175194319) (lf 3539325)) (node (node (lf 6107389979) (lf 1004400584578973734) (lf 6107389979) (lf 6107389979)) (node (lf 1035945575462789254) (lf 97863783301170) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 8255135803) (lf 85772107743256)) (node (node (lf 15101075617) (lf 6272631650169745866760) (lf 15101075617) (lf 15101075617)) (lf 2040009) (lf 3285391) (lf 8265123215508996046876)))) (node (node (node (node (lf 1138821) (lf 123157382692916) (lf 1138821) (lf 1138821)) (node (lf 819750800901554310) (lf 97865662087176) (lf 819750800901554310) (lf 819750800901554310)) (lf 51133398229021) (lf 3424537)) (node (node (lf 2885902347) (lf 9298077843139431333934) (lf 2885902347) (lf 2885902347)) (node (lf 64324987297813) (lf 11140382740) (lf 64324987297813) (lf 64324987297813)) (lf 9076870068535266164902) (lf 3178845)) (node (node (lf 5570207763) (lf 9298276037806919712880) (lf 5570207763) (lf 5570207763)) (node (lf 16980074677) (lf 127554355527716) (lf 16980074677) (lf 16980074677)) (lf 8255332435) (lf 13825761358)) (node (node (lf 10805813389) (lf 122607895412792) (lf 10805813389) (lf 10805813389)) (node (lf 120410416455883) (lf 13288308806) (lf 120410416455883) (lf 120410416455883)) (lf 1007735) (lf 8265006119719660945432))) (node (node (node (lf 2483200005) (lf 136351925076026) (lf 2483200005) (lf 2483200005)) (node (lf 164933992267788) (lf 74774039199752) (lf 164933992267788) (lf 164933992267788)) (lf 1827023) (lf 3162407)) (node (node (lf 5167620109) (lf 9298077846437966217268) (lf 5167620109) (lf 5167620109)) (node (lf 135801968320663) (lf 108859436351508) (lf 135801968320663) (lf 135801968320663)) (lf 1117024664621465828) (lf 3178857)) (node (node (lf 10268893331) (lf 14966423564) (lf 10268893331) (lf 10268893331)) (node (lf 1564859) (lf 108862791794726) (lf 1564859) (lf 1564859)) (lf 16712130803) (lf 6641530507245635469328)) (node (node (lf 1269903) (lf 15570108511) (lf 1269903) (lf 1269903)) (node (lf 13758980237) (lf 950364) (lf 13758980237) (lf 13758980237)) (lf 1958079) (lf 109961632350236))) (node (node (node (lf 11208302727) (lf 136352864600136) (lf 11208302727) (lf 11208302727)) (node (lf 16174817425) (lf 738667312487628812) (lf 16174817425) (lf 16174817425)) (lf 1876131) (lf 3506491)) (node (node (lf 1140973575) (lf 7600977398250670227520) (lf 1140973575) (lf 1140973575)) (node (lf 66524816023577) (lf 7305658340891777351716) (lf 66524816023577) (lf 66524816023577)) (lf 7584194667) (lf 3309941)) (node (node (lf 10330428900450345598984) (lf 1004396186398179364) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1876169) (lf 11409457194) (lf 1876169) (lf 1876169)) (lf 13872528070710259417144) (lf 6715425569931664982032)) (node (node (lf 4362346513) (lf 8559919828922833928200) (lf 4362346513) (lf 4362346513)) (lf 14430036119) (lf 17249050817) (lf 7527172387765978988572))) (node (node (node (lf 9740205143287027277828) (lf 136353804124246) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 133603213631667) (lf 891789699281633292) (lf 133603213631667) (lf 133603213631667)) (lf 1892455) (lf 3293515)) (node (node (lf 18143082815497) (lf 8265069198701746569292) (lf 18143082815497) (lf 18143082815497)) (node (lf 11585104751532957909018) (lf 7305739405685070168100) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16040714415) (lf 3506559)) (node (node (lf 14698127515) (lf 14966636582) (lf 14698127515) (lf 14698127515)) (node (lf 180326886875206) (lf 8560181064089500958776) (lf 180326886875206) (lf 180326886875206)) (lf 16980598971) (lf 9297861658262689251352)) (node (node (lf 417827) (lf 7453223270889304653832) (lf 417827) (lf 417827)) (lf 16711753881) (lf 3350935) (lf 9298167905236374257692)))) (node (node (node (node (lf 1204359) (lf 105565330604086) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 101164197019656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 68725987057693) (lf 3490077)) (node (node (lf 11476770955) (lf 8043618184630142189620) (lf 11476770955) (lf 11476770955)) (node (lf 12416622757) (lf 93464662720532) (lf 12416622757) (lf 12416622757)) (lf 66528037642341) (lf 3375457)) (node (node (lf 97866870866067) (lf 1004393985495842824) (lf 97866870866067) (lf 97866870866067)) (node (lf 16980123805) (lf 90167201906724) (lf 16980123805) (lf 16980123805)) (lf 16846315699) (lf 15033720928)) (node (node (lf 270351) (lf 122608834723910) (lf 270351) (lf 270351)) (node (lf 1053962173398221003) (lf 108859436662854) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 2105595) (lf 8265060162915189489688))) (node (node (node (lf 11074117765) (lf 117660629778496) (lf 11074117765) (lf 11074117765)) (node (lf 11745452199) (lf 765688905285664780) (lf 11745452199) (lf 11745452199)) (lf 12987084341976450695200) (lf 3359023)) (node (node (lf 112710479093899) (lf 8265123228703135580212) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076653869361651826838) (lf 753684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1117024664621449416) (lf 3178861)) (node (node (lf 12282159251) (lf 122606552645652) (lf 12282159251) (lf 12282159251)) (node (lf 1441187619047669792) (lf 6789203553321033809962) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 16577880279) (lf 9297861653864642740240)) (node (node (lf 1564823) (lf 1826924) (lf 1564823) (lf 1564823)) (node (lf 1071978770998051014) (lf 7785381970) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8658067569) (lf 119857237147676))) (node (node (node (lf 11208417415) (lf 119860458373196) (lf 11208417415) (lf 11208417415)) (node (lf 131954281660560) (lf 6789167508031340363788) (lf 131954281660560) (lf 131954281660560)) (lf 1990891) (lf 3440961)) (node (node (lf 9731956875) (lf 9298077853035035983936) (lf 9731956875) (lf 9731956875)) (node (lf 136902151184567) (lf 7305676355290286866468) (lf 136902151184567) (lf 136902151184567)) (lf 8389501005) (lf 3424633)) (node (node (lf 101715631349897) (lf 12819136548) (lf 101715631349897) (lf 101715631349897)) (node (lf 47834058006599) (lf 101167015591986) (lf 47834058006599) (lf 47834058006599)) (lf 17249018089) (lf 7896017190651223769104)) (node (node (lf 10805813393) (lf 801715503818244104) (lf 10805813393) (lf 10805813393)) (lf 2040023) (lf 17248952545) (lf 8043699236229295472668))) (node (node (node (lf 110511187370117) (lf 136354072559706) (lf 110511187370117) (lf 110511187370117)) (node (lf 8929061900174174208146) (lf 127552744914956) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 7047274535) (lf 3440975)) (node (node (lf 1224996691971768328) (lf 9298140910026889052236) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 16845856947) (lf 828752498637864996) (lf 16845856947) (lf 16845856947)) (lf 13577380161132323242088) (lf 981874339434151964)) (node (node (lf 14698111115) (lf 12819185706) (lf 14698111115) (lf 14698111115)) (node (lf 15638012103) (lf 12348784696) (lf 15638012103) (lf 15638012103)) (lf 16846250171) (lf 105563317338136)) (node (node (lf 1466531) (lf 8560027915313891016712) (lf 1466531) (lf 1466531)) (lf 67626206978123) (lf 3178765) (lf 112161863598126)))) (node (node (node (node (lf 1335443) (lf 123157516910646) (lf 1335443) (lf 1335443)) (node (lf 837765199679471754) (lf 909801898767892488) (lf 837765199679471754) (lf 837765199679471754)) (lf 1826911) (lf 3473695)) (node (node (lf 11476885643) (lf 7527172400960118521908) (lf 11476885643) (lf 11476885643)) (node (lf 65424633258023) (lf 11945787412) (lf 65424633258023) (lf 65424633258023)) (lf 13282160193960349040712) (lf 3490145)) (node (node (lf 10182836929063844724740) (lf 9127583752) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138551351525532) (lf 1044925280752042020) (lf 138551351525532) (lf 138551351525532)) (lf 13724936103172250681396) (lf 16912769148)) (node (node (lf 516119) (lf 14966931530) (lf 516119) (lf 516119)) (node (lf 1053962173398212746) (lf 13556940874) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 2105535) (lf 9298122867041077215256))) (node (node (node (lf 1006706695) (lf 136352327729216) (lf 1006706695) (lf 1006706695)) (node (lf 16040452263) (lf 6125057699778824273932) (lf 16040452263) (lf 16040452263)) (lf 843877) (lf 3277107)) (node (node (lf 112710479093893) (lf 9298239976024551850036) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772813337) (lf 7248429076) (lf 31339772813337) (lf 31339772813337)) (lf 7449960491) (lf 3441009)) (node (node (lf 14429905047) (lf 122609103093780) (lf 14429905047) (lf 14429905047)) (node (lf 1581241) (lf 108863060230186) (lf 1581241) (lf 1581241)) (lf 9150697582724241866934) (lf 109960827043856)) (node (node (lf 8191210140627507527822) (lf 14966227026) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 63228026216531) (lf 7785513052) (lf 63228026216531) (lf 63228026216531)) (lf 8658034785) (lf 138548935098396))) (node (node (node (lf 40133315338247) (lf 138552156323916) (lf 40133315338247) (lf 40133315338247)) (node (lf 32439284441139) (lf 8560054939110678544396) (lf 32439284441139) (lf 32439284441139)) (lf 7852597349) (lf 3547567)) (node (node (lf 11745222795) (lf 8265060189303468556360) (lf 11745222795) (lf 11745222795)) (node (lf 864792845495992472) (lf 8560054952304818077732) (lf 864792845495992472) (lf 864792845495992472)) (lf 7584210991) (lf 3219847)) (node (node (lf 828750302635278472) (lf 122606553104420) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 113812943986823) (lf 891810590539431986) (lf 113812943986823) (lf 113812943986823)) (lf 1153058410315186360) (lf 7527109330774125920272)) (node (node (lf 12953329817) (lf 74772964868104) (lf 12953329817) (lf 12953329817)) (lf 14430052505) (lf 3162371) (lf 9298086840443081441308))) (node (node (node (lf 900799099506311300) (lf 138553498501216) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339638579221) (lf 1044912086612508684) (lf 31339638579221) (lf 31339638579221)) (lf 16577798375) (lf 3277139)) (node (node (lf 9731940489) (lf 9298239989218691383372) (lf 9731940489) (lf 9731940489)) (node (lf 102816351084699) (lf 8560181053094384680996) (lf 102816351084699) (lf 102816351084699)) (lf 1657395039200706664) (lf 12080930868)) (node (node (lf 51129237069845) (lf 1004411580500721714) (lf 51129237069845) (lf 51129237069845)) (node (lf 1646729) (lf 101162318184504) (lf 1646729) (lf 1646729)) (lf 68727732084829) (lf 119856968712216)) (node (node (lf 125356406513826) (lf 6567806576947399835656) (lf 125356406513826) (lf 125356406513826)) (lf 137453853434058) (lf 3457297) (lf 100067638165556))))))
set_option maxRecDepth 524288 in
private def p19849 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcc5f146ef8b72105c21b46ed8d3e10da375c6c109f51ba610c82f08dc707cc60846e181ae2f52286c3310a190a7e0f5829e8cff0a2c33f46dd8b6e30ca36cc46318051b4e2158c628d9b314462546c3885230da350c32518611a561a28be88d1b07a460640fd806203f211ac32b0469197e0e78bce86b70d141ad42a386520a8a104c1eb0411081e0f5820687170d1c1c542ed864e0bb20fdc1e903f5099e0f7826686770c9419d4339864a0ce219bc325066d0f0e1a483c286b30d141ac43c186920f021fdc42307f50ece21383b28cbb197c32e46038cbe180a0d0c6a10341185e35086168ce71a8433946798d4219e2328c6a10d19180635086008c231a84308400b8ca2002a316c6510c59190e32886428bd31a542f446938d2a1a4a2fcc6950bf11a0634a86808d831b0c36046398d8618e231ac6c30c691a1636c86848ccb1b6433246bb8dc61b82345c6e30d1519c637186708c9b1b8c32646a98dd61aa2344c6eb0d111a0e37586828ceb1bac33a464b8dd6192a322c6eb0c891ab635d86cc8d231b4c348466b8da619aa352c6dd0d49177e36e85de8cf71b7433d45958dde1652355c6ed0b291aa63748594888f1aa422346a78d4e111a352c6a5088d188635684468c3f1aac22341a18c42068230ec61f034117b630e81a0801717b400545e98bd2002a2f1c5e30015177e2ef800a85d70c9c17542ef864e0bba178c32705e10fe621183f8879710941e543cd884a0f321dac42707690e361a3838c87130d1c1c443c586920f1221bc421086d10ce2108432886b108421a4c6f83ea31ba634c1d318d107f60f881fc8873074421c4bc38b8e2f0a60ac32718292fc60f88bf0983b10ac60e42478666091a0ffc1f103fd087e0fa821e844707d4111422183ea08821ffc42b07fd0ee621783b8876f10bc1db43bd885e0ef2159c33105650ade19882b685730cc415c4305865e0c1210ac1f3042908460f98210842f07cc10b422583ea0892138c1f704e109d60fb8274841f07cc10743d1885a0f42158c33105610ad619882b484f307dc13c427383ee09ca13bc1f704ed100e2158402880310ac20044058856101221ec429087931060fa8c40840707c410145eb83e617aa638c10d04ca30bc090460f8db2183a30dc61b03411a1e35086868c8f1b643234c6f8472026c1114c6d8c161b3a245c48b0906157a635c05b091a0da2071c0e301be0082634c4210b8e10da633c8310ef20b0c40c4c6583e2120c5f2800d0429318e0bb80d7037d31860e386a3030a186632f86189837074c60d4c5f80f231760ee815e8877108421d4c5b890612ca62cc4e509c6116262bc33102660ac262ac1690041314e34d86d78db21b5a628cc510eee0b143b94c51859e0b1c40b44af890612ba61dc46d1875313e2cc85a10b15312e62587849823172c6088c4708b1306e21085c7086e306c5e44c4d834606b40af4c4b907e0b0c4114c49835606e40af4c478916121c2d8426583de0992622c1d502bd30462e58c10988701ac359c6b30beb1a542fa450d856e04cc09d808088f307cc2418210853f11e4286829f088e08242f786ac9883132c0518224987f16d428c8586840711b401d82028c171a543054c3d8a0614042d841fd806e07f233fc46703d219fc35d862903f530ee01d820098731144229857a979b12345e6420d8b4e168c2d0820d057206d41234c378bb610f261ac4df0656034411a433d8b720c940e9833c9867137c26984fa986316ec19d44398842170c21c4c2f8c761812616c0c90b9216c2615c42f085a0da22acc5530ab216c231dc6dd0c7530a626984d511f9309e0ee8c2581ba0412150c32905412f0e1928bc2873302641cc46378ca606ee3758636835306a40dd81048c271a642b4c6e30c2503262b5856908b10316062800f0191084e0f98212984702641cd4bcd83e62f32610c19b01e50eee21780e70775307e04c839c983b15c42014c1b8cb61a7e350869e983311ac60bc037040130562b3816705dd304e19785771823138c2d84c0f88560cbc2bc85b0981b11840fd4c0b80d21b7e31285f18dbe17c2604c56f0b61301e2e5858a980b15b42c54c038b06148a600c03101fe030a5ffc17d02411ae636986b881fb063c07e80c08bcf179c366852297fb043c0904bfb8692142408783c497f304845fbc6290c131aec3044bf580720d525f9c38301052fc623581fe810b025c0604083810a003404146cb8aa2155c2d845eb89060aa402b82148bcb117c2f885f50bca17ac36586b30a42110c250462f97e218ba1ddc4ef077518ce21783ba8bdf17bc31946698b2a13f437486eb0d79198636e86688bc317843304bf18dba1aba56cc4bd09762b625f7c33f05cd2fb609a81be97d7179c33f4be988ea0d625f3c46d04011ac62f286b08c7f179c31f4be588d60802318c6df0c612f8e0f881fc8cdf17ac3374be18b7a1532100c1f104012f7e36e862e97bb03dc5edc69d0bff1b0c2ff4bd983ae02e40c8413d827204f40104bd7827604dc0104bd5885603742018401098e0e6a5e9c131025e00825e8c56d02de100a5e7c0d101e92f3602d8214979710ac1c783ba97930c9419e4bc7978e0b2c15e8822978f20fc1608816978b167c2ce805300ae06fa4e1cbc5138600940148a3493872f144e9802d13852f16013802b005e27125e1c1d30675) (ReplayFast.packedGroup 6 0x282e1138a0a93af275c142828713a5275e4eb828f13d1375601a8a33006a00ec11689fa9ba712041b24dd18cf618126e7c6810c8137362d485049b2f365c1e04dcb867e0c726e4c56d07fd371e111845104250fce1478509021e06045fe86050cf60f141f983f5044e287c5058dc589960e726e1c15b02aa06fa69ac2a50429188623b8d348bdf17bc31044a188ea0db425046318c62178a6a3c53d1a8d3706233850b03f6099431d86229b7f071468b4dbd8222144c1e246db8cba1b6a321c2670c8618826ddc5c10a9a1b6c32e833a9b73170419d4db787ea0f126dac5df0c0936ce008801b018536c600a80c29b5f004400d80c69b5b010c0a480669b57152c2904da99b0225da6b6c3f5071925b62d7859f12da35b26d3c0691b4b1acc24f4da388da305a6d0c475093d367e087811e8cc70fc428485410a41179e2f386629b3b00341004d8d8442363410f4d9b86660cb41284d699ad21ffa6afc02f0292357a6c8cd6f0db13406680849e92db36444b64d998786365e5f586629a071184681868c9af304341418d789b2b17a43154d938b4e06c42014d9186620ccc23c4d8f805e0a240a48d789b1b114400a82169b1701441b34d8986fa12d26b6c333065a35b26c3c3811b0b00d41aa4d8388d20df45fa4d81865e0ccc6bd4d7f8442087c225800f040135f608f8c6d0a4135ee04b821e9af3047c5fb868c9aef0db423a835b808a0d6a6bac02f023e2fdc0fd4d7389020d9a6b8c5211adf1ab43144d6d8a0a094a6b5cbdb1aa135a63b882c31005359e1f582de99a7073c6694d6588a60d941e84d0b8a2e342a2c4c5650b11358e5528b7d051e2bca1d9c0d5076535860cd80f49abf01ac36fc6df03f535760bc85790805161e2dc85869ab7035c06c802082d305ac0b48d5980ea01c40104ca199420cea6abc56505dd355629d82b89aa716e420484369a2b074468a4d5183a210ea67cc21b19f1353e20b81869a9b04a429483ca89ef153c2c984f69a97071c0b2840b191d30a6614890d09ae23e26a4c49b1109351e09f83d08edf10243b74d458ac631d26a1c5290a991fae2098415080e1faa3d3c4d50f4d231e2b28563118d3506197816d037d34fe6728c690041347e11184eb1a3d34f627780e7077932660e98c989a0f192c17846eb883213442db81c70dde1bac63a44b78d52341a25ac4b5089212da608c1c30c02185c6084d3b8dde34e65ed80f29a27170c0e88d128c9304b429681a10c920a82687cd0f01e5321e0e88c8701e934de01880c09a6b010c1044d3380ca053a698c4c9044934be08c81c1030934b62b1858898d305a40c84587886e31a42c34c758b7231d261ac21b186934a61c78d288c1b18340c14ceb8152303233bcceb0ced34ae0b981be9a53165c2cd8d27880a06bc31946198c32061a654c4d319511bae34e85910dd5349612e82b49a4706d415b4d218c1e195c19d4d1f899618ca68ec1e70d8534160e98d049a37173421e4c9d83a23272345c68b0d3134660ed8cf69a2f2f240c386170cb5345606980f29a2713740698c0c9a230e141dd466782d205ac01046038c06199a687c5ff0c39341e35e84fa89bf170c0e8843b09be034434b869d037617fc3608c351a0e03ca686c5bb19dd34162e38d04876713841d94d0b8a2a16c2684c4e10469341e11584fa9a0b326c19e4d0389423406358862499ff03440794cfd8b52091a67dc5b9086d33e60b1856505e133de2eb843c97db10b45f64cf58b7633ce5e4858919e31aec32a4cef839e02b46694ced84360bc2355c6ab19d71a141e64ce98b9a320a673c06501e932c60b78cb099cb02fc0c84cd18b8a3342671c5cd191533860cd8cd2991301946444cdf836a057a66ec33b0c22053a66dcbd7056d325e20b8439838e02a421c8c970d3a066c2ff80f299b314b409683cc99af04cc15a4c9589ba325266ac0d3076a0db427e4cd3979232840794cd199561b1c27d46198c321b9a52dc22d14b5333e0b3856705e1328e651823498ef061c63b80f2999b04cc15b4ccb809e084a664c5b90826135c63a4c2183a216e420b84370d321a742b485ff1841331e2eb8c8a998b13a42824cc38906084a660cca1179132fe2dd8bc8997b12341b34cbb89a613e265cc16d063932de0d78104996b05942088cb38ac60fea658c38f0809325e0e38c96995f07540c84cad871e0eea642cc8509f532a62db8ca9087132062b286dd09be086c35e81bb0c96320411a46ed871e16360bc8579080913fe37686e489f313fc2c684f8995707146534ca98d321a7435d86c11949329e2e28bc8994b16242c884fa994716441784ca18c02196a64fc1d30b8e32765e48c9b8cb61a7c21d4231979208c431a86589933171c5e44c978872184c0c34c9581a60eca649c163030d324604c80c6991f061c646c613086d1b1e32e86c69917079421e460d8ad21832644c0f7190f17fc34e843a990b31ec21d4c8383b610f2308c6110cb532060cd82f098ff30cc03f4c7d886e31ee34f86c498f319d42fd4c778bfe18521fcc56307f131d621b8c738b1231a635d869898c72f6c07a4c4b8676196c34f8c68986f02f40c84bdd83a202b45ee84369867012c02681be986317a430f4c218152304661081868b2b06842ca4c0d81e613ec30186c69807139c1de407b802a01ea5f4c4e70a092f5606980f4979f)) (q (ReplayFast.packedGroup 6 0x2a845458aeb16412abe5578b13150e0a1c5734c2b8c2630aa0c5c18b1c7d39ce2c2858f0a9939c61838279053139be53b854b14f52bae143828f15d519de33b83b48be3105c62545e380d217c42f14e6d838e324a735c5290799394e2e1843a95172a845454a9d953a394a306c1c10c1a053262ac095089e02e462a46df8dbe019a70ec0451c3a3682734c2ff037d399e08a81be9ccb113c6434e63827e0ada730c01700f938d6014802d13a128be5138bb106da2e42509c0971409279623d8a2e93af045471a461982ca1864696418b83f2275c4f28283142506260c48193031506160cc81849cbf191c7034e5d8a8212d272dc2f3063d39662e08cdc9caf015c10a4cdd8396337272ac2871505394e5818a85050e2b92715c0951c55394669a83090109393e02683d09c9b0a5c5e74e4b8b7e37b2724c4d309aa238a723c1790609391602d82129c53015c7144e4389a6135442f4e4188ee35b4317c62f093d38fe4eb89fa9c7b072c71dc33b0db6153a71cc17902de0c8271bc059079e0d9a71ac2f504ed38ce2da85190a9938c61118e2f801e00540404e2d839a10ea678c00d19e138ae0c680c09c530aa410a4e1f83a6387a713c095031a031a712c2f90449388e0e58e1e9c430d5c1e64e1f8b8e326e64d8bc29c3b1acc0344ded9bda10ea629c52b0a9d1afe629843a89e31b5c35f4243848613c270dc097018536d66da81209c33216c26b88829c2f08cc6b64e1580a20d92132c10d04c9384e04f82228dc306bc370411186920442324c4250c9132260e48c888a37118c28d4dc1850a37026a2c4091a8935e60178d789a9f071c6a74dfd822a37f26b7c1c71add31ae2058c6a923700bc48d4c09865e3022708c1cf19fd32fe0e28cbe9c1f071c37746c383c61b0a706c03317c9300e06e8c0297a310ac5e84b2f88ea11dc5974c9180720ebc6484e0b88fa11fc2d84dd9890637626c3c4691b0d38262348bf49c0f14ac1504e0582de100a701c05906c535960d681a5032104e600b81391ac9380624283649bff01540df40d983ae03640df4b6b93962d7e513822d13e12b2623b8206955f2abc141828f16c92abe55e8285153d2a7654e828505062aba54eca9d051e2d7a550cac916d60a3c5504ac9850a0a0c5644dfd836606c46dbcd0b04ed36ae21780dd037d363e0e5814c9adf102c21b4d5f883a3566348867c99ab1374069865b0cb2180433c86c119aa03d2275c4eb08b134a61c78d29087a068c0d384050b4618ca68bc1c70b8e345a6a1c4d30b6e13ea69ac097044934ae2cd85a30b151b4e0ee86d31ab210ac6954c8797a6057a635c1651857071c0c34bf98b7e350a4cac02f051e37ba132c50b04c925d6214842b11ca1f4420b88e692a30a3c143895092d7043c6db4969805e2fe40fd495f924e06044af491b851207ea48bc5bf1a95002625d80089227006c00880c092230cfc17048fb8696030a355c42d085e25bc63589948cdf0a9417045e588c20a246c780051abd151e0198200887f250c23a847712ea151c21f827b08de0a3c1438c870bca19bc0068be28cdf30ac69a896a8bcb10b421788fa8a8f11d423b896912ea10fc1468942887f11d423b846f0bca246c4b58473122e10fc4a1447382ba0dfc221c0351be510fe23a847712ea24442398471087e110c20f80271226321c0fd86230c5618a433d860b0d5a19bc08783c3023e0f1429085230252151c2b186aa9227179414b8202922310b4217891318d62442624cd6f03f5181e2f8860692ff00bc08f49678d72136247dc97f18d6259a337c42d085e25c463589968bcb250c23b847512d225d42a5859d0b5612442af866f122e10a42168027029231241f88dfd06d600142f2806a8cdf1674214842d0b561244337855f06fe0fc2337c4750cde265c47d8dff021e11dc4b481431b5537fe61d802f190d37f60a4847508ee36ae21f8443023e182c3678dab12e9246e216842f06ea0d8248bc42d085e246c635891692d310b4217898718d625a2643c42d085e321a6fdc097044524ae215842f075e0e62494c9291bca24aa6fccd21029937de4d083f51379044608885130c8537d6115894e8a37160c28d4de18a1214824bdc22d044e25ea6b6c4770086081a643c47708ea253463589529897074c2e38c4a92730cfc12d48fb885a10bc23b8475127231ac49e47db8fb6102c47d466f885a10bc6f0466d81a6321a004c3f5068e35b4336866f17d6187c00483c49be7013c0404975885a10bc4ba8c6b133537c61fa8dbc9bdf14243d08bfc9bdb314c2a74047808e177a6f5c54107e137a622582249bcf22ac3e1840b11513796215842f1bc7028c265839e99e300540604c6d99e216123d2c2f306391e8663685228ed71dac3d287a1082e1e8a3d2c40b08221e92684c0d51a1137861bd8dd48fc310b42158409082e1f826efc33f052e0c8a63dcc7b09f937762e283389bb7043c4984dd7851e07ea6eac05106c5338620c80ab038616dc6708d1699e714a409485c1059e0cec32b860f0d0a1b5c0a783cd06da153a65ec5bb0ac633ca3b7c05b19791dae3b5876f0ed930262e58c08985f04342858287023e30bc1334cb7834632da517c049040d0fce01a803b07e6375c4e943f3806a00ec4f8822d004637541a98035001e0fcc5174dd9846e084a6b6c089074a35b26ebc22d13c5) (q (ReplayFast.packedGroup 6 0x4cc72b4c618a7a31826cbc1df17ed097e24d825e9aef365c6bb44cb8146132c1114cc1839e02a4660461988221862175c1630d2e1a6432585691cda08ac1754f1988a611342594dbf9a1609e26bec509021e35f20b9c1730801065e11e821281ef0bd413c40f181e2065c07b44fd8b7a195c32c86d70d8213f42a7425f8b86097a345c5bb02ca10446df43fb886e1a2c1fd4f17843e088400d8f149a2702946894e8d843e026c7464f1588a2115c13b8e5e9a43072c6904ee383ea3b8a1bbc46909020ddc2594631807611b41aa42078c62081a789c477093d3ba62df8ee89bfb04cc19885b1199a0ae416883031bf9035627080d49d7f07ac75f4f11885a10bc1bb86e69893119c6248eb69ce716ec16586a10cae39cc32a4f0f8a120f12786c7830f7604644084c8f838e323a373c48106c105de0bb8f0c880b1b9c2c243958ae211641ca84048dcf1b9c32e8bc89e1b05cc0104f0b89ce39fa2b8c5710aea1162784c4e70c653c1e06e83bc9e0708dc722468f8d021b3a210c0511e050e261c4868f08413c162e885049dbb00d41bc8edc9e07362c1ec80809e0303ac0624eff8132030a6acc03301010f0621184250a1210846ac83c08843108c21085830835109e04980990c650e26213842309760e22347c6610d1d17b625d838c8213042c084810d0bd93bf619885350b6137160518dc49def016c77b4efb894e128c22c4ef98e7201943b84ef7891a0d92698c2fb1a613bd6228844b09653bce68582729de3239c1ab89008fbf0d5c3ef4eef851e25a2776c29717e1061e0e180a9030d3bae2b7830499d7070c6754ee98cb6326e34f8d508a63171464d452f8a6214bc22c4d338676067432b860f1a6513ee26e84fa9943073c65080f49cd704a47354ee181ce13bc77083ba9a6707246994e558b8635425e1c5c90b1513f62c984fc95ab0b3c5e14a41946a0a1c520406f9caa2b52036c06f000201b2773c49b10213b961cf83b09dc707cc1234ee19882091a67eccfd05713b7e0e78bc899ab073c2e28cd517912fde099815e823700bc0fd8bf7023539f622a8e7c9983330407b404b80fe012c02883bc80ab0d9c02a86329dbb014403f4edb838602a430c4c7b8b7a31ea76cc5c11937074c64d4ed7894e128c064412382660b9a08ec10f1ae9000e09180030239265623389949b5b009c6d64243898a090a46dc5bd11b504e629b81389dab00a43464ed38ae23812731c53d1cc539162468e448c8707bc3214e4f80a2393a768c22b167923d65338b3d044e2bca3edc7db11e93b3e008801701013b2652d8ec914f2089c5884a0b963e282c53f4ecd802600640404ecb80a23802308c5c7107d0cde0a78611066d02c60c08121000e02c25c6cba5171a0db45104ec994b62d32243c487042131f62e18c7d09f53b1e418884f058a20625aac831109e0b3c3bc4243890e090a52dcb550452296a5aacb55148d3b16230836d008a302a653c83d189621ea4e3c9c7045608b44f346c78d8e329a761c83b103e0b1443e4ec183a6071c3d64cf3839633ca754c3d706c11b1e3638ea89d7f01246184ebd97a6317275dc48704252cb6243823f04252c96596822916493ae628585229d6f14242914eb5882a30ae0e38c2a8dc716bc2d185ad0b521b8a759c2e505223182758c8311c3e212a4e3c9c7045227125aac22b15b5282e1138b5493a3274450589f89d371194605c029181607ea733c1f71ccd280623281fa93d700a4037476d940208a44f547698eda1da23c7c1c71d350f461e883f08ed31da43c74eaf802600740634c7b9ca6126c63d4ead88ce06044ca4eab8b8a0cea754c5c509f532162e18c849d4f166c2d4855e9d4b0e3c1dc4e33834a06d4082476d8ed2072c0e2876c8d7f16fc35f8bf88ec310643b046db8db638ca751c04904113a860e9843a9ccf399c0104ded8b7e14a46f64e939d260f4274fc52b058a38ea74ec1d11c953a6e0b18c2a89ff105c27f4e678b5e16b40898e66890b12141b44aed951a0a1c57648db8b7e170446d4e99850a2a8a71dc5c11c7538f62e08e3c8a9b0b342a6476983a6071c0e687688f9b12141b0478f8f1e07043e646d582521b52475c5c10b8a23aa479c419082223ca74bc095012606fa74ac03901813a4e02a83649d2313141114e8f87be0da2746c09f037d3a2e0068015018d3a2620984369d0f0b3c20a8c4a9a9f00541b248a9882610244544c8d882e32346a74e85898a0882741c6870cb53a0626984d5115d39fe23e84b09cfb00641b24e7b8592204a72fc2b5056604ec109414d8b72046420b814c8bdb397c2f6454d8b6a071c2a6411183de04426fcc1f303ee0aca0c2c4c51bf505360e084370d361a643078569030a05322a6c4170a32153421b44eb89da13aa36ac1cb023237e2322c2c518a510ce2dc84328b1f05bc0c8425f8a56314c12f8ded0daa06543228e068867104c219454d8d361a6436b86bb0a9a163c61f4677838e19da615cc2b086919de21a8699015e15a4635412d8136088a06ac0d5025a19da326ccf902c6186e326861a85db159417644ff89fe1622739c6d70d7639ca711c2cf1c4539ce28c8e728cef0d5c29686769cf3043c4b44e7785e6088273ac5bf087538fe1b68a7698c304fc15c4a9d83ce346a0c5ca8b153a0db40c54b2198c210da575c2d70abd2a862df88809517) (ReplayFast.packedGroup 6 0x162c1d789bb07320d2c01783a1051e07ec31186290c4e19ec35686b9083e10fc2228509137a160c29284d90936228c1488980887f1b644d0896b1379107e017828f03f618a43568429085a35e428581431bd61482194ca5712b504264d8870712b626ec15d810912860e641a5828f005e376c0fd8d750c52050c3568429085a198c4984109936210fc1cc83a1085210b40d581b3083e250c0c0802d051e06444b481fb000a043408586230c5618a45ef860b0bf21ab45648209000602c419580d103920ca408487e30fc2149252bca57037216ac52d82b9052e2bb260ac3e707d20b92606c49b0f792bb66b382e094b70a4c1014a57873210a4216820305b60b644afc34b07e124de4af893692f7034c26e84d318191b6e0e985290db524a64948a571bca25ec6fa896294af37dc1168a5a925324cc493893104520fd4494439988520e6452b885894b725541fa895c8c37186c6764a57873210ac4c285a50b3a162a52ace1f1065294607f88d7806236c403f48d391a6102446b498590be102442b4951802a01fa3eecd2518291f5e47b87dd08121f5a47bc40b082e23da49dc29d115d24be4df828f12b922a6454894b126e0a1449d48a992a2261414189648e3f21fc28c887c8e2700346d8470788be11844b24399873226dc1d1899e873310ac2178399136e0ea4497470395da0a3c74c46f9947a0a3c52646f5849e1b32378c18f0109193614681491af90a7645488ab081a22da0bcc7c7082222da00ec0a91a75004e37c871f0c9a296c37f807d04661bd452d86ff1c7a1c0c37c871f0de201f40fb801d03e607d4009817d015203040bc830705b21c1410d8a5514a20a7452b46f994b61bfc03e8233062a0942326c6f300fa296c37f82330c9a1bd637a831304a1193637881c90df201f40688a5b0dfe0cac00e801302fa02a4060892d02f20c1c326870482f305f42be8707063e1a2c0bc87128247048c15c4f4d84562c8a363c1f703e61b1a669c16519a5296e03e81f703e207d452d86f101a23d3410d870502f20c2c18487130e3e1bd40b28411038602a463b425f8582097a0c3c569030d30de0b78c369bff01646ff4edb88223b6a608c0ab18213d3e2e48c049e9b2ce47a5cadb04fa0cfc59e4f4983ae02f47a0c667032130de0eb8c369863011461840e581ca008279fc0b301722f4a77bce4507763bda08fc165038e0fea000c001000a047a1e2c10f07893cde2538f390ae205ea696c5b709a234b2771c56308121aa434b8cfa8db70b2c36d86a0948329045274ea18ba23cda71ec1f703e60b4462b4d178816345a6cbc10d0a16190a65ec41119790cde0e5833685bf0cfc16f44ff838e13fa646c1c719192cb62ea8b2c8dab170436a45c78b8e3a8207bc11501ed344e16a8d9699d7118448d4c61812e34c2071c23300fa038a058c02b01612c860e38b2089ff16e427f4677880e19da36ac2cf0da919261678e3c86530ca432446458b821912391c0ff1d911c460138c2e81bb037431946f983ee07cc09381290e06318438846f78dee105c39146f78dee102437c472388221c8a669c4111a5d296e03e823304a11c3e5ed86fb8b7210ea363c6f318ae1c0a03ec07d0df61c3c52d86f1049a036c77187070e36136c0e986c709a634ac38f4a5b84921bc2387ccd300fa1bec7a0870f0e0e034c125871b0b861374689831701d607c400e81f50026030437a8a5b19d5344e38d870f0e3e3cfc2698d129e8f03ac12d4cd38df601f47a380d319a53d1e7a0870e80fb01f438b4cd38b8e07c40fa8ec9014a334a7a2cbad161a08a45a44eeb9dd60c6a67ec5bb1dbd176e2e58504895b2b9c579827f150d01f637d807d01b63b8c2cd8c8a83cf07dc0f981f5035a06bc67e407d80fa1bec2ed8f4504b501f637d83e11e8a113c22a807d07c612b203ecf4103ee07cc0fa843d034a069c0f381e119fa01f473e81f703e21c2c1f182e503160a6437f4f4583e607d427485d7048e069c21e4f43836a091a7a0c0e709de3b8a79fc1f103ea3b2279bc4ab17d116162db84d30b092ba61458ae89c4307dc0f8829882f305e479b4683871e349a33ac5c119410ed61ab86750d060ed42c98e2080fb004c00c807c9e7b32dc05c866698a716fc62948e5846e094a3e9c8e90fa6104447244898ede12246664f3b806a01fa79cc5730aee3bea75fc47b1d7d3cde0fb81f50af20c12592c24f05c92b365928acc8edb1db450c4f3388f6043c75f4eab8a6a0ada1fcc3cb03320fe272cc1cb1d552fe615d8bf88d2b0b3c72c433b8b820b3c19d45e788be179c34a49d1938e274254dca8315260a1454d4c9d8b723272159c535056502367998e54808f02340234c8d8b723232751c47b1d453cd60e880f29a73074469c843696d32c741418b6895d32c74574828115e9321626e8c849e671a742ff8d149e63074407a8f2f8bfe1a7472a4b2d85ae14d419882b5056606e409d8b2d0b61122e29a82b30916397a794cf2910b13cb60ea8d409e5707542c74e399c720bf461c45f18be21eba794c7b10be2217a793c26905cd1226244853d1b15323e0b18415015e323a792c40710193c8e20b81c718e93c86050839e9d97139c76542c985920afc40b46198c3221ca78fc2cd100539a61568e689b9f2204166881084cf373c1334f1d89ce1212784c0dd1e113c6e0e88e749cdb)))) (q (q (ReplayFast.packedGroup 6 0xe04215859f0b4e0cbc19680ff0b16064418f48ed802e006400a84a31e6d1e56481879514de089c5a14795845208b452c4381836211a41c0891511da168423f861f0f2924562808e7e91db06c41c088ed0b2e140c30f84b491db06c43f580ff01ee00546c3832911da0ec4263839e91db06c419483fd07611fae1c0808302ba0e0407b804f006a11a447684b308fe143477a87eb0a02140c0418017002a361c6cd8e0d097205642ce8915060616c248ac2991c5638e41d8856d073d23b61c083eb01051fae1c088ed01051a9e1978f39065117b6284896a8a37142423185830d4e1a9435c86c909b2146c2798e5c88fb118c25d834707ea142435384470cd62fac2f640f7806a361c1c08f3b0fd611547a480f70fd611fc23e83811e7600d404083eb096a093c18d843f0645241605083b084fb2414144827d153d2416552828316ad06065868181148d240e5228b0104562b5a480cadd149208ac58d40f7870200d404080f711db0fac25a40f7870200d4040815d01ed238620b84090fa122a60ba8171004103de6c383811e7600d43f5845501023d2423f848308a6143445481dd049e2f9428180fb053203dc0df832f0b4e162c18f48a9836e04bc5f2847305320bdc13c47eb806a0e0404083eb0f291f9623483811e1600d402547e181b23a2a3ebc1a719bd1e8e1988133037d1e7e0ee80db037d012e783804a8f3b0b44622479588d20e0425940e381c6091a3b5c05700a606fa143c28704c91bde29a8aea8d97392447084d711d902c60588dfe8d1f02c4779467f81623cb2331c0b11cd1187e05886ca8bf302c46e145f781623a322d8c0b11b7d16b60588dfc8b5702c46db45a581623a5a2cec0b118fd15660588efc81b302c406c44b98162382a239c0b1187910fe0588c08885f02c4685442d81623502215c0b1186510a60588c46883f02c42ac4399816230b21a9c0b118250ca605885b0837f02c40df41bd816237fc1b241b98fd61f5a0d9c5091e6506ae229844d096105e614b81fc8213006c11240b1935a02c40a18178816304244c580b1128626c40d58461051233ac6ba8629021e1ab44dd854b083e14920d5cc3b12b505e6058810907321674214842d0b56157c4af40b1816204240d58179037224920bcc179035606cc2398329037a250a194c0b1123a37944958919045624520dec1090292262a0dcc9490292263a0d5c59d0b4a162c0d581b39376160c4db41ab873206cc0d5842903720424058815f08561dac0c883af02f2198c3d14179835606e408480b102be0e641a58f110b4a1674216842f132e25144c68923029205e42c5879d0f3e0d5c3ca4179883e26fa058c329016238344ae40b1865202c40bc847303790ca678881090652261c4cd893d132e0a3401780b118910ca61cc834b06a60d4425c843f0b5a02c419481788b5b00bc0fc81090b5606e415b898d125e26fc4b889bd08ce160c0fd86230c5618a45ef860b0d5a3a8c29185250d0208a428382c7130625e44bf82f3020e09e221fc1f9087d12e60278c5b07d60202194c4730b3a16942c5839906960ca44d1892b045a24d2194c10f085210bc284828f132a1b640be86c9065219ec78783c30816187a239c59d0b4a162c1cc834b1e220424216842b085e0fd448088e7120a0d5c4c3899b127a0a34284896b0d1e1b620dec59d0b4a162c0588e0d07320d2c78881ab0366254c4aa892b032224dc239832882f302c40848399138225244c78509051a38344b18467132a3adc0c086c9126619ec1d7896b134102c60bc8583016238344b141798fc202c60bc85f9016105e61cc8109075e26ec28485831292263c4d0802f0cfe25aa058c1090162050c0bc899112960a2408e41798b062524087828f1ae902c62148399069610b41f88541085606cc0d581910dee07e40f48353021216b40de81b90b562fcc7178ecf1be603ac15b87e502f209ec14c8279060e0bcc12380b1115212e477d825281631b246f086050bee0e641d0894b016224d2454cf11115224d44be822b138122a61a485090b061a944cc847b12e505e6214842b02f209d445447e5873210ac21784571dc91f8e0148c4882f305e420b84090f891f8670689648fbf0c5c12d46ab890612c2239c42d085e1f7c3f2410982120d2c1cc4109821211cc08482050fc226c435583990b4a1674215892106da1f8c1d7858b137626a44cf89b707ea160c47347e38b4a16740d581b30322162c19447e182121574383c46918b5198e1fa899e865310a421587d312ea102c20487d48213198c19481091e2224f22f6c5ed000e3c3a340c467050a3ae2331c32914ae10fe4a48399069616742d2858b085a10ac217894b0b0610fc7788904887f25141fa843f127d187e1ab89028653042452b8399065225344b1861f12aa37944a7822b075e249a30fc9650d0207ac4b186630c3d1a06284895c8cc711ec78889528c3f0d1c331896508c6187c340896b12b9198e25d84bd12aa37944a74329865217e6232846713810ca64dd810914ae0e64214842d051e0ca40878509069615741f8814312fe1814305867b0d9e25ac1e286d9134210fe495892886530e641a58109051e00bc0fd86290c4e1ab435c8329083f160c4de432987320e842918525088a15044de84d909e612d2084ca57073216942ce89b112de1c1c08483291286) (ReplayFast.packedGroup 6 0x142c0868d971d7e0ba456885f7055236324d9c0351876132c47a895b06fe16646fc859f0a1a37cc66581330f461b4c2288f208c6f132c764433d9a1218dc19e495b9d8e01e43664533845a07e44ad89cb1c3a29da14ac533052a30ec5884295852a25de61d895b13e2255e1b68b0e852b03ec61d82951d911936225851a8a6707e4764853301f60a5626582948a6728bc1fec1f9045a0ff228dc3b106a90ff64ad8e3f13950a561b581b38366088c22583b11b0906ce04f8b6c82eb3acc173401f8a0205d40d980ff049e007c2558c191c1202f42a8855d07d60a544f84399804e193214ac4a70ba2255c5798a8714920e6200fc01f02ea03fc5138501049e26cc0d984a70956174470480bd07d615442ae839916f6292455d401f8366093429984cb02ea146c114829512ee093c28081010132129c25184ab0ba2154430f8e371b560bf40c683fd0732007c0bd45338a3606cc25184ab1e123aa214ac1b30956128c1b085331ba639f412684a70ba205d4127850102020a544bb80b1031a0e6228dc175036612ac28d88ed875e382228dc229036617440ba824d0a0204046d4851b08f2330c2ac876b031a23b228dc501036612ac0ba8b430a3529260a486f28a3708a459f8b271c1211ec1d08c0883670df40d944c180720d2c06340bb81760082254ce2f17ae25c20d9c175183212a45248e0906ee11a41d083af0966316c237851b169a289c5888b3317222e7401483450122130455d8bb5174e119c0d9451b98122b6c57d8ad9161a07b41a28b130a362c2a604c1e904522cfc5a48b45068a12ec5a7851b168d295e579822916792816502822913e1292607f817489533bd40ba824d1bf505d661d8ec9049a1404281817509963c2407b81a90951256e57d822d14d512a60fa84a70946154430f895b0992088214ac1f5094612ac4e083610a661a9a0bac24d09522f940068cc3149205d47768e0d1c662fc414a82b0949338347198eed18b905d60ba824f0dea0b943d0cb3d14ce08ac5bd44a982ea3b2222cc33108b2254c2178e5e894b093c1a9c6f505ca23d20bac24d02ea35fc2818be5001e088c1a9845717e23834719800d1bb212a42528ef4895309a4187830d1bbe0ac2252c3d5149105d6252817503ba041463783e91de905d62528175049a093c1be84a88a7f142c58944a99dea0884111812d002a04146ec81e50f42295c1f844a582ea093408180fb094a01e43d18ef51c25129612683831dea38c20bac175181230b40d484a9094a07d42818501049a077429f810512b631bc22b83df149130b61278c138dea0b945f54c09870605d25f5caf314ce2e861168b7a82eb09342658f091dea088c09680151ba605d4719810503ca077423484b308fe0f420bac24d1dea08841118175065e04b45b6c1591c5d2d0e2a885d103ea3604353861f099234d2575c831193e212a56bc80b0ffe1fc406a880890ab292c1158ade90a721fc64f88409037206c42987f701aa2152495c0b1125606fa3d0c2e70f412b2e1ec836106c611246ce4aa98ee21ddc1658784950320543c382cd110929fe42c8c9f1065296e4128841058a221229fc22108a2132419482210bee115c09a853e94b30a5414b82b494af04fc29e82690571292623f853e9413082c01049c18442087c2288d4e937f3694036493183ae0c342fb49039262240c4dec28b157926ee0e48734936f09fc5b249b187061f5a4d6c09f1c4926a63a48065109d268e179827308ae34d24afc119102525560eb831e8cef027c11246198ed2257c30c88330f5a20e433b883a8c333ca44aa84d70c321ee21ccc4a30d4e0e6418f49a18b7a153a486c5bf0b6a24322bbc0bb016a3af22b9c3050ae615da4cfc1491575266e134831e81af035c69f499989a635124adc32f06520d4c4ad426795962efc5dd8ba104ce2db2266c5a10999099e0868df10a26099a2adc55b0bed261e2648986899b13344a949978af2391a4c8c085131f025c184821e929b063c4a6498d8b4a031a4c5c2a704e9261e17d822082b7056c0c84393872618ca4c1c0a90f911bde2ea86f6930302c41b3420f8ed6083a4bfc1d7032125f6029821492f334ac18f4975862a0c2c4b9cbe303fe003c6f44971856e0ae44b7c29105cd17c641888510be2212a4a4caf712922aa249ec5c90ab11cee5f181ff001a24f2393c73b0e4d2596647882c8e770b0c39d4963858620924afc7bf10821e1c442887f1d0e217a4aec1c703861d12155c2ab0651256e2b984588f87105c3e149558372312a2bbc57708b11e9e26b87a692a714ec29c8458843b08cc03e8333043a0be45e981be929f282411489f691f700e447d494d9b66030c0a085a49297131c19445d38ba610f24a4c28316b5156e17c81be8aab15542ad8328928b37ec2258c1681d3026c07447a19cc60fc2090c7a10241250e7378a66891f123c064493f8a6a157a49ec449042924de10a866717ae06fa49acef5044924ce2d085970abd24c64818a86925f043c777452f8a5e0e62495c3cf06c5055e0ab81510b4924a602184771b4d05660a98159037d249e2d280c2924b040407c81be9247248c526845d1495248e230846514fd24860eb816d03212476064858a92330c8c72d829892070a241468b128fd7175c1f846f988ce00bc6eb45a78a1235c21c0c6f9150103de3f5810301ee)) (q (ReplayFast.packedGroup 6 0x12612684cb1e1200ac03c8049065e2702058c01f036609340158e45049e05a40588b2505ce0a4c0de82b8816305a4058801f036609340158e45049e2dec36682b7037b38cc02c837b1ab105a6764801f049e05a417281b3049a00ac72281bd1c6625c20dec24f02d20b94198820f005505a600f81b3049a00ac72281691cc60adc71980591e3a14142eb837b07e106ce2cc8dcc82a332dc0d48269020902c661d8ec90162139c015824d1d220054700848507ba054412680b109c604b408281dd00563a1471985a91c8a093c0d941698dea2faa0a8c0b100560dec76540b1803e00ac27980eb0a0a16642cf85d102d2088c7198cb704c2271c0a8845d04de050c61381dd137e02c42378e8f037909be126802b1c8a093c4b8835284c305a400f85050bae172c126802b049e132c784837504c109a60588c6f08a20da2130c2190679088e764802b003e14142cf820f86f601220b4c01f0a0a05a47648e3306d6007c28285d10b3e1664126802b1c8a093c2658f09138206140ee81b398260adc79382b8830b32dc08281bd08a231ba0b4c36b0b3e3b24024c02b00a203ec081824d09963c2470a836308a2088c04f8bed1c5d00ae0158b911876007c02480ff005628bc27980eb041e289a015cc3b003e00ac282824d009206140d9801f009203fc0158505049a06140b484f308f5012661d801f04c20a54517802b0a0a093427980eb00922e545378a1d16021e5401284611d2224a400a8ebb1661012600f8261052a28bc65b8e330056141427185af0b46093c12684f301d601242438ebb002a036474889d11416256c526802512f20c14134826f06461b8c22d8e1c809328bc5d8804913a2256c5268ad3004a28644944049945e3a440438048852b098400f802b0a0a093427980eb07fa30ec14a87951d22005475d85e908ba12945228a530a662722252c45d045a27b42528ace8bd329b41168afe852b13cc00f826118760ff407585e9124629dc5238295139517a61168954894b009449443fd87fa25da130cc3b1d92007c126802b0a0a132c2d784a480930d1453c8b1117622ccc0f48461005a39dc0248da116c61abc35a8bdf0bbe18b475182610d19054642a8229045a297a015c01f09e600ac07f8151172228bc0758a271876083e5d88b1108c20a520a8c01f005603fc2eb85d10b3e1664127824d09e6054461d820f03650546279801f049a093c2cc859f0ba2175c01580ff041e054461d847b88f603ac2f48641150e11740138e1c8bd308a423285e88c832d2c1148b0e8bd30a545a5447b98762812132c18d05ea0c7a107c151020203e4132820e852b00a470e4265812e07d408080f90072156c5eb8bd305c9083e6fd8451128a35ec04b81f501d6099401c829508f6083c5948aef16de28542328533805224a2107c945041e2bca19ec8450fea20c4425833d10a1099610886631cbd083e6fd84511af6025c0758039052a099410781f5142e11ee64386cc84cb28940228264852b07d472f866319b509960fa8b790ab63a6c5eb8bc6841f00a44d94151820203e401c8c3b02d207d404b81510ab505a60b481b3967e08a457d416982d208a44ab8a0482d328141b68b4a82a30dac01ecbd3027a0fc2015c5d10b96167c00f824f049a13cc14a8c3b02a206cc0158ec9196e38cc2cf80eb007a2e545808a1d08c238d44948b3102d2083c5ae829b0a660b9c13d8b9708f6302a01ecb1101d600f20f7cec5176100f6513895b176100ae0d981511876007c126824f0b9617442798ec9196e38cc2cf829501d6132c01589c3148a2bfc4f68af908ba00941a384bb011205a457281ef12522b3c107829b0a660b9c13d893116062a1418f850b04ca043417486410c8617a4237803d0425270e2cf80eb08ca08b44e48a6d02d200a4532892914a6083c14d853305ce09ec5388e9b08f700146e0420f85ca0774107402b996e38cc2cf8295005611ec1a2859f0b322c3c0b4845d08ea0ae429984cb160a12ec0b48ae705ce09ec4988b13150e0c7c1748d9692ab27c45878025136514ce0ee87a3178a026c6e3447b88ca03ac4e18532805732dc07582e505c2050c0ee827b041e2554075802b124628fc4e28a4b08f626fa015c27b099638cc0b4802a92ab08b44e18465140218ac31285f50d6227ac6d089ce8367054461d801f049a093c2cc859f0b96174414a84f301d625540d98a0b0f2a27444ad8a4d004a387450cc45f164506ce0758c3b143238cc0d94a1996e22bdc50c8b8912b7118471a8e1c92ab054461d801f049a093c2cc859f0b96174414a84f301d625543ca89d11492248c4ad8a4b13863872524c22d0456009456f89b388ba38724adc2290052387452f49559c6630ec5f581b382d20ad47638c5f0d9905a617989550bed054661d801f049a167c14a803502d206cc2658150836703ec126859f036605a401a801f187609342cf829502a30dfc0a841b386fe06ca0b4c01f01f6040c126824f1806167c2e88295136600d461d801f049a093c2cc859f0ba20a5452488f512b637e41bf80fb020617442cc824f02d21e8c2544a4981f60dfc2cf81b282a303ec081859f02d210ac0df8151010112961bf80fb036505a62e885cb0b32093c3858169094a12a66f984a882d301c40b488a9063d00ae1a28b0f160a2a1c5738b1308ba11d425d80890056) (q (ReplayFast.packedGroup 6 0x1a9e10582508d430d0c4c383288d2b213c40c82c11009198e0688c628c8702bc056872c844313bc0738246842708dc12883070442084c10f462f860e09246bd462184a2096c06d82468a4b293c7a68ae285ff1e64269879a82f70bfc0bd451f812e031a220c5250882147a303c6070005186626985b71db517e632c86c1197511461258e4485930b243c282c10ee50b261668450857b0b2415e45f1812e17a611d8e908b672cf45bd822915e516be5be828515e5169609b8eaa8b3f330c00b8f148a8f151c4024333865a0cca2afc0a918d5121e243884e8963120425845478ef20afc40c4533822609da261ce431c31094e726825306670ccc128c4c304a101be54d806f05060a3c59d44a998820eea129c25305ca0dfc041800101fe12a429e853302e912a61f88ecd010600d42548599191514fe2b7893c84a70dfc041800104a638bc29f8d310476155229fc7230105123e695848e8a6723947644517961e29dc1168bb089d72c141d38b1089c714fc57344cd88ce2f02261c00104a50bd615382f5037d08be057822e897b063c0c681be894b16a426642c590261ffc16387708227044c16242bd8ee60af43bb406f80de2b8a243c805059a1de2214c429072d04564018e1f101d006608a8113003209ca242c8131dce201223dc84310b6126c42e4451857e208a219c5c90abd10a6261894a81bb37546c584ed01b9109e5548427059e39ea213cf1f107d0dee1bd883c8843164467a4295852a21021e7c783079e20f21fec99b05310f7e60687ba87bb13ac1de43cf859e22021bdc49b107d0da60d2897086c71744353436185161f8a08fc40b023d011e1a2804686a7105447b433d881a34b2130c51704c10ce62de890c866f1f9407b433186661e7a102c1330f39019e28b8066835308140d4420783d6081a03dc00f00f50cbe4818d62860b003c4a8421388a200541094303907621f4167878085ef37e466d42e994aa2162162c115037d0a564b18786838b071474f8e3b0a52207209cc271027209ca149c5bb18da1a8213cc1cd0f1909be20985b918e610ca134ca2302922ada133ced7083d09960e58e7284c30bdc139424f8ed6084a126c0b301720082111c1d7017a0412107c5c1067107d63d189d718ad07c67758322827f0cbc09f41bd87e214f41e841b794d20ea45c341a992da10a20c2c18d124905e60eb8cb7032105de1b689f082d31f4c47087d50816239a0a8c1e5020904fe04088a902b103660bb840081af101c20a87b68057104c01540678606045413c4059817a075c0d48e33196e041406c80d68093049c19b40378f0220ec161881e806721cc20787b8805710643dc401f82521a5200cc32f037d000600f80010ba214142728be900560f9c75440018066040407f802b0032000460b8449006e07c40bc815f1d7a04fc04c8f088003006400f8185006603e40248067006632440b4824f063e0ba40248323052209ec00c80ff00b2050c0758b1104ce119c0008aba822300a436f4049806600e400c810101fe00ac02480b3017a39941ba8bf48093006400f81b3049a00ac7228ccd006603e4080818502a2016407f824f09e603ac088804906ea3b1a088c03319223c2400c801f036609340158e45199a05a40c28059014a093c1b58cc7036e05845bd8a5b0222323476141b7820203e44928bed1c0505a600f812f8b9614142d18c0680cf06342fc4001805e07ec31585f50c1635d4000810d00ce2842088c7bd0f560b143d64059803e061401981b3049a00ac722824f036e044402c8925031a05a413282b90056093c1ba8ec7025d05a6019801f030a24940c68c911e1200ac2ed83750f9904be1278cc70be1016608881b7003200cc01580591e3a00e41ba870b1c06109c5e94111836e05a400c8143003e061401980ff0056093c1b5812f124a06346488f090f9a0d842ed846f04ca0c8c18f827b05d204440de8229150e2c4c3888ae6837b2a545a78711167104464a7845d037a12f408841bd93aa279c50689ff005e30ba0dbc3d9003106162cf85af0a09044611489e9022227ca097c36b003200cc080802b035a06dc02c8135025e260478e836308aa109c01c802082d30064019810101f209340158d8102a3025c6fd8d1f08a2156c09fc059026a0da205dc4770c5e188200cc01906ea00aa024c76d15ee2b345c4802908c224a200ccc3b005602ec02c801f03660934722824f003225c417240198176006400a800d003e06cc126802b1c8a336c37a8b7b003e012405d8019049a00ac722800d0366005466d86f514ad02ee00f81b3049a00ac722824f01760b944b8801f049e02ec172802b027e3c743f585048177007c01980bb17d23c242cf8151124a0ebc6488c5517e9054600f80bb17d2175c1f883cf005502ee00f803301fe09340158e450092040407c824f1cfa38041b185051cc616cc2cf85cb0bae1bd41e7892b0b4a3cf40528265063e265c0b880bb0c310126019810101f209340158d81009201642ad4049849a00cc6c081f5012e37ec22880f91a3e00ac1b480490202156a024c039027900ce00f80330ba214145f4824d00560124058cc3b1d9101267488015090a0f747004033816201240198c2707d22b2c0154033809202c40158547006601e42248420809302c476481dd005609342658f09009206a40c283df02a1) (ReplayFast.packedGroup 6 0x18ec35c84470d921364249851c8aeb0c9c068861a8a2b032c1de44c797b603c225ec15d04a512c63ea84a50f9d12b60e184c487e728ac1f989cc89531f8c40b44a199e621b2034c0690d661282252c419081a1f4215cc4a50571035644888a5114e0354444448f8b26392a244c46906a9115655c8bb3051e2c3a217ca2917660db45c943dd96262ed41168a7a872729d41168b0c86cf0db453542ff809600043d3804b00020bfa1a2c1e908ea11f2198c7e70fd90b56217857b06510aae1a280450bc509f60f6847c84bf162c627848e843b08b4599420185e609c20fac677048d07be3d781631051077622989d71aa906fe1c987bc831b0f7c3d7416991ca0a620acc4a9098d054e5d58a23171e3b14586413f9722289c0f78b1082632d3c1148b12822f23a464f88cc814302841cd4105847e0aaa06ec2d518ae333428a81f4812b02541ee821c812b22bc3e188aa80f309f4256407587fa0c8a038c0010969012e0258071016602f405c809503ba0fa45fa80ff1cc901c60ee80950096027c03c807500e2050c1f283eb12423d0471087170e161c6c363871d0dfe097c382409f9aca057a025c13101fe04c407d8079009618c408280950532361422781dd01ba0ccc0ac8113013e3b22082c13101f6012c09880791b0a113c3188001096202541f283eb01ba0cbc242817b1755012e0988351009601d410040dd82a6364c369404b8262054c1f583d907ca0d4403a8071012a077407d8333037e012c710829902262414010404b81ba03ec0a981dd066606fc0008079096201d403881430a36028409f804b1d4a34f47488d2b1cce041408b8169151504fe07d815303ba0ccc0df80a1027e05c46f1413f80f20004197810481bb0ccc07d800100f212c403a807103ba122406e836708a6115436f813f18820414037c06f06621494520822b0e0504c60c6803917ce063401c81dd012a057c09a8131036a06b40008c9107d20f941f584b5080218cc70184bd17a615dc04b87ef08f600cc7a244bd83ee3884385818b0dfd06360ee80951c66057a08bc92315d21fa204ac11701fe045c03a81dd012a01c403c818d1b0a113c7a04273866606fa0c6cf4900fa05e619f823304a1045e04a81dd02f202f408b81f71e7e0fa45fa844d01f219fc148818d0f4609ca08bc09502f202f41f4815517ea113c05c818d022e356c1c0c333097905e60bc80948663089c1148380843b1f2c20a88bc83cf3a2c06c41c5866626320bdc92b0e26379a04fc09f02f505c66ae8c41044a15d41ff4095867e0252082c4850fdd02560e2815d02aa2bb40ee825101b60cc408280950072079c191831b1a5608740b88a09048d13f624d84fc838b0fa41f583e507b20b4416c82bb00020712308c81d0209071657587e1038a236c308481d81b609423f0caeb038a3b0470f837b0fc220fa0e2c87d0f7220ec43d849b0389206656b8804899b07ec50084cc8fdf2c3c5d8822916951f66191831b0ade2f0a258c469096105a60b488370fb20f7a3f4caf516b22e0c6bc8aa6896312c419b47138e26103c45b47e788621fa43ed47e1887637b434d881d0dae314a3ecc411082e21ca395c1c10e551f1e1148a608e6f0cfc128435391a6104c1a947358aca31d213fc27d150e09fc573424184822062399c417082a1d8a10bc7350e66104c39b41a98352085a389c92b0f8d0d4e469840711b1090649d829d080e22ea015c02b04821efa0dcc35303721f643f7840d0fcd0f7620984190f8d090620a887e81d30904074435d86ba0f7204ec09d07b9181e3f0871288fb0e8c23e44c58b6e25ea1a9c3530c0d0ce62188338825b1314096472180260004390471b8026000438d493783e624da498c1c318ed0b0e2118ee280930b0c024439390ee102c43e435f87260d7c07249078bd20ca2392c31504b509160e68724825b091409648f3954a2df4579899516e91fb63f6840f120d1fa620a84070fd109c608982708c0f23cc30344ed86ba13b41db492b9bce101c20a87c48c6718cc1dc84ed06cd248e5b48ac4921f013c79d490d93ae0642484c0111cc1039607283bc8727008407283928c0f23f4207890880d7181c03544f9910a21f420b87bc89e3126c27c84f1134123de2648c3886730ce42dc85c3121d039607080e491cb044c2d8403381ae00ca091c12305c123862848d76915313f472c48559d0639aa41bcd491105206614e88bc899305bc2004019803209d2263cd3d179a0882180c4c7184504262648301021216c224fc04308ee127a00ec1d100391fae41888511096327439f452389ae148a0f0c1e117ed1f964a98ccc8fc7336441b47d397a631123e6c2291529189e4b386268f6f02fc05b8bd288bf152c22f83988bcf14242f347ab818a030c00a894c8f3f01940e88c631c5910162dd84048af70c042bd46438c861ec405487408f3b1744000801306c616aa393c7270e791dde03287768f37074467d47998e7a1e5670f87448f1b069c0c8477390fe387c420472b83861caa392c1d1038e1c92137c4d70aca09ba24fcc43093d0b2615982bc858b0b2416246e790622014165884e857b0af46b4405580aa1b9a391c87d10760b2c4074711874e2dca37ac73f01521eba2bdc4c90af51b8e42684d310a1093e0d4824e82a3094406d81508dbf044c13a45d78bae33122d7c5af16ad))))) (q (q (q (ReplayFast.packedGroup 6 0x18dc1d845ab85320c342d54711805e1c4238bca290b06289a389cb0915661c4637c862b0c16188c33d828f18922fec2088bfc842f085c39987610ec91c2e14489bc8e0b0abc139466383a2198c78d470183ba161400d866902251bfe04b8d368dbb080c58946a9867e23d2334c239043d1876000801318b1077611d8e84828b07740a2457583ba15d225bc1dd096d11b60ee8668884b0774687442383ba18720d0c1dd03410f060ee86a887130e0418f411d8512052408e41dd935626d44dc86dd125a25041c48423084a11b44ac83c103ba269a1e0c3c1134d0e261d083af071110965fa8d8306fe26bc5fa8423084a247c1ba89a711c2264a1c4c38913391b764dc89b5134e26ac1d483c08d1b3a0445684d7117d19be337823f083d077e0ef8bb0829f01940e4869b0d3a183c2ff814f033a1672266c4dd19a10da62698c7c82130f94084435184f208ac1168a8285c71a342664109821204bc37f410986d21b741a88ce300262a742e686ff0b16247421e8ed70906069c1718c3b05f6042414c436986a21bfc6718013153a1734097858b189e247421e84831dae0da237fca9d0dfb338c12d46dd99d22a742e686cf863615bc2c5468389ce1a0a350c9430a2e0f742a5855397422bca199c3330aa50bd619982f484030ccc10042d586660b52082c333020909c619982708d1f0ccc3d546718666249a084c3330211093e199824e8a670ccc29941138666044a214c3330851099e1998266830b0ccc0c2455586661552297c3330a5d187e199876a8c0f0ccc30345f7866624da2efc3331249174e199868e8b630ccc2fb45ab866616c22c2c3330b5512e619984b888e70ccc239442b866610aa20fc333083d0ca6199832882bb05742bb43f982ca345a0c6c5d3031a0fe4184882887f3063442583f90e7e07442e988510df61594427884d0d321aec2c28519062620120c6c3f90e7e2134428884b192e06321fcc84b00961de40e685d3109a214419c843b0d3a1b0412483f88ba7212c41887eb00962d5470f459f836a3a4a2cec1c919cd0dee1bd88308b2b0ccc30f4587866614043ce448f98f6126c247456386661672028c03500a104b669e84cb0259156e1d78efe80f70ccc03d454f866608dc4c3825106820d0c0d8824e8a4702a43dd451399d618a435682890a96160c220450f9a42363a285c14900090d6e6cc835a8933174466244718002012c3c14145828e05142ca408b807e022c2ef4435906e21421bcc50b18e101fe5cf8bb5074e29ea03dcc0101fe01ea034c36d008a01a2028c05106f201fa219c37f00fd101e269881487f72aec3e68a8687570eac543802713e10fe636e87f4879b2fc421940059aea001408841df97360e8c5d541dd851e118c2848bfb0cf61b2429141b1835e06c20cbc1ad03b903760ef80dc8213165c084405380a6065a1e4c1c70e5503a602980e8878b178c5f943c38b3e11e2196c32d0d41015624080548213168c08443bf83ca174a04ec39d013a0e5a0bbcb0f02ee2bea1dcc13117690eae014802f13b90e566b58f34870f30ec14c409f83aa027a1b7c46b0d550d9e60e8394866f178c19b42b193960d9c53b413b82760ac2163c787104a0b1c44242fb84b60944274824680e70754025801300ee01cc7a042c3858621fc20688588587101c4c2400380062012096c3b7025a0ee20d8c1ad0362156a104c5131701067e5bd871114cd05a659b822b16b504962ea832d1d4e1bdc0b440638a6a3c5c17d82f31659011e2698cbc8007000c1f2880e8007011c0be81430412000c3048629100e1bfc1018b150df22eda023c04707d6204a023c8070dfe0824092810f02fa050c00186050cf6011c38283c2808f201c02587390dfe082409287010dfa018c023412582fa050c00186050cf6012c39c81d1101a2fec1e28bd10a1e161c40a406382fa050c001860b0d9e18140e883c9024a14a42df84350d361b5c332836f06e2126402e819f1d6e2fe462240478a5216fc104810f02fa050c0018605100e012c39c81d10dfe10d434e85ff0d3219c434d86850dfa0f340568bdd075603cc0318046833f10d434d86850d2e1a241fc83bf0ac619940cc819f07920fec161836f070e11c43524209900e012c39c83e5101e0fac4098f1b0d361b5c34286650b7e1bfc1ec880b03aa080c5448ac504122a9c2a58373158201746c1809e841314a41b582bb02ba153c4ef849506da3b5402f8cd91556188c3b78bdf04122a42382c3bf07b2202a37fc413102a0c5c64f880285c70b9418a82e28dbf009c1478c488da7242407246c78aba36220abc46906fa12ca040c535086501fe03f804b010101ee0ab807a866f3b7419b459d806238ac18280fd0b3904e66a381388d73209c70f882a8d67004c00880171b663d0233fc90d1b6609da33bc4690d550cc6499858a83eb0cc43ed416d835e05b40fa45538002004c2a9826706c60c7231fcd3117850486285810d024118f616788a88c77072403285c1059e34cc65043b581a62f541da85fa8c673ba456a44ed871e349c276834d0ae1186e30d85c31541186e43d85bd10f9006615380188bc7012c07f8001070612d471785510aae38342bdc3331d9234c44834577867e094a164c2c9084d147618b825084f328dc51e82291469074e0e988d503961e5a0e9c1d304f1111e231863d0c7e) (ReplayFast.packedGroup 6 0x4359808e821f05f418683131a6a04343658d19022e160c1dc410d971a05dc217858301c326541fd40c78d1a3464120408b82fa2fd4226844b08b618c401c857d06220c640c781851a6a06d42998aaf07560ee41fd8def02422d82030cbf5089a11243188d830072002428f80611a5603147138e8b1b5e32440758ce30802177c045808f012305ec0a9408f955e262c197408b80020c5431082151c520ab41c3406199222fd4227803903ce00e428f801917ea116c3188d83001201840b880911456022c518808f13e9024628f8171027a05c428f8091018e08a45a840c7821e009c0b8851f018e08a45a040c783d2031c0438f01055502460138b15163a2c645838add15b22bf41a4810f0a1211d404881ed1861018600c86311b0600e40048b8d0a3e018404580e113ea27dc4fd89ef13ce27b423a827c81c3023c1148a0c811f023c1148a06811f0a3c28486d90d9219ec4b5838881172af44e989df13b627841a289d880c3147c06280c7010e05dc21783fb005207a41a4810f051e0bfc0308d9505c500663188d830012006406280eb027e2aec588806b851e2ed200cc0e1036a06945fa844d08b618c46c1817d00d6043400c857d06220c6429983ab155e2aec6f78bb480d7360c0048a2e803303840be8bf5089a116c3188d83021a00644f18a33125e27e200ccd830c622fd422d844d01c205f40868019163e0d8c5de40199b0618c45fa845b089a03840be810d069205f45fa844b08b618c4004801904f60c3469a811d151a2c6c4b08b2316022b8408780271bde14245fe8475008a07b42c0857f06b618140358db5078e022c352808f097e051208ec0291daa188c31486250bc21ab43588e79157a251c5618aad0a1231242908475008a0d646d085810afe150c26e84b6803306d40d28bf5089a116c3188009028e2c8c5df8abd172e047416a8b8b050600645b2414797ea112c31880a5001209d45468b1b004e117c108833f02aa372c6ae8c1f0e260fd44738793119616040a3823084eb05f40da81a517ea113422d8631125e2b0c55682d50e061c2c0898275054e2a9216acec5113e228c075840d01261324450410d97762c5c55f8bb9145a17941478b7f12d2041c0868b670522262a070c03901c206160c2818f0ce1038601c80e1018905c60b884b10822103c471417191ba129447340e182020712004c00906ea18c4061c2d5162100261ba800917ea112471b80391c4e181c2ef836501860314070838080130e641ba8631084a0e4c1db83dd08c614241168b0f1d923c0c0b88ad1160a11dc0044171814605c46e2442586ea18c4539822d16150ede51d8a7b0e22291a1d3c1d71e810e661ba846909021224259800d07ae35ca1b1cbc10e222b1a16acbb5175a2e9c3888aba8593034c212413d952e2a241148ac281ef119c2318b1a812700e42ad407186fa01c402ac8ed08d23c2c16a805507ae0dda038c2c9012601c41b1846918b600e41db83c50e6d024e1cc8c61059203dc23488ed007201c4715813d01260c5418384b3080230e2049c09318b60bea09ec0130b2e168401c8e9519061ccc1f884c7027a167c1c04399859211a425983a709690b2607b8c19059209ec2ae85410756109c23184510da218b450089f115e62a1c1cc8b0a88a3118c22085210b0614245d14427944e2c445bd8abb174e119c08e43c59226021407143b79272140c47684690966131c25c43a788fe11ca1cac31504a10e2650f822914050d8e234891485ab3c2c1db42c9983223b45cf8baf157a0b245be8b13176a119419b8a29023a2ea2164cb13005e2ed4232827b05222d940fd86230cf637c45d442bd835e1e32159c7870f0613443bd429595ee2bc41d38a4284232e143888af6826f0bcc69a80971346115c334827713ae14cc00881370bbe1bc202dc48d00b617da033c787059e210200bc2bb002e019c18986cd0422398c23483c506fa1d82108c483002e055a0e4c4690965019e00b8427058a019c2288d471a320df41f84067802e109c15d82c51cc60df468e83f0802f140c28084a3057a00040098363094e0ca42b880170ac20aec5f8806704220a5472f8aaf0fe21dc4406873910021ffc0e4812702ce15d214ac5010002004c1b185030ba616942c340678356092c18e4017802e0c4c00080130946129c2808503057a0ca42b881ab0576094403382b31d560b547a140678576005c61d82990a9e128c02982ad07023b2200bc3130a02000400982bd06c6128c0d5801712fa153c6328e5707123b2200bc5010002004c15e82bb0626094425581ab052a128c2538503065215c461d82990b560b5403380110036005c12383e30912032c0d38d3f014a00dc2dc83950e4d0af628085a10b2906ae15d87b70102000418b833081031edc1f382bb062e1f7c0eb83110632020412881ab01b614cc33b82c881030c643db82bb062e020415e43318b92162c19880131dae096a3dbc319062e109a3d9c185026e0932353c00d002a1a9c17b47ab82c6086c65143b58252072403283b48f4f3b5c2ca479d8f761ecc39687b903a23212178c6970d3a192c2ff8d6105e11dbe40384d510211dae0e78dba898f0c3418c88f688b3131c78d43c3882621ca108c211078611623b2c4670221189e23286f90b06189a3b0c001002634641f88733813e31143db8bf48e57)) (q (ReplayFast.packedGroup 6 0x43a4812110ba016c3de8415183620fc05481371262058c0dc413780b61ef40cd8c2a824300043a4805b0f7a02a409088651a2a17fc32c85fb01a6326441f830b105e04dc0e2412180021d24090824b0ffa079c43b856d0d05079e02d87bd0152071c67f85fd0ad2157a0dcc30b105d04863a4805b0f7a02a441f825107f232b443b405b80b620fc0f38d051109016e02d885d06120c5c41788850aca16e426b84130b121b9434f80bf0e92012c3c281cd03a502fe0e88cc880b7016c44080010e920c5c12583090626074444287fd105e204c10d8121014a02fc4c881fd19fe17ec3258f4b05d9048602d8881062e0c2441781d904961ff4000874903a222140c8856502c205bc67688770242193a02dc05b037102de11d82250ad60ca202dc1ed0ffa09243a481d103b207d405280bf016e131443280e71a7a0eec02d83911ca208820fac1ed0ffa09243a48ca903b210242c7887683db3204184882e83cf0c5c0d241d38b723a220e2c24b0ff906e618b8884827b04f443e41a5993e20fa09ec3e107ca0f4c3c2886f0002213c68c87bd0e920ed44328d2910ee074c0848884808f221441f87bd110206940dc884f038a012c3c280470279074e65f865b0ca232d43458385014a0ec20e2c881107e1d2465f8cd519c2196c432885d0ca234a443b8cb51a2209620dcc3e1034b069441f4047907e1ef402381a590fa13e460d4047907e221444081cb008e11ec20c84d108423342023c83f110a2204023886509a61332023c83f1102072c694804710ed06160c2878283171e144af87bc830b1e1424d877882f71e0c3a38065109905c677c880482d310ac2194155838e105c26983690b223c8a02fc05f019e328209ec5f9197d039610f85b1001e00542198e32814315e42ac409f8a2217ba03dc09f07c2028404f884300021d0468e83e500f5027e53f80190002028409e824b187621743a088590fee3c6c0e8834101a21a742ff80f30c86027c1848d650ef616c4072413d8bb204f428084e909ce13942d185a9000204bc0aa803506fe332c79d8e4f0a1a206c4214155811e044e42c885f00c2105c70287b081cb274447a814901b102861f380a081ab0fcc51089f1145227744e587171d5902860508489001e155c2a880190c6215ea050c0d501ca18c40b48c9f07d63614499803517860a6412e815507ae1134753800901063c1c07d81030142044c1ff81710dee39c20b8c8d1119e0d4c1ab8b8e82d3039406a83eb07ae3614227803500ba3a9c00486311e0a0cbc453878b113e22b40e68e530d3619941b88357114a3c1c36940e587c618c4072832f1155039606a83d707c623c41f587970c6236142278933006a2f0c47e88df08960174753800900320a6478288f90b6e05a40e988d51792012432b88c10cca09ac1b880e506ae23ba0b4c307068204946378ec881ab0f8c00c863100120fac06a817102d2237a0b8c29904ba24cc5e1815502d30ac4517822d02ed055664f879111c623240e686fb06260c1c3d888c3082e0bac27f40d58c620354197889e81ab18c400c800907c60fac4998bc307ae0cbc75388af114e22ac3c585b901aa1d4c6a883b50d3a22942ff85150b3903564558c9f113a1bdc12481e3184a03520a9c0971d29028e6988c61001e028c28d401b8036025c071414f88ce11945da414794fa089c5a940a186aa112c1cb80a108050516025857682831b3c191413d866e141209bc1bb0c961eaa07ec53505ed003600a800d01fa03fc715842a8263053c6a841218d3e354a08ec5a70df1045e211863904690326025857700b1015e02586cc8047045c02b85eb035a120c0f9811d19860854125829b055e0ab4090846b17ca30640118dd908e615cc0648aa5063e05f4098816914c504c663883790411047608e812180ae37642f585b2823b0dbc23583e7095d045e2f5811704f62fc4579411783f2120c02b8215055a17ac2d7410f8b2a043625c84b281b30d4413c8a8d044e2a6204ccd910df102460598bd70701022e17a853280f721743bd863b106501861618857078621e200cc061011600e40c2833f00f6006404880b304a208cc03e8bd71829024601c808b030a06d470d806100f600640aa833f07aa1a3c15482fa80c301841bf8a5080c330ec045832f02fa360c004801900c202640758001009604fc0a983e101b20c4c18c8090813300e470d8061003230ec045832f030a05f46c183e907c20f54047868f01320366120829d035623ca063cb0d156e39e45d14099836a0c4c14c82ad05f502466148c9f06a5023e55b8b771746288c5d5845f175d022e61d80c5011600e428f8d83001203ac02580ff0202006403083e107aa0d3c7138e8b1b5e07147578141011e0d0c19f8091055a097c0dc832f02a502465578090811f000419181f11a560ab4310408b818a03fc04583e10031022e13d80390a3e018400c8d83001203ac000804b0202054c0dc83d507ce34ac18a81f5027e3a2c6d781c5026219040a0854b0b660aa431040618012018470284c90b46022c180406180723abc7458c9101b100660048bf50896018400c84c91c0a02641cd85a301173c1c049401980c200640be8bf508b618c45d18ab7161a24bc5d7401997ea112c00480610116006422686311b0600e40c2810f018e063c0be808f0d96062c09b810c811f) (q (ReplayFast.packedGroup 6 0xcfc4a440278066104c00f802b00ce1d1412d8027006e0fac3c080a1107616ec02f40a182520f5c435405f90760f9c425878100ca337201bc5d105760fac01b8017127d009e01580a10742019c03080330826007c013805f06063b0c79588d70409017e019841300ce009c425801d005602841d0806102de20ec00f8745018a032c06b81d50f460c3402f40d79096007441d863b0f010316062883a804f00cc2098067003e1d14015883b0742018400980c501a6009c43040c59a1a1d12013c16f004e0d3c0d380c506cd028601580670742018405085611c0902860338033082600ac00f83a100c2096c41d85bb064a1d140b780a101ae3b7c32d86530c0219e41e0852701e61fe4708865f014a0e9465783b30f0221840328ea1109503ce2e884e9181e0c7206bc03300ce007c209880f10761d140e780d68143019c0198413101e007c1d0806104b620ec3a281cf0142035e38f872309ae0a4a050c413101e1d1426b85d109b6164c41d85bb039e3b7c20286570ca6191c32580ad046233bc14582850336067415082ef103e02844154067803e096c68c802a8067007c3a580331a3a21041f1801d07ca1e1c31d83e110a100ce00f802b0742018476988530626076440a80331e560c240fe867f1b9601e2019c02b003e214c019833f10fe214c44185c300ce0e842618b7a80cf1e1c189874b150202b464483e710a100ce3c3802b0742018400f8853062620540ec8ed30bb200cc15d8a81057e092c18488250cfe122a019c01f00560e840308853062620540ec8ed318760c2433f833f0b5d007e1d0801f00c200ac1d081d7004f05bc00c8190803f3474025800107c20f8c00e801f11061e1c42084350c79007e01583e3003a0f8468e804b000205f41d0840d006606141bd82cf07a604dc32b860f0d0a1b5c03386cb108e213413281290a52007c6a68be11b1e009c5fe8dd117f5019e09b86570d0a126c436801f06da39aa019c3e3003a34740258001006621d43bf863d107100ce1f1801d07c234740eb804b00020e841e9816f00ce00cc379877d05661de429480d718a206445ec86e10121035e2788470806716d409b82cf0066195c32c886d0dae1b0426884f680cf000425a883d09a22ec2019c5290c9100ae019802b01ae00040258d1d07c2019c20c87bb0ece1eb43d783bf07be18f400e4067806600ac06b83e11a3a012c00087bf0f0e21040e08195077e00742948067086a38ea06bc0330056035c68e81ae81af00cc01584190e96065405583e30e96007468e83e510821e1c03385c1025203cc287817f01ad03ce0e186d501e506be3d683e50ece0f8c0d7801d07c233cc3d740f3819e034c16781370a52007c32b865b0ed638ec032868501e6179c73540d782520c940e181a10cb604dc057c3e3003900ce0e281b101ae06dc01980af008e096a0e2c1b70066173c60240af80961e040e28315101e0464000887b09aa02bc0258781038215b46ae8403105605840c186150c6a08bc10d82490ff10716000887b107632ac05784d50cb619cc6e48385075906fe7a7801c836f173464581b68373000423884a1107906de68e81b1081e0f8412d804710921d0c1f2877f00ca34741f183d31072007400f88688363035c3dc81b119c6347400e83e10f5e1cb41f287670c761eb20d8c0d707c61ee206bc41501ae15b42c585cf193e1eb20d7c3d30f6906561e9887082d70fac00e406f980e3b5c097403b83aa06440b581af18d20c4418c804b05c2147412d85cb1a56301c62780b70b5a1614106820b0bee00ec03740f38d0e18041e5819d032a03ca0a8c37f02a1068e18d8187064504ae0db8b8a819b3bd462d8ec70fca2d52053c30d05760f9402581b10f2a06c40d182d105b20aec02fc1cf1b72195c36b86470d0a387c2e083e500be06e432284950d721c6409580a706da33641ec886a814f14ac0e78db90cb6180432b86470cea197c078819d019a029c10382a28373387c40f41b183460b4416c82bb0362205c025873d0a560f9441d85bf1aa23a7434d836d0d0a0f6425441b185b20f9441d81a305a20b64025873d0b7e198c33687f302b220d20d1c2dd003904ae131812b1c0d062e065819b0dd2091a0a3c901028e08a41168a5c830f313c21f40e389d2038a09ec0650b3a180c1b940c58892031200dc00f0035026e04d866881030004040413783960cea092c1a30361048616d812480c70b5c03140c9857609fa062c45306b9016e07f85628093340467540478ada301a00ec01d10fa347402d801d10fa1bf441f805b1102171400e887d008e0f943c281cb1792194c32581db110a10f42cb8f470e920314024885c818b007443e83e50f0a20fc02d88810b8a072c5e486550d760cf470288768093007443e81db087a16641f287850e3a016405e8c37019201744908d6510ee012441787dd1045016e00e887d00b634643de405b907e00040be805b018a1d24054801d10fa0f943c283e1010626a44e5405b827a007602d8431024213e444287bd026e22040008749003a383c0cd81870d3104de090888500b605543de4121826e10c4090861b1102016c3de81c70876062c35141a58152325463c8d1483171974655830b107d04de0d285cf00b620bc2188137180a06fa09bc05b0f7a058c21881210c36220421c8b210e92012c18a818a8243) (ReplayFast.packedGroup 6 0xb9a03fc99f144d011e023800100263b5c2808594808f011c1b58706808f027419f800100fe1404128801b1d2a000403f836b0a02004c3d38ef5013a02ac128801b183215f40be8311014e34d41108047073e11a4259846f1e8a02cc1dc80e1168e08a45d340b395b62c1458886dd04fa2c2a055c00100261e9c77a82e7061e34d417d81a71a360fc46278174813b01fc1b5805b00fe140400080130f4e0dac77a8c190b96382402a837700e2061c62781090b1634d404e83f11cc604e416285af1df21db204ec36b199a1f5c1ec8261048e2abc40c407f8002004c28087a708d2172c1b5810d00fe30ec1d8856f18823b2203fc36b096612042e5810d0ada3bd428080b70002004c059809d06d601ec19b84890c62067c03f832f01aa000c13480f714ea2c3455b80050156031a05bc0b706d6172c2448631189e003c2bd40b78a02000400982670b960dac234810d0ade0ec4620856d09660ddc77a833f016e0b84173819702b61b3a05bc39505f634f406f839e8167114c22b844d0a5e3c62050cb0f17662e943888baa81031c44539407d879209144dd406f8fbe004c037407799720642031c0ff0dfd0186083811a80b3018c43d80590e8e01844418c2100c2220c031887b00b21d1c03b8c9d107901de03b83130f7501de3dd8077003a018c43d8061110616e402c8747102202040ec807d05760b34160878310422fdc02e84591aa2029434c83091e561aec4638875081230fa03ec0611106204403b801d0a32018c43d85b900b21d1c0e880a10f0604c442686bf00f9028603b801d00c2220c408851900b21d1c031887b03a20f6435f886c81030184441881100ee0074031887b107a020436d878307b221b2040c077003a20f40318e2310f501de031887b00c2220c2dc80590e8e074403b885b0986000c0e98c210d321a8c3dd86bb0cba33f42c4883d061220b203bc0770336020203bc07701030f9c030888300b21d1c031887b03a2020438780f4810301641f5817a80ef018402c874700c621ec44180cb01a2034c3fd886309de01dc02c874701a6218c06887fb09de032c0408bcb10e90206031887b00c2220c2dc80590e8e074421b86970d12034c43180d10ff601ce6888cb280c3016412d831700c20c2c41687bb00c621ec039840b1e9e21d2039c0590e8e148c3c787ba80c301cc3c18063003a21ec050881101020c5c41e80611db1020602c806310f6020442d87470c36354434e85ff0d3215a43dd85230abe345443a8863071e3722050c0590e49020602c872500c621ec03987830c3620440408061107a0c5c18589650f750206031800316ee0cfc653407d87aa21b2039c14300e60f3c18a8dce80e701cc031887b003a01643a38633062a20f2039c05902861f7c3a385231e1a2a94031887b00b2050c3ef87bb1e1a186c3a381d105ce0c2c41681630306184c6a840639a3a096c02cc0590f76018c4418073107a01f420b8d1d10f501f6039883d00fa02042b4869901421b0c43d40a188e201643dd81c100c633ec441408180960164039883d060e3c34408824908e21eec0e080631106078c6978cd3031206640b08875014a1b0c2bc887b067e0d0c2a6824f003a383c0a6869b057e183c410814b0a6a0adc02e8e3280fb01cc41e82490ff6018c44180590f7611c40e0882d19f2193c34f86c30dde21ea02cc073107a0c24416806304921fec10d8059017a35ec42d84c300062d4a02cc073107a0c2441682490ff6086c03181e301ca01642618b4c80b301cc41e83090492078c072806306860c4c441871b191621ec02c8bcf186e21d4204814680c701cc41e8063062e1eea031c47100e620f418a881102320924039883d061620b43fd821b067e0c544088471154a373c15f88210e1614d403183cd150501ce19a807d07c60f84039407d993e21ea03bcbcb081221d2039c01d109a0f4c0dc4067839621546dc4061859605aa01dcbb50a4a08b43e3403780960b12019c04b062a0b12015c4191821009e11f80270a9e07c418d825b05fa140c199810505c1009e15282610cde11e200fc34104ad000e015801f062e00ac00f8bd104a2000c025808103ae036c1888319004e00cc01b8271040616ba01bc3190622094406d81d7009633a401b85390a6a14f429983f10076082c09d403b86fe075c128823300fa1ecc308403784a2075c119807d17a21a9c3d98037001e3d0201bc7b30632012c04083a112fe359455282b513ae115c226812b073a07fc147829480670c64188825103ae012c000823300fa0b7c17385350b9200ec05b803700661ecc634403b8096094c0eb80b30c2100de02582e70b9214d4129825103ae0004119807d016e00cc1268610806709441058d2b0c41009e015801f19d23c9440740038056007c001803304a2096c1988027057a06ac2748bd1006e04bc12d40378b960e841bb819f189e0ef421440338056007c18c800304a2096c119807d00de0b9a001c02b003e0c64001802787420062001c02b003e0e84657802707d631341f4803b0005009e128823300fa0af4657802705f6013c48780770ccd009e65783a1135a112c0398d84803f009c68e802b004e00cc209801f07420184769816f006e0c4c40781d907420c240c881fd0cfe032202fc2cd003900de0b78313101e3b4c0ec83a1061206440fe867f09ae)))) (q (q (ReplayFast.packedGroup 6 0x2774514851313e100ce0168c3b1206000c1d580eb018a053c17186290d5a142c55d8ab9157a152c2284031800601fa016cc3b16f62bcc01084d30006285c5528b7d0dbe2dd2001c1450005009604c84450c4d000e0128103025e00b42f18c3b01fe1504499832f1786047400183b11d920be4620402d87c600960168025006a0dfc02583f1189e393c219402d804a00cc07f803518760dfc02580010bba00b41f88e6303e6013c1d383fd028100b6019805700610096671803301fe30ec1bf804b0886094401680fb004a246412340339a3a00c401a8c3b06fe012c7678051086601341f881bd07a200dc29b8e708063178c02e802116f2041c00a402d820600b2012c04b020600d4219842b009a03ec1bf8443085a0094016c59b0879009612480010c4205b4620864c802b00b41bf814501fe00d42f18c3b009600542218beb004a03f409e402d93ba00b450b8c3b13e20a240598b6b004600e407c80190a9e088c0188025100a03f43178112806330ec011854f13fa008451384d313e200bc0168a17051228043118bdf00960df41ba8a25143604dc4f28ea30a8208cc14d825100660b1a016c33f13ba28a45138c3b13e20084025828f0df218a435684d308821a042a0896f141d0096010804b0a8e319c1248307062a1fd44148c8110a1008e5028a268043000402c401b9da22dea00bc0b90121001e003808717fe0302006c2f30e01002e016802513e100260058009001a2ec461d8b0f1572000427980931756077c5cd84bb0c4e2eca005c00b001a0cfc39b802300161cdc00b8501048e06d40d3800d067e0aec000801308d201c4049803919ee0ccc0718911057209b41be831d008e3ac200bc00b001a140c2808c610972107c0ab400d8146002e61d8009002e002c0068c3b001200041be807100aa0cbc40488050e7202dc3b8400b801a002c61d800903661fbc5bc85f1012e3c1406f86cd00720bda006cc3b0012003400bc0771d92145c4c3837d0a02140c00d400d828630ec00480010026005c5d887ef161e2de404b846515720a2400680390fa6054a006c097002600c400686ff004205f403040178a02140c00b8c6106fa006e234810e802f14040058c3b002e09441a080d506fa01c402a832f02be344c09a8818802f091c4d8805b0fad002e61d800100f6005c00d84830a9e014c736800b0b65006e61d80090a9e1fba00bcc3b001200042a787ef0b661404241801700a633c410a8cc304960414072400b870233c410a8cc307d6092c005804700e9002e1f480cc8013002c61d80650012029c00082290126006c11b8048803700040058c3b00ca13a400d88fb092230ec00580650072000427483c5031e38ac00d8093014e002411485d7093200f41398239009100f6009803c8017022461d800b1d9102260058009014e000404982290093002405384f3152a2d3c5a48b4509760e8c313400b8922002c04b80e080170024053822d010100262488c3b01860124005817700120ec461d80c300ee18da005cc3b0186048c61d8a870186020402489f1004a01dc05380ad09e6031c35786b50cc208ac56d854f09962b4458281eb008624a405d8e41093e0d1c04484bb0716002c07780ed024e13840858116818f36847898afb1c8a2b42061cc3b150e30ec58680a7187602b400084f31626160c0498b0509760e8c26c86b70cf617b458540a79876030a03dcc3b0265012619b80a318760004040804906d6243c0558c3b0a2e02b40408553014e01ea056c46101e501ee23b80811876154c279849d0d6a18b403d8b1112362aea03dc07718763b242658081045a13ac395807a814f30ec0534049815a30ec03b80811d92145c2a984cb0a9e02ac23b804909d502b661d807709e6020405885170aa6132c2a780ab03d611dc03d804916222c1422e834709763c4c35786a50a0e06cc0008251065a037c30e834d060901262798461045a012455d40a38e6e01de61d806580ca0df40328077014604f2053c13b0a2d028e2eb806504960aec00080810f3202b41a582e880ef12ac24c406580ca01dc2748595094e028c764407780ca140c764846901460432032c4e90496000404081b30932175c2ed81471d92031c2a780770e8a212c03280a90f021ee405380d680ef020415d80c71c3e1cf441880c901521eb405381d500ed051e24c813d8d42007209dc54b07b902060408c3b148d020653d8a3b010229d2007cc4108d20df4051851b0b2a003c49a41338a9e3b2208bc32b022d044e4188b550096033439f88eb19821eba066cec716aa04cc37384f30e420aec09d811314b206cc23580cc8277084c666853b039206ca089cec716aa0aec764805b03c22baa001c003022504e64c1875a826f2cbc681411d956e2ebc5868ba308ce0472098c163034104be01a8168825701643d685310f71048e5238b1107522c3208dc4d310fd04262698772820f126c00e4105835a0ab414c81f081ef042400c815081e7117458840279abe36f2011c0010576008c11e80710702009a072cec900e20e040d140e184a2037e2ec85e90a09035e3d2812281ab0e0c02d40cb8a8a15242a5846c81931cf43bb8830818f30ec25e8b5e818b2c3c5898b0b15e6117c54340a181422ae205bc0d30279005600a800f086502ce51389f1045a08a450989ca81570874568409d852e) (q (ReplayFast.packedGroup 6 0x2bc6358088804b32040284019989e3332003cd1d0009000e00b8003157a2ed461d8b13005e00e41978a010c4618ac330860b000e000c5da8019075e2e7c25d8baf07420e341fa8ba88007368c01c80031e8a2c3455b805702fa024c5d1400380320ebc1d08039004a0fec5588a871576015c04b8003046e08e40f4858302fa2a3c1c08055156a0fd423e802708ee2a7c05080711345009600c83af074200e402d802f051e1be4315860b000e18a435686230cc21c440468ba7134a12ec1c682290b060244012845107160fdc5a386810a0e1374065805700ba000c11c8b6116ea022c148820080b700641d783a116222c142c184bb161617b41fa867d0cd61a441c6841d010e016a046cab10e222e62004c0a7009e22f404688b48007002400140bd80121b8a041c009010501660048058803f002400f4077801201da05dc009031902e60048338816f002424240b58012090a059c009096902be00487c8815b002444c40ab801222ca01ec0090079029e00488be81470024485409d801222b204cc00911fd022600488b8810b033c07a406980d2187c38281a880df00240838058800300041f38009101e011c03787a903a2021405480890d3a17fc07883eb00fd02262e48e53180a22e2042c0a901090006044831504a213a400085da80a70024029407d828601f2049c467125d0246147809881170a44045400580120012047cf2f1e69022618a8004810b05942058c2a80eb10246544015802a214202dc17d00e9005e004805a8007000c00b40078006001a041c003027101fe001817080fb000c03e406f800601ba00fc003003d01ee001815280ef000c3ce407580063a52009c01309d901b6001821680d7004c1af4069800603a2033c0030de90196001824480c3000c4ae405d80061bc202dc0031271015e001808480ab004c5eb405380060952028c0030ea1013e001875c809b000c3a7404b80061d5a024c0030e51011e0018738808b000c3a6404180061cfa01fc0030ea900f6001875a806f000c3a2403580061d4a019c0030e5d00c6001874a805b000c398402980061d7a011c0030ec5008600187588027000c0094017931e095a000c00100261e9a00ac0030e7e1ebc610884a8017000c041400584b6000e002833f000630ec1d58c3b0016008c00b80051622005415d802100020efc0848019016a34ac31f8620802f002c0018c3b13e200542a0800501d600c458780ad00d22bec5e682d3002d008e0018611000a002c61d81d703ca000415d8a87030204aa00ac005002a0cfc0114015800a0cfc010801d000a002c58880150576000c025825109aa134c06d88331082088c67187691076123c1a58830802b001415d8e1f0029008e002804b0139005619a80050096027400a800b0042012c588802d0f01005619a800b000a0084025809d003a0b941738b11053609ec26a84d3099e005438c871505222c4c5438ae709c60a1c223863c802b0014005804b066a0274588802109a6000400a84b5161e338c21a4015866a0014005804b013a2c4400080f70696130a005c00505760084075800b014a00cc232803504f6008c1b58015181600a402281fb0c5617d4349806d09aa134c114803d003a00dc10781cb1c46019c023887107b6046a01bc037004600cc124802109aa00fa01ec023004200cc26a8037049200f401fc34b106500f601183ed006a001400580a506d6005413d803308ca00a40fd82290042134c26a80eb0c5617d403686930576072c72c8e1f008e046a011c03d006e0924019800b014a001415d80210096135426980231066210405e8ce30f5a1da441d85c31a96123c0df88388047001401b8023006a09ec01984650042134c12482bb009603ac1928ddd0cb601240888787007e0104187831919c61dd43b38769026101260198005057600846ee865b0d3e002c0528023005200d413d846503f608a426984d50c561a4c01e81cb0b8e011c08d84fd015d011e329864b0cb6185c1878319008e333c0248ce30f71012620d8c92808f338c415403d804600dc124803504f600cc232800505760084025800101d620c43bc8c0b064a072c72c86e3007e010432d831903420c3c0f74023802a000c0188a25001607e40028021020e008c2f88c610aa900de39b8004802f03e40f9800500960cfc39b82df002e2fbc11f83230a7e0c6a01ac00b03f2001402580f9020200d4557833f05be07dc17a8017063500d601a80050066002c000876f016a02f4260833f0fb2121201ac00503f200c401982bb004211542038ce3067e0452019c03300d62aea019c031176211840018a270052002c0fc80eb03f604fc3118bdf000a000c513801906ea0ebc19f8ef704a2385c599400b806207e400280030102002c5af8ec90a2e08b42a7846101562aec03581fb0c462f7c0bc8d6c8063001400086c6805b134c6718786800b00c40198469005a000c00080eb06fa1aac61d83ab120600dc00289f115a236b42f986091b3e2c2a002c37d000211a43558c3b120600dc0018005145200d4511400586fa000423486ab01d6001459a8043029e0442002c0eb08ce001201bc00301d627745438a8f157a010c3b24031987600b401b8a87157a000c4ee803104d2160c1b08ab4806f000c0a489f1145209a401ac711144100ce61d8003005a023c0198a25144e) (ReplayFast.packedGroup 5 0x1504037400b82ba30ec013800b03aa00141a183130002003403c402782ba018c61d86a1001f001461d8341067e00742ea8033004e003417983130136077403d800f024100ce0018ec8805f0a344db401380ce004a015c0d9051a00ea00fc01f1e0600aa00fc01f0057000c058401f846e04b44c3812504a2007c05a834300d20cb2013c299004b01e4000402180be0002009c7af00b2211442884ad008100262db841900561b143728ca48003001468e880f001205f400081550026013c1908439012a102c45d86ed0b1a22d41c281a4802700141a18c0500260014185880f0002170c00480210872102c406402180a200840b185671ade047c34b83850c9633b41dd80448027002400980a9008d004e023880f00261a742ff8d151011004e4078e550003203c004817d007a020c00080ab1842345405385fd0bfe15a434e8027101e071c7a78e7510250006004817d0106203c01280130112059448b8c8d00010096004817d010600f4002880f013a308475a80a702c60c2c0564013995a014a000c0a70002204a004c005101e0024009803d015e0c5c18480a7015a159405f809d00a632b40298013007a203c00280af062e029c18480ad0012022420481670f361a5c34480728027004c00287a9062e2052009c02f0012203c2be84d31a8a009465480130f8a0c8437680948027203c01784d31a8a002400283410612004c029880d01ce05bc3d1815880270014184880f004a32a4209802f09a635140048341002600cc640888911160e3c26440338b86225444b8789110e32c41c7816f01a2168c0b98ce50f3e01ac4494013800a0c2440780251952104c01784d31a8a002427780e7002622545e58896802700bc012800909de00cc4078ca9082615f4009834b0481004e009880680671594002880f00fe002c7298f310d2e1a74178864b0bfe1b0410c818b01e232ec0528491016e274437b873a804b00bc40784d31a8a0024002803300420c240128051008a159427780e719922f2c01a402f901e07440234009800a0cfc4078009007a00fc01985c309ba0c5c184804f00a2350c19385650d8a1af41e0869f0c96149c7298193039a355c024802f04ba335c296804c801300e43d48809001202940b7800506820642004c059000a0c5c40781d1098a002201cc80f03a2001401c87a9062e012c05680ab0112029c2b2816701a616e46a984091a8a1a5c69c822b1a0d012e407804b116a01d4458404b89ba012c36280551a8622ea025c04b101d015626e880f0b86193c3628d4309f6226c667822b0011012e2e18c9a80730c2418580af0f8a26643e5402f80920f6402540278106))) (q (ReplayFast.packedGroup 4 0x4626984ff0dd60d2c014400f806200241f380590022395426f80a90d2e023c0dd80d310ce002c446800b0172323c1a5800e802300343df400f918a223c0118c35013100261f0801100120f9c05140098022003c1f0805307aa007401b886b00c200241f780a910fe1e04094830b001620ac430832702c60b22008c01107c20fa43c040118a82003c1f083d5001a01f4008803710d621fc05481290b9e0c540008119004218340b28c0510e5004602c800989a6014c01b80a900121864262885910e632b4430400f87c21ee4006c309062600344b9834303b20cfc3808024801b0c4c0008309067e000c00781ff17c611340088277001a1e82007c3130002000c01586a8801b00bc55e828114722a4c1158aa2800f001c029400b803e3b82003c0031876003c2a080b3000e009c28b4007800a007c003822100160c5418980128017001400b80070016003c2a080b3090e1a5400680bd1762347405d400d803e0062005cb7b003616cc05e8081062a07f2003c00506820d0c00b800f0a82007c11c800710960054006803516ae003c2a080b3002e2de402c8b7b09ea133c24984971312007c595804103a21c2438685bd0466002c72a86970d3a17fc50b803300860a7c04f83c0802b0c541898014806b121c06e8694806735b40428ac8804f) (q (ReplayFast.packedGroup 2 0xa3447a400b80120c1c000833f040601e2004c3e70006002418a833f07d200240298001189e34ac0058975065d002e00f87a1048e348c162400980b2003c004800d0862134c0088c9700ee003c0048011192e137c006800b0f8209bc1a587b08023002400683e900ca003c2698431002200b439a834b00d9) (ReplayFast.packedGroup 0 0x14003800900060cfc183800100160bcc101803b01b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19849 : (runProg 6 (evenMask 217) (s19849,get4 s19849 0) p19849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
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
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h40 h84 h86 h88 h94 h98 h104 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u108 (R u106 (R u98 Z2164 98) 106) 108)
  have u110 := (R u108 (R u106 (R u98 Z2173 98) 106) 108)
  have u122 := (R u108 (R u106 (R u98 Z2176 98) 106) 108)
  have u74 := (R u108 (R u106 (R u98 Z2177 98) 106) 108)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s19849 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5223 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z6781,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,(R (R Z2343 u105 105) u110 110),Z3397⟩,⟨⟨(R Z191 u84 84),(R (R Z5310 u20 20) u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1292,(R (R Z7036 u118 118) u122 122),Z1292,Z1292⟩,(R u113 Z2623 113),Z3704⟩,⟨⟨(R u88 Z393 88),Z5831,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1491,(R Z7263 u118 118),Z1491,Z1491⟩,(R u88 Z2892 88),(R (R Z4199 u20 20) u84 84)⟩,⟨⟨Z689,(R (R Z6424 u40 40) u104 104),Z689,Z689⟩,⟨(R u98 Z1860 98),(R (R Z7677 u105 105) u122 122),(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z3189,(R (R Z4933 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z5244 u20 20) u84 84),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1071 u86 86),(R (R (R Z6863 u40 40) u104 104) u105 105),(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R u63 (R u15 Z2411 15) 63),Z3465⟩,⟨⟨(R u65 Z238 65),Z5546,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1364,(R Z7104 u74 74),Z1364,Z1364⟩,(R Z2671 u20 20),Z3763⟩,⟨⟨(R Z484 u42 42),(R (R Z6004 u40 40) u104 104),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z7291 u122 122),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,(R Z2989 u42 42),Z4578⟩,⟨⟨(R u15 Z741 15),(R Z6624 u118 118),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1924,(R (R Z7817 u118 118) u122 122),Z1924,Z1924⟩,(R u127 Z3253 127),Z5047⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5267 u20 20) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,Z6904,Z1167,Z1167⟩,(R u49 Z2511 49),Z3560⟩,⟨⟨(R Z294 u86 86),Z5621,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1398,(R (R Z7167 u74 74) u110 110),Z1398,Z1398⟩,(R u49 Z2719 49),Z3829⟩,⟨⟨Z562,(R (R (R Z6143 u40 40) u74 74) u104 104),Z562,Z562⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z7457 u110 110),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,Z3071,(R (R Z4775 u20 20) u84 84)⟩,⟨⟨(R u15 Z759 15),(R (R Z6712 u118 118) u122 122),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2104 u42 42),(R (R Z7852 u118 118) u122 122),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u63 Z3271 63),Z5090⟩⟩,⟨⟨⟨Z150,(R (R Z5288 u20 20) u84 84),Z150,Z150⟩,⟨Z1238,(R Z6945 u122 122),Z1238,Z1238⟩,(R u49 Z2545 49),Z3642⟩,⟨⟨(R u79 Z341 79),Z5758,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1442 u84 84),(R Z7200 u118 118),(R Z1442 u84 84),(R Z1442 u84 84)⟩,(R u63 Z2826 63),Z3874⟩,⟨⟨Z618,(R Z6225 u118 118),Z618,Z618⟩,⟨(R Z1812 u97 97),(R (R (R Z7612 u40 40) u104 104) u105 105),(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z3124,Z4872⟩,⟨⟨(R u79 Z791 79),(R Z6745 u74 74),(R u79 Z791 79),(R u79 Z791 79)⟩,(R u108 (R u106 Z2279 106) 108),Z3318,Z5178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5227 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z941 u20 20),Z6790,(R Z941 u20 20),(R Z941 u20 20)⟩,Z2351,Z3417⟩,⟨⟨(R u1 Z201 1),Z5422,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1302,(R (R Z7049 u74 74) u110 110),Z1302,Z1302⟩,(R u113 Z2634 113),Z3733⟩,⟨⟨(R u1 Z408 1),Z5865,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 Z1529 94),(R Z7270 u118 118),(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u49 Z2920 49),(R (R Z4213 u20 20) u84 84)⟩,⟨⟨(R Z696 u30 30),(R (R Z6465 u40 40) u104 104),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1892,(R Z7685 u118 118),Z1892,Z1892⟩,(R Z3201 u30 30),Z4967⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5248 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1083 22),(R (R (R Z6868 u40 40) u104 104) u122 122),(R u22 Z1083 22),(R u22 Z1083 22)⟩,(R u127 (R u79 Z2437 79) 127),Z3493⟩,⟨⟨(R u22 Z261 22),Z5554,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1375,(R (R Z7116 u74 74) u118 118),Z1375,Z1375⟩,Z2685,Z3771⟩,⟨⟨(R u15 Z519 15),Z6044,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7334,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z3024 63),Z4737⟩,⟨⟨(R u79 Z745 79),(R (R (R Z6632 u40 40) u104 104) u105 105),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1944,(R (R (R (R Z7822 u40 40) u104 104) u105 105) u122 122),Z1944,Z1944⟩,(R u127 Z3257 127),(R (R Z5059 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5272 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1216 88),(R Z6913 u110 110),(R u88 Z1216 88),(R u88 Z1216 88)⟩,(R u113 Z2525 113),Z3578⟩,⟨⟨(R Z299 u86 86),Z5708,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1406,(R (R Z7171 u74 74) u122 122),Z1406,Z1406⟩,(R u113 Z2744 113),Z3842⟩,⟨⟨Z579,(R (R Z6164 u74 74) u118 118),Z579,Z579⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7470 u40 40) u104 104) u110 110),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3084,(R (R Z4782 u20 20) u84 84)⟩,⟨⟨(R u15 Z763 15),Z6722,(R u15 Z763 15),(R u15 Z763 15)⟩,Z2204,(R u127 Z3291 127),Z5112⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5298 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1262,(R Z6981 u122 122),Z1262,Z1262⟩,(R u113 (R u98 Z2570 98) 113),Z3661⟩,⟨⟨Z349,Z5785,Z349,Z349⟩,⟨Z1447,(R Z7223 u110 110),Z1447,Z1447⟩,(R u127 Z2841 127),Z3880⟩,⟨⟨(R u79 Z645 79),Z6248,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1817 u97 97),(R (R Z7629 u110 110) u122 122),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u127 Z3151 127),Z4910⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6751,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u108 (R u106 Z2283 106) 108),Z3325,Z5185⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5232 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z965 u84 84),(R Z6816 u118 118),(R Z965 u84 84),(R Z965 u84 84)⟩,Z2358,Z3437⟩,⟨⟨(R u1 Z213 1),Z5512,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 Z1315 94),(R (R Z7064 u74 74) u110 110),(R u94 Z1315 94),(R u94 Z1315 94)⟩,Z2647,Z3745⟩,⟨⟨(R u1 Z426 1),Z5890,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1536 94),(R (R (R Z7276 u40 40) u104 104) u118 118),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u49 Z2930 49),(R (R Z4230 u20 20) u84 84)⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R Z6492 u122 122),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨Z1900,(R (R (R Z7780 u40 40) u104 104) u118 118),Z1900,Z1900⟩,(R u63 Z3238 63),Z5012⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5258 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R Z6880 u110 110) u122 122),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,Z2454,Z3500⟩,⟨⟨Z269,Z5561,Z269,Z269⟩,⟨Z1388,(R (R (R Z7145 u40 40) u74 74) u104 104),Z1388,Z1388⟩,(R Z2696 u84 84),Z3794⟩,⟨⟨(R u79 Z543 79),(R Z6080 u105 105),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7368 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z3049 127),Z4756⟩,⟨⟨(R u79 Z749 79),(R (R Z6644 u40 40) u104 104),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z7830 u40 40) u104 104) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,(R u127 Z3263 127),(R (R Z5064 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5276 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z6917,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,(R u113 Z2530 113),Z3613⟩,⟨⟨(R u15 Z308 15),Z5719,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1423,(R (R Z7181 u40 40) u104 104),Z1423,Z1423⟩,Z2767,Z3849⟩,⟨⟨Z599,Z6184,Z599,Z599⟩,⟨(R u106 (R u98 Z1755 98) 106),(R (R Z7475 u105 105) u110 110),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,(R u108 Z3105 108),Z4814⟩,⟨⟨(R u15 Z767 15),(R Z6729 u118 118),(R u15 Z767 15),(R u15 Z767 15)⟩,(R Z2241 u105 105),(R u127 Z3295 127),Z5152⟩⟩,⟨⟨⟨Z172,(R (R Z5302 u20 20) u84 84),Z172,Z172⟩,⟨Z1282,(R Z7008 u122 122),Z1282,Z1282⟩,(R u49 Z2595 49),Z3672⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z5803,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1471 u30 30),Z7230,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2855,(R (R Z3982 u20 20) u84 84)⟩,⟨⟨(R u79 Z656 79),(R Z6272 u105 105),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1840 u34 34) u40 40) u44 44),(R Z7658 u118 118),(R (R (R Z1840 u34 34) u40 40) u44 44),(R (R (R Z1840 u34 34) u40 40) u44 44)⟩,(R u127 Z3162 127),(R (R Z4923 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z6757 u40 40) u104 104),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R u108 Z2293 108),Z3352,(R (R Z5208 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5237 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z6827 u118 118),Z1023,Z1023⟩,Z2368,Z3458⟩,⟨⟨(R u65 Z227 65),Z5529,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1338 u74 74) u122 122),(R (R Z7080 u74 74) u118 118),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,Z2661,Z3759⟩,⟨⟨Z471,Z5972,Z471,Z471⟩,⟨(R u94 Z1545 94),(R Z7287 u110 110),(R u94 Z1545 94),(R u94 Z1545 94)⟩,Z2978,(R (R Z4239 u20 20) u84 84)⟩,⟨⟨(R u15 Z731 15),(R Z6596 u118 118),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1919 u97 97),(R (R (R Z7797 u40 40) u104 104) u105 105),(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R u127 Z3249 127),Z5026⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z5263 u20 20) u84 84),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u88 Z1158 88),(R Z6888 u74 74),(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R Z2478 u40 40),Z3540⟩,⟨⟨Z284,Z5578,Z284,Z284⟩,⟨Z1393,(R (R (R Z7155 u40 40) u74 74) u104 104),Z1393,Z1393⟩,Z2700,Z3813⟩,⟨⟨(R u79 Z551 79),(R Z6108 u74 74),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z7416 u40 40) u104 104),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,(R u127 Z3057 127),(R (R Z4770 u20 20) u84 84)⟩,⟨⟨(R u79 Z753 79),(R (R (R Z6651 u40 40) u104 104) u122 122),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2025 u104 104),(R (R Z7840 u105 105) u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u63 Z3267 63),(R (R Z5069 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5281 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z6937,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,(R u113 (R Z2540 u97 97) 113),Z3617⟩,⟨⟨(R u79 Z331 79),Z5746,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1432,Z7194,Z1432,Z1432⟩,Z2774,Z3861⟩,⟨⟨(R u108 Z609 108),(R (R Z6207 u40 40) u104 104),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1788,(R Z7574 u110 110),Z1788,Z1788⟩,Z3115,Z4821⟩,⟨⟨(R u79 Z787 79),(R Z6739 u74 74),(R u79 Z787 79),(R u79 Z787 79)⟩,(R u108 (R u106 Z2272 106) 108),(R u127 Z3299 127),Z5161⟩⟩,⟨⟨⟨Z185,(R (R Z5306 u20 20) u84 84),Z185,Z185⟩,⟨Z1287,(R (R (R Z7020 u40 40) u104 104) u118 118),Z1287,Z1287⟩,(R u49 Z2609 49),Z3686⟩,⟨⟨(R u88 Z382 88),Z5811,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u94 Z1481 94),Z7257,(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R (R Z2882 u24 24) u40 40),Z4174⟩,⟨⟨(R u79 Z660 79),(R Z6328 u105 105),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u98 Z1848 98),(R (R Z7670 u40 40) u104 104),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u127 Z3166 127),(R (R Z4927 u20 20) u84 84)⟩,⟨⟨Z864,(R Z6762 u118 118),Z864,Z864⟩,Z2318,Z3378,(R (R Z5218 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5224 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z914 u84 84),Z6785,(R Z914 u84 84),(R Z914 u84 84)⟩,(R (R Z2344 u105 105) u110 110),Z3399⟩,⟨⟨(R Z192 u84 84),(R (R Z5311 u20 20) u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1296,(R Z7038 u74 74),Z1296,Z1296⟩,(R u113 Z2624 113),Z3716⟩,⟨⟨(R u88 Z396 88),Z5834,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1492,(R Z7264 u122 122),Z1492,Z1492⟩,(R u88 Z2903 88),(R (R Z4202 u20 20) u84 84)⟩,⟨⟨(R Z692 u30 30),(R Z6428 u105 105),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u108 Z1864 108),(R Z7682 u110 110),(R u108 Z1864 108),(R u108 Z1864 108)⟩,Z3194,(R (R Z4934 u20 20) u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z5245 u20 20) u84 84),Z35,Z35⟩,⟨(R Z1072 u86 86),(R (R (R Z6865 u40 40) u104 104) u110 110),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u63 (R u15 Z2417 15) 63),Z3488⟩,⟨⟨(R u65 Z239 65),Z5550,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1366,(R (R Z7105 u74 74) u118 118),Z1366,Z1366⟩,Z2678,Z3764⟩,⟨⟨(R Z485 u42 42),(R Z6008 u105 105),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R (R Z7292 u118 118) u122 122),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,(R Z2990 u42 42),Z4694⟩,⟨⟨(R u79 Z742 79),(R Z6628 u122 122),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1932,(R (R (R (R Z7819 u40 40) u104 104) u105 105) u110 110),Z1932,Z1932⟩,(R u127 Z3254 127),Z5050⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5268 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1168,Z6905,Z1168,Z1168⟩,(R u49 Z2515 49),Z3561⟩,⟨⟨(R Z296 u86 86),Z5663,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1400,(R (R (R Z7168 u74 74) u110 110) u118 118),Z1400,Z1400⟩,(R u113 Z2738 113),Z3830⟩,⟨⟨Z565,(R (R (R Z6144 u40 40) u74 74) u104 104),Z565,Z565⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z7459 u118 118),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,Z3073,(R (R Z4779 u20 20) u84 84)⟩,⟨⟨(R u15 Z760 15),(R Z6713 u74 74),(R u15 Z760 15),(R u15 Z760 15)⟩,(R Z2107 u42 42),(R u63 Z3272 63),Z5106⟩⟩,⟨⟨⟨Z154,(R (R Z5289 u20 20) u84 84),Z154,Z154⟩,⟨Z1247,Z6959,Z1247,Z1247⟩,(R u49 Z2546 49),Z3647⟩,⟨⟨(R u79 Z343 79),Z5760,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1444 u84 84),(R Z7201 u122 122),(R Z1444 u84 84),(R Z1444 u84 84)⟩,(R u127 Z2834 127),Z3875⟩,⟨⟨(R u15 Z621 15),(R Z6228 u118 118),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1813 u97 97),(R (R (R Z7616 u40 40) u104 104) u118 118),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u63 Z3127 63),Z4875⟩,⟨⟨(R u79 Z792 79),(R (R Z6746 u74 74) u118 118),(R u79 Z792 79),(R u79 Z792 79)⟩,(R u108 (R u106 Z2280 106) 108),Z3319,Z5179⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5229 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z960,(R Z6791 u118 118),Z960,Z960⟩,Z2352,Z3418⟩,⟨⟨(R u1 Z206 1),Z5426,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1303,(R Z7050 u74 74),Z1303,Z1303⟩,(R u113 Z2635 113),Z3735⟩,⟨⟨(R u1 Z411 1),Z5869,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1530 94),(R (R (R Z7272 u40 40) u104 104) u105 105),(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u49 Z2921 49),(R (R Z4214 u20 20) u84 84)⟩,⟨⟨(R Z697 u30 30),(R (R Z6468 u40 40) u104 104),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1894,(R (R Z7687 u118 118) u122 122),Z1894,Z1894⟩,(R (R (R Z3224 u110 110) u118 118) u122 122),Z4970⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5254 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1086 22),(R (R Z6870 u105 105) u110 110),(R u22 Z1086 22),(R u22 Z1086 22)⟩,(R u127 (R u79 Z2443 79) 127),Z3495⟩,⟨⟨Z262,Z5555,Z262,Z262⟩,⟨Z1376,(R (R Z7141 u74 74) u110 110),Z1376,Z1376⟩,Z2690,Z3773⟩,⟨⟨(R u15 Z524 15),Z6072,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7336 u40 40) u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u63 Z3025 63),Z4747⟩,⟨⟨(R u79 Z746 79),(R (R (R Z6639 u40 40) u104 104) u110 110),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1946 u34 34) u40 40),(R (R (R Z7827 u40 40) u104 104) u110 110),(R (R Z1946 u34 34) u40 40),(R (R Z1946 u34 34) u40 40)⟩,(R u127 Z3258 127),(R (R Z5060 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5273 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1217 88),Z6914,(R u88 Z1217 88),(R u88 Z1217 88)⟩,(R u113 Z2526 113),Z3589⟩,⟨⟨Z300,Z5712,Z300,Z300⟩,⟨Z1407,(R (R (R Z7172 u74 74) u118 118) u122 122),Z1407,Z1407⟩,(R u113 Z2745 113),Z3843⟩,⟨⟨(R Z587 u44 44),(R (R Z6168 u74 74) u122 122),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u106 (R u98 Z1749 98) 106),(R (R Z7471 u40 40) u104 104),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,Z3086,(R (R Z4783 u20 20) u84 84)⟩,⟨⟨(R u15 Z764 15),(R (R Z6724 u40 40) u104 104),(R u15 Z764 15),(R u15 Z764 15)⟩,(R Z2212 u44 44),(R u127 Z3292 127),Z5114⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5299 u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1264,(R (R Z7002 u40 40) u104 104),Z1264,Z1264⟩,(R u113 Z2571 113),Z3665⟩,⟨⟨Z353,Z5786,Z353,Z353⟩,⟨(R Z1468 u30 30),Z7224,(R Z1468 u30 30),(R Z1468 u30 30)⟩,(R u127 Z2846 127),Z3881⟩,⟨⟨(R u79 Z646 79),Z6260,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1818,(R Z7631 u122 122),Z1818,Z1818⟩,(R u127 Z3152 127),Z4916⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6752,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u108 (R u106 Z2284 106) 108),Z3326,Z5186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5233 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R Z6817 u122 122),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2362,Z3452⟩,⟨⟨(R u65 Z221 65),Z5522,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1316,(R Z7069 u74 74),Z1316,Z1316⟩,Z2652,Z3747⟩,⟨⟨(R u65 Z446 65),Z5918,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1538 94),(R (R (R Z7277 u40 40) u104 104) u122 122),(R u94 Z1538 94),(R u94 Z1538 94)⟩,(R u49 Z2932 49),(R (R Z4234 u20 20) u84 84)⟩,⟨⟨(R u15 Z726 15),(R (R Z6575 u40 40) u104 104),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1901,(R (R (R Z7781 u40 40) u104 104) u122 122),Z1901,Z1901⟩,(R u63 Z3241 63),Z5016⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5259 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1129,(R (R Z6883 u118 118) u122 122),Z1129,Z1129⟩,(R (R Z2475 u40 40) u44 44),Z3506⟩,⟨⟨Z275,Z5563,Z275,Z275⟩,⟨Z1389,(R (R Z7150 u74 74) u118 118),Z1389,Z1389⟩,(R Z2697 u84 84),Z3799⟩,⟨⟨(R u79 Z544 79),(R Z6096 u118 118),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z7381 u40 40) u104 104) u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z3050 127),Z4759⟩,⟨⟨(R u79 Z750 79),(R (R (R Z6646 u40 40) u104 104) u118 118),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2001 u40 40),(R (R (R Z7831 u40 40) u104 104) u122 122),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3264,(R (R Z5065 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5277 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z6923,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,(R u113 Z2531 113),Z3614⟩,⟨⟨(R u15 Z309 15),Z5720,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1424,(R Z7186 u118 118),Z1424,Z1424⟩,(R u22 Z2768 22),Z3854⟩,⟨⟨(R u108 Z600 108),Z6200,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u106 (R u98 Z1756 98) 106),(R (R Z7484 u110 110) u118 118),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,Z3106,Z4817⟩,⟨⟨(R u15 Z768 15),(R Z6731 u74 74),(R u15 Z768 15),(R u15 Z768 15)⟩,(R u108 (R u106 Z2269 106) 108),(R u127 Z3296 127),Z5153⟩⟩,⟨⟨⟨Z176,(R (R Z5303 u20 20) u84 84),Z176,Z176⟩,⟨Z1283,(R (R (R Z7016 u40 40) u104 104) u105 105),Z1283,Z1283⟩,(R u49 Z2596 49),Z3677⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5807,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u94 Z1478 94),(R (R Z7231 u40 40) u104 104),(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2859,(R (R Z4054 u20 20) u84 84)⟩,⟨⟨(R u79 Z657 79),(R Z6288 u118 118),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1844 u34 34) u40 40) u44 44),(R (R Z7660 u40 40) u104 104),(R (R (R Z1844 u34 34) u40 40) u44 44),(R (R (R Z1844 u34 34) u40 40) u44 44)⟩,(R u127 Z3163 127),(R (R Z4924 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6758 u105 105),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2295,Z3355,(R (R Z5211 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5238 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1025 22),(R (R Z6849 u40 40) u104 104),(R u22 Z1025 22),(R u22 Z1025 22)⟩,(R Z2369 u42 42),Z3462⟩,⟨⟨(R u65 Z232 65),Z5531,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,(R (R Z7081 u74 74) u122 122),Z1341,Z1341⟩,Z2664,Z3760⟩,⟨⟨Z480,Z5996,Z480,Z480⟩,⟨(R u94 (R Z1547 u86 86) 94),(R (R Z7288 u110 110) u118 118),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,(R Z2986 u42 42),(R (R Z4242 u20 20) u84 84)⟩,⟨⟨(R u15 Z732 15),(R Z6600 u122 122),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1920 u97 97),(R (R Z7800 u40 40) u104 104),(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u127 Z3250 127),Z5028⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z5264 u20 20) u84 84),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u88 Z1159 88),(R (R (R Z6894 u40 40) u74 74) u104 104),(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R (R Z2479 u40 40) u44 44),Z3553⟩,⟨⟨Z286,Z5580,Z286,Z286⟩,⟨Z1394,(R (R (R (R Z7156 u40 40) u74 74) u104 104) u118 118),Z1394,Z1394⟩,(R u49 Z2706 49),Z3823⟩,⟨⟨(R u79 Z555 79),(R Z6120 u74 74),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1629 u30 30),(R Z7422 u122 122),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u127 Z3062 127),(R (R Z4771 u20 20) u84 84)⟩,⟨⟨(R u79 Z754 79),(R (R (R Z6652 u40 40) u104 104) u122 122),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2027 u104 104),(R (R (R Z7842 u105 105) u118 118) u122 122),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3268 63),(R (R Z5070 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5282 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z6939 u40 40) u104 104),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,Z2541,Z3618⟩,⟨⟨(R u79 Z334 79),Z5747,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1433,(R (R Z7195 u40 40) u104 104),Z1433,Z1433⟩,Z2806,Z3864⟩,⟨⟨(R u108 Z610 108),(R (R Z6208 u40 40) u104 104),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1789,(R Z7576 u118 118),Z1789,Z1789⟩,(R u108 Z3116 108),Z4823⟩,⟨⟨(R u79 Z788 79),(R Z6740 u74 74),(R u79 Z788 79),(R u79 Z788 79)⟩,(R u108 Z2273 108),(R u127 Z3300 127),Z5163⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5307 u20 20) u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1288,(R (R (R Z7021 u40 40) u104 104) u122 122),Z1288,Z1288⟩,(R u49 Z2610 49),Z3697⟩,⟨⟨(R u88 Z385 88),Z5812,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u94 Z1482 94),(R (R Z7258 u40 40) u104 104),(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R (R Z2883 u24 24) u40 40),(R (R Z4194 u20 20) u84 84)⟩,⟨⟨Z669,(R Z6344 u118 118),Z669,Z669⟩,⟨(R u108 Z1853 108),(R (R (R Z7671 u40 40) u104 104) u118 118),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z3175,(R (R Z4928 u20 20) u84 84)⟩,⟨⟨(R Z888 u20 20),(R Z6763 u122 122),(R Z888 u20 20),(R Z888 u20 20)⟩,Z2319,Z3392,(R (R Z5219 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5225 u20 20) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R (R Z6786 u40 40) u104 104),Z917,Z917⟩,(R Z2345 u110 110),Z3412⟩,⟨⟨(R Z193 u84 84),(R (R Z5312 u20 20) u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1297,(R Z7044 u74 74),Z1297,Z1297⟩,(R u113 Z2632 113),Z3719⟩,⟨⟨(R Z401 u104 104),Z5856,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1499,(R (R Z7265 u40 40) u104 104),Z1499,Z1499⟩,(R (R Z2906 u104 104) u118 118),(R (R Z4206 u20 20) u84 84)⟩,⟨⟨(R Z694 u30 30),(R Z6448 u122 122),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1871,(R (R Z7683 u110 110) u118 118),Z1871,Z1871⟩,(R Z3199 u30 30),(R (R Z4935 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5246 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1074 u86 86),(R (R Z6866 u40 40) u104 104),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u63 (R u15 Z2420 15) 63),Z3489⟩,⟨⟨Z247,Z5551,Z247,Z247⟩,⟨Z1369,(R (R (R Z7111 u40 40) u74 74) u104 104),Z1369,Z1369⟩,Z2679,Z3765⟩,⟨⟨Z512,(R Z6024 u118 118),Z512,Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7295,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2991 u42 42),Z4733⟩,⟨⟨(R u79 Z743 79),(R (R (R Z6629 u40 40) u104 104) u105 105),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1933,(R (R (R Z7820 u40 40) u104 104) u105 105),Z1933,Z1933⟩,(R u127 Z3255 127),Z5053⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5269 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1171,Z6908,Z1171,Z1171⟩,(R u49 Z2518 49),Z3572⟩,⟨⟨(R Z297 u86 86),Z5679,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1401,(R (R (R Z7169 u74 74) u110 110) u122 122),Z1401,Z1401⟩,(R u113 Z2739 113),Z3831⟩,⟨⟨Z567,(R (R Z6148 u74 74) u105 105),Z567,Z567⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7461 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3075,(R (R Z4780 u20 20) u84 84)⟩,⟨⟨(R u15 Z761 15),Z6714,(R u15 Z761 15),(R u15 Z761 15)⟩,(R Z2108 u42 42),(R u63 Z3273 63),Z5110⟩⟩,⟨⟨⟨Z159,(R (R Z5290 u20 20) u84 84),Z159,Z159⟩,⟨Z1259,Z6962,Z1259,Z1259⟩,(R u49 Z2548 49),Z3654⟩,⟨⟨(R u79 Z344 79),Z5779,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1445 u84 84),Z7218,(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u127 Z2837 127),Z3878⟩,⟨⟨(R u15 Z622 15),(R Z6232 u122 122),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1814 u97 97),(R (R (R Z7617 u40 40) u104 104) u122 122),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u63 Z3128 63),Z4900⟩,⟨⟨(R u79 Z793 79),(R (R Z6747 u74 74) u122 122),(R u79 Z793 79),(R u79 Z793 79)⟩,(R u108 (R u106 Z2281 106) 108),Z3320,Z5182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5230 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z961,(R Z6792 u122 122),Z961,Z961⟩,Z2356,Z3433⟩,⟨⟨(R u1 Z207 1),Z5453,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1304,(R (R Z7051 u74 74) u118 118),Z1304,Z1304⟩,(R u113 Z2636 113),Z3739⟩,⟨⟨(R u1 Z414 1),Z5870,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1532 94),(R (R (R Z7274 u40 40) u104 104) u110 110),(R u94 Z1532 94),(R u94 Z1532 94)⟩,(R u49 Z2927 49),(R (R Z4215 u20 20) u84 84)⟩,⟨⟨(R u94 Z705 94),(R Z6472 u105 105),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1896,(R (R (R Z7776 u40 40) u104 104) u105 105),Z1896,Z1896⟩,(R u63 Z3234 63),Z5003⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5255 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1095 22),(R (R Z6872 u105 105) u118 118),(R u22 Z1095 22),(R u22 Z1095 22)⟩,(R u127 (R u79 Z2446 79) 127),Z3496⟩,⟨⟨(R u22 Z263 22),Z5556,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1381,(R (R Z7143 u74 74) u118 118),Z1381,Z1381⟩,Z2694,Z3774⟩,⟨⟨(R u15 Z531 15),(R (R Z6075 u40 40) u104 104),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7341 u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u63 Z3037 63),(R (R Z4751 u20 20) u84 84)⟩,⟨⟨(R u79 Z747 79),(R (R (R Z6640 u40 40) u104 104) u110 110),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1947 u34 34) u40 40),(R (R (R (R Z7828 u40 40) u104 104) u110 110) u118 118),(R (R Z1947 u34 34) u40 40),(R (R Z1947 u34 34) u40 40)⟩,(R u127 Z3260 127),(R (R Z5062 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5274 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1218 88),(R Z6915 u118 118),(R u88 Z1218 88),(R u88 Z1218 88)⟩,(R u113 Z2527 113),Z3591⟩,⟨⟨(R u15 Z302 15),Z5716,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1410,Z7176,Z1410,Z1410⟩,(R Z2750 u118 118),Z3847⟩,⟨⟨(R Z588 u44 44),Z6172,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u98 Z1750 98),(R (R (R Z7472 u40 40) u104 104) u118 118),(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R Z3094 u44 44),Z4799⟩,⟨⟨(R u15 Z765 15),(R Z6727 u110 110),(R u15 Z765 15),(R u15 Z765 15)⟩,(R Z2214 u44 44),(R u127 Z3293 127),Z5144⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5300 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1273,Z7006,Z1273,Z1273⟩,(R u113 (R u98 Z2577 98) 113),Z3666⟩,⟨⟨Z354,Z5787,Z354,Z354⟩,⟨(R Z1469 u30 30),(R Z7225 u118 118),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u127 Z2849 127),Z3883⟩,⟨⟨(R u79 Z647 79),(R (R Z6266 u40 40) u104 104),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1828,(R (R Z7632 u118 118) u122 122),Z1828,Z1828⟩,(R u127 Z3153 127),Z4917⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6755,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u108 Z2285 108),Z3327,Z5188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5234 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),Z6820,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2363,Z3455⟩,⟨⟨(R u65 Z225 65),Z5523,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 Z1319 94),(R (R (R Z7075 u40 40) u74 74) u104 104),(R u94 Z1319 94),(R u94 Z1319 94)⟩,Z2655,Z3756⟩,⟨⟨(R u65 Z449 65),Z5956,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1539 94),(R (R Z7279 u105 105) u110 110),(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R u113 Z2953 113),(R (R Z4237 u20 20) u84 84)⟩,⟨⟨(R u15 Z727 15),(R (R Z6576 u40 40) u104 104),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1911,(R Z7794 u118 118),Z1911,Z1911⟩,(R u63 Z3247 63),Z5020⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z5260 u20 20) u84 84),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1153 u24 24),(R Z6884 u74 74),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R (R Z2476 u40 40) u44 44),Z3531⟩,⟨⟨Z277,Z5565,Z277,Z277⟩,⟨Z1390,(R (R (R (R Z7152 u40 40) u74 74) u104 104) u105 105),Z1390,Z1390⟩,(R Z2698 u84 84),Z3800⟩,⟨⟨(R u79 Z545 79),(R Z6100 u122 122),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1606,(R (R (R Z7382 u40 40) u104 104) u122 122),Z1606,Z1606⟩,(R u127 Z3051 127),Z4764⟩,⟨⟨(R u79 Z751 79),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2002 u40 40),(R (R (R (R Z7832 u40 40) u104 104) u118 118) u122 122),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3265 63),(R (R Z5067 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5279 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z6933,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,(R u113 Z2533 113),Z3615⟩,⟨⟨(R u15 Z320 15),Z5721,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1426,Z7189,Z1426,Z1426⟩,(R u22 Z2769 22),Z3858⟩,⟨⟨(R u108 Z601 108),Z6204,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z7486 u118 118),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R u108 Z3107 108),Z4818⟩,⟨⟨(R u79 Z785 79),(R Z6733 u74 74),(R u79 Z785 79),(R u79 Z785 79)⟩,(R u108 (R u106 Z2270 106) 108),(R u127 Z3297 127),Z5156⟩⟩,⟨⟨⟨Z178,(R (R Z5304 u20 20) u84 84),Z178,Z178⟩,⟨Z1285,(R (R (R Z7018 u40 40) u104 104) u110 110),Z1285,Z1285⟩,(R u49 Z2597 49),Z3680⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5809,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u94 Z1479 94),(R Z7234 u110 110),(R u94 Z1479 94),(R u94 Z1479 94)⟩,Z2860,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R u79 Z658 79),(R Z6292 u122 122),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u108 (R u98 Z1846 98) 108),(R (R (R Z7667 u40 40) u104 104) u105 105),(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,(R u127 Z3164 127),(R (R Z4925 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6760 u110 110),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2300,Z3357,(R (R Z5212 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5241 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1063,(R Z6854 u118 118),Z1063,Z1063⟩,(R Z2373 u42 42),Z3463⟩,⟨⟨(R u65 Z233 65),Z5533,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1343,(R Z7098 u74 74),Z1343,Z1343⟩,(R Z2669 u20 20),Z3761⟩,⟨⟨(R Z482 u42 42),Z6000,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R (R Z7289 u110 110) u122 122),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,Z2987,(R (R Z4246 u20 20) u84 84)⟩,⟨⟨(R u15 Z735 15),(R (R Z6603 u40 40) u104 104),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1922 u97 97),(R (R (R Z7801 u40 40) u104 104) u118 118),(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R u127 Z3251 127),Z5035⟩⟩,⟨⟨⟨Z88,(R (R Z5265 u20 20) u84 84),Z88,Z88⟩,⟨(R u88 Z1161 88),(R (R Z6899 u74 74) u118 118),(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R (R Z2504 u104 104) u110 110),Z3557⟩,⟨⟨Z288,Z5583,Z288,Z288⟩,⟨Z1395,(R (R (R (R Z7157 u40 40) u74 74) u104 104) u122 122),Z1395,Z1395⟩,(R u49 Z2707 49),Z3826⟩,⟨⟨(R u79 Z556 79),(R Z6136 u74 74),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z7427 u40 40) u104 104),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R u127 Z3063 127),(R (R Z4773 u20 20) u84 84)⟩,⟨⟨(R u79 Z755 79),(R (R Z6668 u105 105) u118 118),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2028 u104 104),(R (R Z7849 u110 110) u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3269 63),(R (R Z5071 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5283 u20 20) u84 84),Z141,Z141⟩,⟨Z1235,(R Z6942 u110 110),Z1235,Z1235⟩,(R u49 Z2542 49),Z3619⟩,⟨⟨(R u79 Z335 79),Z5756,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1436,(R Z7198 u110 110),Z1436,Z1436⟩,(R u63 Z2814 63),Z3866⟩,⟨⟨(R u108 Z611 108),(R Z6212 u105 105),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1797,(R Z7603 u118 118),Z1797,Z1797⟩,(R u108 Z3117 108),Z4825⟩,⟨⟨(R u79 Z789 79),(R (R (R Z6741 u40 40) u74 74) u104 104),(R u79 Z789 79),(R u79 Z789 79)⟩,(R u108 Z2276 108),Z3316,Z5164⟩⟩,⟨⟨⟨Z189,(R (R Z5308 u20 20) u84 84),Z189,Z189⟩,⟨Z1290,(R (R Z7032 u110 110) u118 118),Z1290,Z1290⟩,(R u113 Z2621 113),Z3701⟩,⟨⟨Z390,Z5813,Z390,Z390⟩,⟨(R u94 Z1483 94),(R Z7261 u110 110),(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R (R Z2884 u24 24) u40 40),(R (R Z4197 u20 20) u84 84)⟩,⟨⟨Z671,(R Z6348 u122 122),Z671,Z671⟩,⟨(R u108 (R u98 Z1858 98) 108),(R (R (R Z7672 u40 40) u104 104) u122 122),(R u108 (R u98 Z1858 98) 108),(R u108 (R u98 Z1858 98) 108)⟩,Z3177,(R (R Z4931 u20 20) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R (R Z6772 u40 40) u104 104),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,Z2341,Z3393,(R (R Z5220 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5226 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z940 u20 20),(R Z6789 u110 110),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2350,Z3413⟩,⟨⟨Z194,Z5419,Z194,Z194⟩,⟨Z1298,(R (R (R Z7046 u40 40) u74 74) u104 104),Z1298,Z1298⟩,(R u113 Z2633 113),Z3722⟩,⟨⟨Z406,Z5864,Z406,Z406⟩,⟨(R u94 Z1527 94),(R Z7268 u110 110),(R u94 Z1527 94),(R u94 Z1527 94)⟩,Z2912,(R (R Z4210 u20 20) u84 84)⟩,⟨⟨(R Z695 u30 30),Z6460,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1879,(R (R Z7684 u110 110) u122 122),Z1879,Z1879⟩,(R Z3200 u30 30),(R (R Z4936 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5247 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1082 22),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R u63 (R u15 Z2421 15) 63),Z3491⟩,⟨⟨(R u22 Z259 22),Z5553,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1370,(R (R Z7114 u74 74) u110 110),Z1370,Z1370⟩,Z2684,Z3769⟩,⟨⟨(R u15 Z518 15),Z6036,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7300 u40 40) u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z3018,(R (R Z4734 u20 20) u84 84)⟩,⟨⟨(R u79 Z744 79),(R (R (R Z6631 u40 40) u104 104) u105 105),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1934,(R (R (R (R Z7821 u40 40) u104 104) u105 105) u118 118),Z1934,Z1934⟩,(R u127 Z3256 127),Z5055⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5271 u20 20) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1181,(R (R Z6910 u40 40) u104 104),Z1181,Z1181⟩,(R u49 Z2524 49),Z3575⟩,⟨⟨(R Z298 u86 86),Z5699,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1404,(R (R Z7170 u74 74) u118 118),Z1404,Z1404⟩,(R u113 Z2743 113),Z3832⟩,⟨⟨Z576,(R (R Z6161 u74 74) u118 118),Z576,Z576⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7468 u40 40) u104 104) u105 105),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3082,(R (R Z4781 u20 20) u84 84)⟩,⟨⟨(R u15 Z762 15),Z6716,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2203,(R u63 Z3274 63),Z5111⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5291 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1260,(R (R Z6975 u40 40) u104 104),Z1260,Z1260⟩,(R u49 Z2550 49),Z3660⟩,⟨⟨(R u79 Z346 79),Z5782,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1446 u84 84),(R (R Z7220 u40 40) u104 104),(R Z1446 u84 84),(R Z1446 u84 84)⟩,(R u127 Z2840 127),Z3879⟩,⟨⟨(R u15 Z634 15),Z6244,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1815 u97 97),(R (R Z7621 u105 105) u118 118),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u63 Z3140 63),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R u79 Z794 79),Z6749,(R u79 Z794 79),(R u79 Z794 79)⟩,(R u108 (R u106 Z2282 106) 108),Z3324,Z5183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5231 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),(R (R Z6811 u40 40) u104 104),(R Z964 u84 84),(R Z964 u84 84)⟩,Z2357,Z3434⟩,⟨⟨(R u1 Z211 1),Z5480,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1308,(R (R (R Z7061 u40 40) u74 74) u104 104),Z1308,Z1308⟩,Z2645,Z3742⟩,⟨⟨(R u1 Z415 1),Z5872,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1533 94),(R (R Z7275 u40 40) u104 104),(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R u49 Z2929 49),(R (R Z4222 u20 20) u84 84)⟩,⟨⟨(R u94 Z711 94),(R Z6488 u118 118),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1899,(R (R (R Z7778 u40 40) u104 104) u110 110),Z1899,Z1899⟩,(R u63 Z3237 63),Z5008⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5256 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R Z6879 u110 110) u118 118),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,(R u127 (R u79 Z2447 79) 127),Z3498⟩,⟨⟨(R u22 Z267 22),Z5558,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1387,(R (R Z7144 u74 74) u122 122),Z1387,Z1387⟩,(R Z2695 u84 84),Z3793⟩,⟨⟨(R u79 Z539 79),(R (R Z6076 u40 40) u104 104),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7363 u40 40) u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z3045 127),Z4754⟩,⟨⟨(R u79 Z748 79),(R (R Z6643 u40 40) u104 104),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u98 Z1957 98),(R (R (R (R Z7829 u40 40) u104 104) u110 110) u122 122),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u127 Z3261 127),(R (R Z5063 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5275 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1228 88),(R Z6916 u122 122),(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u113 Z2529 113),Z3595⟩,⟨⟨(R u15 Z305 15),Z5717,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1413,Z7179,Z1413,Z1413⟩,(R u22 Z2757 22),Z3848⟩,⟨⟨(R Z590 u44 44),Z6176,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u106 (R u98 Z1752 98) 106),(R (R (R Z7473 u40 40) u104 104) u122 122),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,(R Z3096 u44 44),Z4813⟩,⟨⟨(R u15 Z766 15),Z6728,(R u15 Z766 15),(R u15 Z766 15)⟩,(R u108 Z2224 108),(R u127 Z3294 127),Z5148⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z5301 u20 20) u84 84),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1274,(R Z7007 u118 118),Z1274,Z1274⟩,Z2594,Z3668⟩,⟨⟨Z364,Z5792,Z364,Z364⟩,⟨(R Z1470 u30 30),Z7229,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u127 Z2852 127),Z3885⟩,⟨⟨(R u79 Z648 79),(R (R Z6268 u40 40) u104 104),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1839 u34 34) u40 40) u44 44),Z7657,(R (R (R Z1839 u34 34) u40 40) u44 44),(R (R (R Z1839 u34 34) u40 40) u44 44)⟩,(R u127 Z3154 127),Z4920⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6756,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u108 Z2288 108),Z3328,Z5189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5236 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R (R Z6822 u40 40) u104 104),Z969,Z969⟩,Z2364,Z3456⟩,⟨⟨(R u65 Z226 65),Z5527,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 Z1325 94),(R (R Z7078 u74 74) u110 110),(R u94 Z1325 94),(R u94 Z1325 94)⟩,Z2658,Z3758⟩,⟨⟨(R (R Z455 u74 74) u105 105),Z5968,(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,⟨(R u94 Z1542 94),(R (R Z7281 u105 105) u118 118),(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R u113 Z2956 113),(R (R Z4238 u20 20) u84 84)⟩,⟨⟨(R u15 Z728 15),(R Z6580 u105 105),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1918 u97 97),(R (R Z7796 u118 118) u122 122),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u127 Z3248 127),Z5025⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5262 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1156 88),(R Z6886 u74 74),(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R Z2477 u44 44),Z3536⟩,⟨⟨Z282,Z5577,Z282,Z282⟩,⟨Z1392,(R (R (R (R Z7154 u40 40) u74 74) u104 104) u110 110),Z1392,Z1392⟩,(R Z2699 u84 84),Z3810⟩,⟨⟨(R u79 Z550 79),(R Z6104 u74 74),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z7411,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,(R u127 Z3056 127),Z4767⟩,⟨⟨(R u79 Z752 79),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2024 u104 104),(R (R (R Z7839 u105 105) u110 110) u122 122),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3266 63),(R (R Z5068 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5280 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z6934,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,(R u113 Z2534 113),Z3616⟩,⟨⟨(R u79 Z328 79),Z5724,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1427,Z7193,Z1427,Z1427⟩,(R u22 Z2773 22),Z3860⟩,⟨⟨Z608,(R (R Z6206 u40 40) u104 104),Z608,Z608⟩,⟨Z1770,(R (R Z7571 u40 40) u104 104),Z1770,Z1770⟩,(R u108 Z3114 108),Z4820⟩,⟨⟨(R u79 Z786 79),(R Z6735 u74 74),(R u79 Z786 79),(R u79 Z786 79)⟩,(R u108 (R u106 Z2271 106) 108),(R u127 Z3298 127),Z5160⟩⟩,⟨⟨⟨Z182,(R (R Z5305 u20 20) u84 84),Z182,Z182⟩,⟨Z1286,(R (R Z7019 u40 40) u104 104),Z1286,Z1286⟩,(R u49 Z2598 49),Z3683⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5810,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u94 Z1480 94),(R Z7236 u118 118),(R u94 Z1480 94),(R u94 Z1480 94)⟩,(R Z2880 u40 40),Z4170⟩,⟨⟨(R u79 Z659 79),(R (R Z6322 u40 40) u104 104),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u98 Z1847 98),(R (R (R Z7669 u40 40) u104 104) u110 110),(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u127 Z3165 127),(R (R Z4926 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6761,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2303,Z3372,(R (R Z5213 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5243 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1070 u86 86),(R Z6861 u118 118),(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2401,Z3464⟩,⟨⟨(R u65 Z237 65),Z5542,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1356,(R (R (R Z7100 u40 40) u74 74) u104 104),Z1356,Z1356⟩,(R Z2670 u20 20),Z3762⟩,⟨⟨(R Z483 u42 42),(R (R Z6003 u40 40) u104 104),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z7290 u118 118),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,(R Z2988 u42 42),(R (R Z4250 u20 20) u84 84)⟩,⟨⟨(R u15 Z736 15),(R (R Z6604 u40 40) u104 104),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1923 u97 97),(R (R (R Z7802 u40 40) u104 104) u122 122),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u127 Z3252 127),Z5046⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5266 u20 20) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1162 88),Z6901,(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u49 Z2509 49),Z3559⟩,⟨⟨Z291,Z5585,Z291,Z291⟩,⟨Z1397,(R (R (R Z7161 u74 74) u105 105) u118 118),Z1397,Z1397⟩,(R u49 Z2713 49),Z3828⟩,⟨⟨(R u79 Z557 79),(R Z6140 u74 74),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z7454 u40 40) u104 104),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,Z3068,(R (R Z4774 u20 20) u84 84)⟩,⟨⟨(R u79 Z757 79),(R (R Z6672 u105 105) u122 122),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2095,(R (R (R Z7851 u110 110) u118 118) u122 122),Z2095,Z2095⟩,(R u63 Z3270 63),(R (R Z5072 u20 20) u84 84)⟩⟩,⟨⟨⟨Z148,(R (R Z5284 u20 20) u84 84),Z148,Z148⟩,⟨Z1236,Z6943,Z1236,Z1236⟩,(R u49 Z2543 49),Z3620⟩,⟨⟨(R u79 Z340 79),Z5757,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1441 u84 84),Z7199,(R Z1441 u84 84),(R Z1441 u84 84)⟩,(R u63 Z2815 63),Z3868⟩,⟨⟨(R Z612 u74 74),(R Z6220 u110 110),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1798,(R Z7604 u122 122),Z1798,Z1798⟩,(R Z3119 u122 122),Z4840⟩,⟨⟨(R u79 Z790 79),(R (R Z6744 u74 74) u110 110),(R u79 Z790 79),(R u79 Z790 79)⟩,(R u108 Z2277 108),Z3317,Z5171⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5309 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1291,(R Z7034 u118 118),Z1291,Z1291⟩,(R u113 Z2622 113),Z3703⟩,⟨⟨(R u88 Z391 88),Z5815,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1490,Z7262,Z1490,Z1490⟩,(R (R Z2885 u24 24) u40 40),(R (R Z4198 u20 20) u84 84)⟩,⟨⟨Z678,Z6416,Z678,Z678⟩,⟨(R u108 (R u98 Z1859 98) 108),(R (R Z7676 u105 105) u118 118),(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,Z3183,(R (R Z4932 u20 20) u84 84)⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z6780,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,(R (R Z2342 u105 105) u110 110),Z3395,(R (R Z5222 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19849 ok19849)
