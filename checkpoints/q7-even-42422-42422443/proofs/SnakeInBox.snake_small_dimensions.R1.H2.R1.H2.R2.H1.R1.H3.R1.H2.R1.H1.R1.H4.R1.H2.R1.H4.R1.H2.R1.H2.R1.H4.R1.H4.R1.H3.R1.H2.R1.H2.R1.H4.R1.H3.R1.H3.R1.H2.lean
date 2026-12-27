import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s23050 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620398407696) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 702645111196188696) (lf 1400995) (lf 1400995)) (node (lf 1089988771729391762) (lf 1004423674189283364) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130793) (lf 8117450188125295378468) (lf 16712130793) (lf 16712130793))) (node (node (lf 1188963496839159814) (lf 878304192388087836) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 130303739125901) (lf 981870487116922908) (lf 130303739125901) (lf 130303739125901)) (node (lf 8191345281055680184474) (lf 972885278027612228) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023663) (lf 120960775323736) (lf 2023663) (lf 2023663))) (node (node (lf 86321931657363) (lf 1135001672419401772) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953395353) (lf 9150422824656682041388) (lf 12953395353) (lf 12953395353)) (node (lf 16443613413) (lf 1098953083654209544) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 9002983996548232970314) (lf 3195173) (lf 3195173))) (node (node (lf 1286173) (lf 981902379597906006) (lf 1286173) (lf 1286173)) (node (lf 12027736550504384708614) (lf 1004379691844468744) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449731119) (lf 8117306064141126238228) (lf 7449731119) (lf 7449731119)) (lf 3490135))) (node (node (node (lf 1204363) (lf 107215269134352) (lf 1204363) (lf 1204363)) (node (lf 96218610196615) (lf 7084324427007554584600) (lf 96218610196615) (lf 96218610196615)) (node (lf 7852466245) (lf 1004423674591936554) (lf 7852466245) (lf 7852466245)) (node (lf 8255266875) (lf 882796790993616934) (lf 8255266875) (lf 8255266875))) (node (node (lf 11476787339) (lf 94569274826796) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 864786797241565230) (lf 131403384938639) (lf 131403384938639)) (node (lf 139103053766813) (lf 1062958370959122502) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657838145) (lf 891820483057057852) (lf 8657838145) (lf 8657838145))) (node (node (lf 5838921751) (lf 1135014320159031342) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078634) (lf 1135001672419770412) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16040911047) (lf 7748299120674179547148) (lf 16040911047) (lf 16040911047)) (lf 3506479)) (node (node (lf 720662262378037388) (lf 136350381572192) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1777801) (lf 1044909887320743944) (lf 1777801) (lf 1777801)) (node (lf 16443662515) (lf 127553281785876) (lf 16443662515) (lf 16443662515)) (lf 3309923))) (node (node (node (lf 9463472261) (lf 92369177567256) (lf 9463472261) (lf 9463472261)) (node (lf 15637749925) (lf 83569326800920) (lf 15637749925) (lf 15637749925)) (node (lf 8191327264458147414166) (lf 14966997074) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329235005) (lf 9003001993354556440618) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 11611119757) (lf 11275624544) (lf 11611119757) (lf 11611119757)) (node (lf 1466517) (lf 1135009371954053178) (lf 1466517) (lf 1466517)) (node (lf 876647) (lf 1099000918718709842) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 1098999263142838332) (lf 3178761) (lf 3178761))) (node (node (lf 10330573015638421438472) (lf 102265520767034) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 532543) (lf 8043645207327418089526) (lf 532543) (lf 532543)) (node (lf 1925227) (lf 9395732492) (lf 1925227) (lf 1925227)) (lf 3375425)) (node (node (lf 1319055) (lf 783712100156669968) (lf 1319055) (lf 1319055)) (node (lf 1810635) (lf 1004421473555382284) (lf 1810635) (lf 1810635)) (node (lf 16980582645) (lf 9002893894868871446548) (lf 16980582645) (lf 16980582645)) (lf 3506545))) (node (node (node (lf 9597689991) (lf 963877532842246168) (lf 9597689991) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 1134999475544096796) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564384921) (lf 882803389875388466) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609204256988) (lf 111063828348996) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 3422724115) (lf 819749701120606252) (lf 3422724115) (lf 3422724115)) (node (lf 16577388711) (lf 119858042634330) (lf 16577388711) (lf 16577388711)) (node (lf 1990851) (lf 6051198663690790535176) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 8707836088069808390212) (lf 3326229) (lf 3326229))) (node (node (lf 1946378251) (lf 105564055797824) (lf 1946378251) (lf 1946378251)) (node (lf 565315) (lf 1135012667536048192) (lf 565315) (lf 565315)) (node (lf 68727060930661) (lf 7453367388276404027404) (lf 68727060930661) (lf 68727060930661)) (lf 3293511)) (node (node (lf 4362346521) (lf 94564442800144) (lf 4362346521) (lf 4362346521)) (node (lf 15906414733) (lf 1062930883168428052) (lf 15906414733) (lf 15906414733)) (node (lf 16577880279) (lf 8117333094534983532580) (lf 16577880279) (lf 16577880279)) (lf 3506557)))) (node (node (node (node (lf 90119) (lf 11274575888) (lf 90119) (lf 90119)) (node (lf 1315106069726666786) (lf 783718704340123672) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 5973368901) (lf 12819152934) (lf 5973368901) (lf 5973368901)) (node (lf 16712114393) (lf 7969939285930133831716) (lf 16712114393) (lf 16712114393))) (node (node (lf 10268778629) (lf 963877533110681628) (lf 10268778629) (lf 10268778629)) (node (lf 1062944631225090188) (lf 9298275991627431346204) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510321755) (lf 1044942878508122180) (lf 6510321755) (lf 6510321755)) (node (lf 1958079) (lf 127558113624156) (lf 1958079) (lf 1958079))) (node (node (lf 10537345173) (lf 864786796906020910) (lf 10537345173) (lf 10537345173)) (node (lf 1531963) (lf 864785693971841068) (lf 1531963) (lf 1531963)) (node (lf 15369543845) (lf 8707745983091911983112) (lf 15369543845) (lf 15369543845)) (node (lf 3326245) (lf 8117540285406610391122) (lf 3326245) (lf 3326245))) (node (node (lf 51129237020685) (lf 117660831318102) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630405) (lf 12818907144) (lf 1630405) (lf 1630405)) (node (lf 62129856946281) (lf 93468420816916) (lf 62129856946281) (lf 62129856946281)) (lf 3318163))) (node (node (node (lf 1597587) (lf 119857706909712) (lf 1597587) (lf 1597587)) (node (lf 6715398561535624495238) (lf 9150359763266782461976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241689621) (lf 1564732) (lf 6241689621) (lf 6241689621)) (node (lf 16980599003) (lf 115460130095146) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944059559947) (lf 107214598897718) (lf 15944059559947) (lf 15944059559947)) (node (lf 1071961176664227982) (lf 1116988376374771758) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778331) (lf 972888576562495562) (lf 778331) (lf 778331)) (node (lf 141304157634752) (lf 990899676335603772) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 12282159251) (lf 107214598160438) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026797) (lf 864786792409727022) (lf 35738222026797) (lf 35738222026797)) (node (lf 15503777959) (lf 90169349013516) (lf 15503777959) (lf 15503777959)) (lf 3309875)) (node (node (lf 990878240020267148) (lf 136350381572208) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663051) (lf 1004392886252634124) (lf 1663051) (lf 1663051)) (node (lf 16846315699) (lf 7748434233061047418900) (lf 16846315699) (lf 16846315699)) (lf 3228009))) (node (node (node (lf 10000375941) (lf 774708756306296856) (lf 10000375941) (lf 10000375941)) (node (lf 32438747504683) (lf 83570400690200) (lf 32438747504683) (lf 32438747504683)) (node (lf 1777753) (lf 14967046232) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658288700) (lf 118759201898546) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3154255887) (lf 11275624560) (lf 3154255887) (lf 3154255887)) (node (lf 1351829) (lf 105564391342144) (lf 1351829) (lf 1351829)) (node (lf 1892581) (lf 1062972122102333528) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 8117459212916736180292) (lf 3326217) (lf 3326217))) (node (node (lf 14563877015) (lf 102265520914490) (lf 14563877015) (lf 14563877015)) (node (lf 1581247) (lf 102261024473146) (lf 1581247) (lf 1581247)) (node (lf 8255266891) (lf 127552744914956) (lf 8255266891) (lf 8255266891)) (lf 3506497)) (node (node (lf 1269903) (lf 94569274638352) (lf 1269903) (lf 1269903)) (node (lf 15906463941) (lf 738671709124853780) (lf 15906463941) (lf 15906463941)) (node (lf 2023543) (lf 8707809040083765051412) (lf 2023543) (lf 2023543)) (lf 3252619))) (node (node (node (lf 11208351879) (lf 89620399128600) (lf 11208351879) (lf 11208351879)) (node (lf 33538124898341) (lf 774704904257503260) (lf 33538124898341) (lf 33538124898341)) (node (lf 1794139) (lf 107758515421244) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 127556503011396) (lf 1007727) (lf 1007727))) (node (node (lf 12013723795) (lf 864785697394393132) (lf 12013723795) (lf 12013723795)) (node (lf 1499289) (lf 136350717116512) (lf 1499289) (lf 1499289)) (node (lf 7852597349) (lf 8707529810309797806088) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 9003002007648207601732) (lf 3375389) (lf 3375389))) (node (node (lf 6107127827) (lf 1116998271643877440) (lf 6107127827) (lf 6107127827)) (node (lf 1614019) (lf 119853210615886) (lf 1614019) (lf 1614019)) (node (lf 13429734148749317144620) (lf 8707745985290935238668) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3244363)) (node (node (lf 6510092321) (lf 95665028186128) (lf 6510092321) (lf 6510092321)) (node (lf 12322920488879339945998) (lf 14966620196) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577650871) (lf 108862657576996) (lf 16577650871) (lf 16577650871)) (lf 3408255)))) (node (node (node (node (lf 1138821) (lf 94568939094032) (lf 1138821) (lf 1138821)) (node (lf 11611218085) (lf 92369177919512) (lf 11611218085) (lf 11611218085)) (node (lf 7852499027) (lf 1004421475300212774) (lf 7852499027) (lf 7852499027)) (node (lf 9445854497302812360920) (lf 8707854084876131860516) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1138699) (lf 89620667564060) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 94569274916908) (lf 1433647) (lf 1433647)) (node (lf 6241869853) (lf 1062972120760156228) (lf 6241869853) (lf 6241869853)) (node (lf 8658067569) (lf 134155988795496) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237015) (lf 981880387217866798) (lf 1237015) (lf 1237015)) (node (lf 67624059232299) (lf 963864884700430380) (lf 67624059232299) (lf 67624059232299)) (node (lf 7047274567) (lf 9002956938666584981512) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 9003056058540317540434) (lf 3326247) (lf 3326247))) (node (node (lf 85837127537679366701088780) (lf 119859854442586) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630345) (lf 882780300131205128) (lf 1630345) (lf 1630345)) (node (lf 1990771) (lf 97866467393556) (lf 1990771) (lf 1990771)) (lf 3473761))) (node (node (node (lf 2483101701) (lf 10939662352) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 9150368770466037219352) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12544200349672228290580) (lf 13154115652) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 16846250203) (lf 129753781469226) (lf 16846250203) (lf 16846250203))) (node (node (lf 9887580933094851559428) (lf 105564391891008) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11289920813158002606098) (lf 100066833203254) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1827031) (lf 1044946171204460618) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 909835981346619452) (lf 3219847) (lf 3219847))) (node (node (lf 14429905047) (lf 107214598307894) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860077) (lf 95665028595758) (lf 68723570860077) (lf 68723570860077)) (node (lf 66528037642341) (lf 9002749775282748817420) (lf 66528037642341) (lf 66528037642341)) (lf 3506487)) (node (node (lf 778273) (lf 1135043458626453624) (lf 778273) (lf 778273)) (node (lf 12175328519692063694914) (lf 9396019212) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727597867123) (lf 972858889278554132) (lf 68727597867123) (lf 68727597867123)) (lf 3260781))) (node (node (node (lf 13221798021) (lf 819744752580083736) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 783718704608559132) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 66526963769431) (lf 15570821224) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304224719085) (lf 13556596796) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11745222791) (lf 136350717468792) (lf 11745222791) (lf 11745222791)) (node (lf 134152365310100) (lf 11275075662) (lf 134152365310100) (lf 134152365310100)) (node (lf 1876131) (lf 1099000919389798492) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 7969903274725300846660) (lf 3326221) (lf 3326221))) (node (node (lf 119307280490633) (lf 1116994973108994106) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581121) (lf 9298276008120105762874) (lf 1581121) (lf 1581121)) (node (lf 15906726059) (lf 7231925394598193938444) (lf 15906726059) (lf 15906726059)) (lf 3195205)) (node (node (lf 1564823) (lf 105564391079952) (lf 1564823) (lf 1564823)) (node (lf 1810629) (lf 882786897200971796) (lf 1810629) (lf 1810629)) (node (lf 8121147447) (lf 8560280123490093989908) (lf 8121147447) (lf 8121147447)) (lf 3506553))) (node (node (node (lf 13356032135) (lf 1135014318682636312) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723179) (lf 9150368772665060474908) (lf 59927477723179) (lf 59927477723179)) (node (lf 67626072694859) (lf 120952655151164) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105591) (lf 115462277578826) (lf 2105591) (lf 2105591))) (node (node (lf 14161436819) (lf 981891932693938220) (lf 14161436819) (lf 14161436819)) (node (lf 16711606441) (lf 1135043456814514296) (lf 16711606441) (lf 16711606441)) (node (lf 7315693637) (lf 107761266884616) (lf 7315693637) (lf 7315693637)) (node (lf 3522845) (lf 9002920943954426413126) (lf 3522845) (lf 3522845))) (node (node (lf 10537361547) (lf 117660831105102) (lf 10537361547) (lf 10537361547)) (node (lf 1613893) (lf 1117010363385905238) (lf 1613893) (lf 1613893)) (node (lf 16980484325) (lf 8707854071681992327180) (lf 16980484325) (lf 16980484325)) (lf 3457359)) (node (node (lf 105563922071704) (lf 105559559241744) (lf 105563922071704) (lf 105563922071704)) (node (lf 7718232147) (lf 1004410480049553444) (lf 7718232147) (lf 7718232147)) (node (lf 66528306077785) (lf 120957285662756) (lf 66528306077785) (lf 66528306077785)) (lf 107212852977692)))) (node (node (node (node (lf 1138823) (lf 107214597963792) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 92369178198040) (lf 1368103) (lf 1368103)) (node (lf 7852417045) (lf 14966669354) (lf 7852417045) (lf 7852417045)) (node (lf 8389615675) (lf 9003074047650059616292) (lf 8389615675) (lf 8389615675))) (node (node (lf 9597722763) (lf 1134992876326379548) (lf 9597722763) (lf 9597722763)) (node (lf 11142112669538808283150) (lf 94569275195436) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 68725987057693) (lf 1004421477447696454) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034785) (lf 8707746006181656166450) (lf 8658034785) (lf 8658034785))) (node (node (lf 5838675991) (lf 95668451278894) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 94565516967980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040927463) (lf 9003074032256896827400) (lf 16040927463) (lf 16040927463)) (node (lf 3309867) (lf 9003074076237361938520) (lf 3309867) (lf 3309867))) (node (node (lf 121506572230797) (lf 1135026963804553306) (lf 121506572230797) (lf 121506572230797)) (node (lf 15638143173) (lf 1004413776705437704) (lf 15638143173) (lf 15638143173)) (node (lf 7718199347) (lf 111060607123476) (lf 7718199347) (lf 7718199347)) (lf 3162467))) (node (node (node (lf 4630618117) (lf 138549404860432) (lf 4630618117) (lf 4630618117)) (node (lf 11342766217) (lf 9297996766251510611992) (lf 11342766217) (lf 11342766217)) (node (lf 103367511432038939215151174) (lf 14966898758) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727732084845) (lf 990885382684377130) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 95118293049483) (lf 117660831776854) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308986035) (lf 102265856311354) (lf 16308986035) (lf 16308986035)) (node (lf 12987084341976450695200) (lf 1004421478253002834) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293443) (lf 990910671452045372) (lf 3293443) (lf 3293443))) (node (node (lf 18143619751945) (lf 1135007172595253302) (lf 18143619751945) (lf 18143619751945)) (node (lf 68723839311901) (lf 1135002771931398190) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257833) (lf 765688906493804556) (lf 15638257833) (lf 15638257833)) (lf 3178813)) (node (node (lf 188431) (lf 864774695634010128) (lf 188431) (lf 188431)) (node (lf 99740291233317385788735498) (lf 1004410478438940684) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8389566565) (lf 7969876226739257507860) (lf 8389566565) (lf 8389566565)) (lf 3375473))) (node (node (node (lf 1543577607) (lf 864780748853870616) (lf 1543577607) (lf 1543577607)) (node (lf 129204361732267) (lf 92369446354972) (lf 129204361732267) (lf 129204361732267)) (node (lf 6510288921) (lf 15839518828) (lf 6510288921) (lf 6510288921)) (node (lf 1153060609606975724) (lf 15570108476) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1224996691971784716) (lf 138549740724348) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 65424633258007) (lf 117659019378774) (lf 65424633258007) (lf 65424633258007)) (node (lf 1892515) (lf 6051162634893771505672) (lf 1892515) (lf 1892515)) (node (lf 3522833) (lf 8117513256112264724548) (lf 3522833) (lf 3522833))) (node (node (lf 14563877001) (lf 107215269249088) (lf 14563877001) (lf 14563877001)) (node (lf 11806492703664705601568) (lf 105560633245760) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9224444023324234301610) (lf 1044912086343712780) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342661)) (node (node (lf 2214830097) (lf 136350717116432) (lf 2214830097) (lf 2214830097)) (node (lf 1810573) (lf 1004418175557320724) (lf 1810573) (lf 1810573)) (node (lf 7986667575) (lf 91270471270436) (lf 7986667575) (lf 7986667575)) (lf 3375485))) (node (node (node (lf 13745036271621) (lf 783715955829489692) (lf 13745036271621) (lf 13745036271621)) (node (lf 59926403915789) (lf 9150449837458353291292) (lf 59926403915789) (lf 59926403915789)) (node (lf 104576584825608357357961242) (lf 909834883244310596) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 118761349382226) (lf 2056439) (lf 2056439))) (node (node (lf 1677893651) (lf 107213927350316) (lf 1677893651) (lf 1677893651)) (node (lf 2040001) (lf 819749696624312364) (lf 2040001) (lf 2040001)) (node (lf 6778560549) (lf 129751499767816) (lf 6778560549) (lf 6778560549)) (node (lf 3473695) (lf 9003074066341757288518) (lf 3473695) (lf 3473695))) (node (node (lf 14698111123) (lf 10939662414) (lf 14698111123) (lf 14698111123)) (node (lf 56630687948871) (lf 136347495825504) (lf 56630687948871) (lf 56630687948871)) (node (lf 1957999) (lf 90169885884436) (lf 1957999) (lf 1957999)) (lf 3359063)) (node (node (lf 352291) (lf 756690509505986584) (lf 352291) (lf 352291)) (node (lf 102158438020456222074355730) (lf 1004418176631062564) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872496543863466164312) (lf 990882084149493796) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 117660831105059))))) (node (node (node (node (node (lf 90117) (lf 107212584452112) (lf 90117) (lf 90117)) (node (lf 1466531) (lf 9150287705672744402968) (lf 1466531) (lf 1466531)) (node (lf 1089990970752647314) (lf 1062939679261450276) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130777) (lf 8560172045895129923620) (lf 16712130777) (lf 16712130777))) (node (node (lf 1188963496839159812) (lf 864780749122306076) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 130303739076749) (lf 9298140883638609985564) (lf 130303739076749) (lf 130303739076749)) (node (lf 9224371956933029609626) (lf 1004421477313478724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023647) (lf 127557845188696) (lf 2023647) (lf 2023647))) (node (node (lf 10268876947) (lf 1135014320024813612) (lf 10268876947) (lf 10268876947)) (node (lf 16711688361) (lf 7896071249239915102252) (lf 16711688361) (lf 16711688361)) (node (lf 15906676933) (lf 7748515291257270468616) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 9003002010946742485066) (lf 3227941) (lf 3227941))) (node (node (lf 15944730714125) (lf 117658683703382) (lf 15944730714125) (lf 15944730714125)) (node (lf 15503909063) (lf 666607518017028104) (lf 15503909063) (lf 15503909063)) (node (lf 16040943791) (lf 8707601874500905631764) (lf 16040943791) (lf 16040943791)) (lf 3359067))) (node (node (node (lf 1335435) (lf 10939383824) (lf 1335435) (lf 1335435)) (node (lf 127005338443943) (lf 7895981166252251250712) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973254165) (lf 1062972119015325738) (lf 5973254165) (lf 5973254165)) (node (lf 8255135803) (lf 9002956955159259398182) (lf 8255135803) (lf 8255135803))) (node (node (lf 11476885643) (lf 107213927809068) (lf 11476885643) (lf 11476885643)) (node (lf 855780147877691534) (lf 981880387553411118) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16980353181) (lf 1099000917913403462) (lf 16980353181) (lf 16980353181)) (node (lf 17249050873) (lf 909834881834975292) (lf 17249050873) (lf 17249050873))) (node (node (lf 10268893331) (lf 878304194132918326) (lf 10268893331) (lf 10268893331)) (node (lf 1126004372998078618) (lf 9298276000423524368428) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040911015) (lf 7969660049559096819724) (lf 16040911015) (lf 16040911015)) (lf 3162419)) (node (node (lf 8117288054694580748428) (lf 136352529055840) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1908873) (lf 1062972116733624328) (lf 1908873) (lf 1908873)) (node (lf 16577880275) (lf 129752305074196) (lf 16577880275) (lf 16577880275)) (lf 3342691))) (node (node (node (lf 10000343173) (lf 92369177829400) (lf 10000343173) (lf 10000343173)) (node (lf 15637749897) (lf 1116976278525296664) (lf 15637749897) (lf 15637749897)) (node (lf 9076798002144061571222) (lf 14496235583) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68726792364093) (lf 11945869362) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 774704907278172292) (lf 11275075651) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 2007219) (lf 105564391194688) (lf 2007219) (lf 2007219)) (node (lf 942187) (lf 990910671653404760) (lf 942187) (lf 942187)) (node (lf 3211529) (lf 1099005860212703292) (lf 3211529) (lf 3211529))) (node (node (lf 84122774184073) (lf 107214866595898) (lf 84122774184073) (lf 84122774184073)) (node (lf 516155) (lf 864791190456238134) (lf 516155) (lf 516155)) (node (lf 8255283307) (lf 107761535320076) (lf 8255283307) (lf 8255283307)) (lf 3408193)) (node (node (lf 1564833) (lf 864776894657298448) (lf 1564833) (lf 1564833)) (node (lf 1941707) (lf 990868890211549196) (lf 1941707) (lf 1941707)) (node (lf 16712114405) (lf 8117477200926966628372) (lf 16712114405) (lf 16712114405)) (lf 3539313))) (node (node (node (lf 10134560903) (lf 981891931351760920) (lf 10134560903) (lf 10134560903)) (node (lf 8633913990596238000266) (lf 6862963500321660567580) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 136903762043033) (lf 1004410480989077554) (lf 136903762043033) (lf 136903762043033)) (node (lf 1056887) (lf 115461874925636) (lf 1056887) (lf 1056887))) (node (node (lf 5570207763) (lf 878301994438541356) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 1117012565630582874) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990819) (lf 81372987424776) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 9002983993249698086980) (lf 3375385) (lf 3375385))) (node (node (lf 3959660571) (lf 107215269396544) (lf 3959660571) (lf 3959660571)) (node (lf 581699) (lf 9298276011418640646208) (lf 581699) (lf 581699)) (node (lf 62129722662957) (lf 7969876222341210996748) (lf 62129722662957) (lf 62129722662957)) (lf 3342663)) (node (node (lf 6509830169) (lf 1116987273641295888) (lf 6509830169) (lf 6509830169)) (node (lf 1062970471896088716) (lf 1062972117538930708) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577880247) (lf 9002776810074652622884) (lf 16577880247) (lf 16577880247)) (lf 3539325)))) (node (node (node (node (lf 155659) (lf 11275624464) (lf 155659) (lf 155659)) (node (lf 10773348923200854310916) (lf 819747501359153176) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7852466259) (lf 14966636582) (lf 7852466259) (lf 7852466259)) (node (lf 17249018089) (lf 8117513238520078680100) (lf 17249018089) (lf 17249018089))) (node (node (lf 11342520453) (lf 981891931620196380) (lf 11342520453) (lf 11342520453)) (node (lf 129753983303820) (lf 783720904437121068) (lf 129753983303820) (lf 129753983303820)) (node (lf 68725987057755) (lf 1044942872669577284) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445859000902036996286) (lf 129757136912476) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10268876933) (lf 878307492130979886) (lf 10268876933) (lf 10268876933)) (node (lf 33539064487979) (lf 9150449846254446313516) (lf 33539064487979) (lf 33539064487979)) (node (lf 9003074085041038983332) (lf 9002893888271801679880) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211559) (lf 9002984000946279481426) (lf 3211559) (lf 3211559))) (node (node (lf 51131384569877) (lf 1117010366271782998) (lf 51131384569877) (lf 51131384569877)) (node (lf 13356277897) (lf 14966390792) (lf 13356277897) (lf 13356277897)) (node (lf 70926084186217) (lf 7231889370199221420052) (lf 70926084186217) (lf 70926084186217)) (lf 3375457))) (node (node (node (lf 7158066364012550996100) (lf 119859854393360) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 9297933715856727310360) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7852498965) (lf 778300) (lf 7852498965) (lf 7852498965)) (node (lf 16980598971) (lf 118758665027626) (lf 16980598971) (lf 16980598971))) (node (node (lf 15944059559941) (lf 102265857007674) (lf 15944059559941) (lf 15944059559941)) (node (lf 8781505959233624260750) (lf 1135002774884286510) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 778327) (lf 1004421477716131914) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 1044942872669356092) (lf 3162371) (lf 3162371))) (node (node (lf 14429642899) (lf 963877534855512118) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026781) (lf 9150449847353957941294) (lf 35738222026781) (lf 35738222026781)) (node (lf 9076870068535266164902) (lf 738667308729532428) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326259)) (node (node (lf 990879889489035404) (lf 136352529055856) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 58829979639883) (lf 1004393985764278284) (lf 58829979639883) (lf 58829979639883)) (node (lf 16309182643) (lf 8117369114535909539860) (lf 16309182643) (lf 16309182643)) (lf 3309929))) (node (node (node (lf 11074117765) (lf 774702703288090648) (lf 11074117765) (lf 11074117765)) (node (lf 25841543503883) (lf 1116976278525444120) (lf 25841543503883) (lf 25841543503883)) (node (lf 6510288983) (lf 14765514844) (lf 6510288983) (lf 6510288983)) (node (lf 114852675792889672121417788) (lf 120958225186866) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5301739535) (lf 11275206723) (lf 5301739535) (lf 5301739535)) (node (lf 2007205) (lf 105564391473216) (lf 2007205) (lf 2007205)) (node (lf 1925349) (lf 1099000919121363032) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 8707755023276515573828) (lf 3178765) (lf 3178765))) (node (node (lf 88520954912905) (lf 107214866743354) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564859) (lf 981886979791339578) (lf 1564859) (lf 1564859)) (node (lf 7181262891) (lf 129751768203276) (lf 7181262891) (lf 7181262891)) (lf 3522881)) (node (node (lf 1564827) (lf 95668786282512) (lf 1564827) (lf 1564827)) (node (lf 13624713357) (lf 12819005460) (lf 13624713357) (lf 13624713357)) (node (lf 8121147507) (lf 9002956945263654748180) (lf 8121147507) (lf 8121147507)) (lf 3375481))) (node (node (node (lf 13355835527) (lf 107212585173016) (lf 13355835527) (lf 13355835527)) (node (lf 24741897609229) (lf 774704905331245084) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133398278219) (lf 122608700391484) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007711) (lf 129755526299716) (lf 1007711) (lf 1007711))) (node (node (lf 14161207443) (lf 878307491996762156) (lf 14161207443) (lf 14161207443)) (node (lf 2039991) (lf 138549740404832) (lf 2039991) (lf 2039991)) (node (lf 7047258181) (lf 90169080578056) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 8707908145663846449220) (lf 3391773) (lf 3391773))) (node (node (lf 3959644171) (lf 1116999922857476160) (lf 3959644171) (lf 3959644171)) (node (lf 1630403) (lf 1135026961187029070) (lf 1630403) (lf 1630403)) (node (lf 13429788191944845590572) (lf 8117540246923703418892) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3293515)) (node (node (lf 10805813401) (lf 1116988373152940048) (lf 10805813401) (lf 10805813401)) (node (lf 12322920488879339913230) (lf 1004400584444756004) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2039929) (lf 111061680865316) (lf 2039929) (lf 2039929)) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 95668450738192) (lf 1204357) (lf 1204357)) (node (lf 15369314469) (lf 963862689435271192) (lf 15369314469) (lf 15369314469)) (node (lf 6241804309) (lf 1004423674323501094) (lf 6241804309) (lf 6241804309)) (node (lf 2056315) (lf 9003001990056021557284) (lf 2056315) (lf 2056315))) (node (node (lf 2885787659) (lf 107212853608476) (lf 2885787659) (lf 2885787659)) (node (lf 25841409253391) (lf 963864889532268588) (lf 25841409253391) (lf 25841409253391)) (node (lf 68725718605853) (lf 1099000917779185732) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067553) (lf 134156257230956) (lf 8658067553) (lf 8658067553))) (node (node (lf 1677910035) (lf 981891932828155950) (lf 1677910035) (lf 1677910035)) (node (lf 67624059232283) (lf 9150548925446248644652) (lf 67624059232283) (lf 67624059232283)) (node (lf 7047274535) (lf 9002983960264349253640) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 8707854113463434182744) (lf 3162411) (lf 3162411))) (node (node (lf 85837127663781805736280084) (lf 119857707090010) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1777861) (lf 1004410478170505224) (lf 1777861) (lf 1777861)) (node (lf 7852679251) (lf 9932603412) (lf 7852679251) (lf 7852679251)) (lf 3490145))) (node (node (node (lf 4630585349) (lf 13087146000) (lf 4630585349) (lf 4630585349)) (node (lf 11342766245) (lf 7084387477402337886232) (lf 11342766245) (lf 11342766245)) (node (lf 12544308438262711205908) (lf 14966882372) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 16846250171) (lf 7231925411090868355114) (lf 16846250171) (lf 16846250171))) (node (node (lf 9887652997286160605194) (lf 105564391104576) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11289920815357025861650) (lf 100066833334326) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12987084341976450695256) (lf 1062960569982378058) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3227907) (lf 990900775847247932) (lf 3227907) (lf 3227907))) (node (node (lf 1253401) (lf 100066497790006) (lf 1253401) (lf 1253401)) (node (lf 68723570860061) (lf 1116988373153349678) (lf 68723570860061) (lf 68723570860061)) (node (lf 1621357445551800420) (lf 747674507984289804) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3359035)) (node (node (lf 221207) (lf 702645106632753168) (lf 221207) (lf 221207)) (node (lf 12175256455500754599946) (lf 14966423564) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8389566579) (lf 1098959680723976212) (lf 8389566579) (lf 8389566579)) (lf 3309933))) (node (node (node (lf 7231862348606289805445) (lf 878301993096364056) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884532266470469812234) (lf 819747501627588636) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53332287348761) (lf 15570108511) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224719069) (lf 14093533244) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 95667109314694) (lf 136350717116483) (lf 95667109314694) (lf 95667109314694)) (node (lf 1499191) (lf 11275206734) (lf 1499191) (lf 1499191)) (node (lf 1925351) (lf 1062977062656868447) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 8117477227315245695044) (lf 3375377) (lf 3375377))) (node (node (lf 14563877013) (lf 1116999922454822970) (lf 14563877013) (lf 14563877013)) (node (lf 1441187619047702560) (lf 1116998268757852224) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 16040943787) (lf 882782497342455820) (lf 16040943787) (lf 16040943787)) (lf 3227973)) (node (node (lf 8191210140627507527822) (lf 119858042454032) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1941701) (lf 1004410478975811604) (lf 1941701) (lf 1941701)) (node (lf 7986896983) (lf 9003001981259928535060) (lf 7986896983) (lf 7986896983)) (lf 3539321))) (node (node (node (lf 7305658333200028598407) (lf 92369916755996) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403964941) (lf 837755299040804892) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033349713947) (lf 122610311200828) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105583) (lf 118760812511306) (lf 2105583) (lf 2105583))) (node (node (lf 7748434236364146507923) (lf 94568939520044) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711606425) (lf 7084333445201925619756) (lf 16711606425) (lf 16711606425)) (node (lf 7315693605) (lf 111059801817096) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 8117513257211776352326) (lf 3359007) (lf 3359007))) (node (node (lf 12550643867) (lf 119859854393422) (lf 12550643867) (lf 12550643867)) (node (lf 1459221259480481796) (lf 1135024762163822678) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906676909) (lf 9003001976861882023948) (lf 15906676909) (lf 15906676909)) (lf 3490127)) (node (node (lf 1335331) (lf 1116998268757737488) (lf 1335331) (lf 1335331)) (node (lf 5839151123) (lf 891802892548751396) (lf 5839151123) (lf 5839151123)) (node (lf 113643749955258445950943320) (lf 127554355527716) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 11275624515)))) (node (node (node (node (lf 1204359) (lf 102265520603152) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 1116985076766146584) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6241853509) (lf 882798991828877354) (lf 6241853509) (lf 6241853509)) (node (lf 8255332443) (lf 11140562982) (lf 8255332443) (lf 8255332443))) (node (node (lf 10403029131) (lf 1135014318951071772) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567594852366) (lf 1116987276863143980) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8389369885) (lf 990900776048754758) (lf 8389369885) (lf 8389369885)) (node (lf 8658034753) (lf 9002893911361545863218) (lf 8658034753) (lf 8658034753))) (node (node (lf 3691175955) (lf 107214061568046) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550600218) (lf 1116987273641721900) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577798375) (lf 81373255860236) (lf 16577798375) (lf 16577798375)) (node (lf 3326251) (lf 9003056064037875679324) (lf 3326251) (lf 3326251))) (node (node (lf 88521223348365) (lf 1135026965952036954) (lf 88521223348365) (lf 88521223348365)) (node (lf 14564237449) (lf 1004418174752014344) (lf 14564237449) (lf 14564237449)) (node (lf 16577896691) (lf 115458653700116) (lf 16577896691) (lf 16577896691)) (lf 3195235))) (node (node (node (lf 2483200005) (lf 138551552344080) (lf 2483200005) (lf 2483200005)) (node (lf 15637749927) (lf 864774697781821464) (lf 15637749927) (lf 15637749927)) (node (lf 103367511432038939215151126) (lf 13557555274) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727732019261) (lf 9002893906963499352106) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10537246859) (lf 119858043052122) (lf 10537246859) (lf 10537246859)) (node (lf 133603213598867) (lf 102265856458810) (lf 133603213598867) (lf 133603213598867)) (node (lf 12987084341976450662432) (lf 1004423677276291154) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3318163) (lf 1098997064119550012) (lf 3318163) (lf 3318163))) (node (node (lf 48929945329673) (lf 1135014320695902262) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723570745373) (lf 9298276001523035996206) (lf 68723570745373) (lf 68723570745373)) (node (lf 16712016101) (lf 7231889365801174908940) (lf 16712016101) (lf 16712016101)) (lf 3244349)) (node (node (lf 86441664369572614215221262) (lf 83569326358544) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15772377291) (lf 1004411577950584844) (lf 15772377291) (lf 15772377291)) (node (lf 13724936103172250681444) (lf 8117450179329202356244) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3441009))) (node (node (node (lf 2617319431) (lf 878307490654584856) (lf 2617319431) (lf 2617319431)) (node (lf 129205167055019) (lf 92369446502428) (lf 129205167055019) (lf 129205167055019)) (node (lf 8120901657) (lf 16376127604) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606975708) (lf 15838576700) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1224996691971784712) (lf 138549740404803) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11437512784544503578646) (lf 1117010366607327318) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1990891) (lf 76974940848136) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 8560235113882099269700) (lf 3178773) (lf 3178773))) (node (node (lf 7969714099905612644488) (lf 963875884313002048) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1441222253865320480) (lf 1116998268757999680) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1941613) (lf 1062926485121630220) (lf 1941613) (lf 1941613)) (lf 3162439)) (node (node (lf 4362346525) (lf 138549740404752) (lf 4362346525) (lf 4362346525)) (node (lf 1941645) (lf 972858889748545556) (lf 1941645) (lf 1941645)) (node (lf 16712130803) (lf 93469494558756) (lf 16712130803) (lf 16712130803)) (lf 3391869))) (node (node (node (lf 9739988966106397196292) (lf 878297595318222876) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59927477723149) (lf 9298023790048298139676) (lf 59927477723149) (lf 59927477723149)) (node (lf 104576584825608357357895706) (lf 1004413780731969604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056431) (lf 120960372670546) (lf 2056431) (lf 2056431))) (node (node (lf 15944596496389) (lf 1116987276527599660) (lf 15944596496389) (lf 15944596496389)) (node (lf 1384601) (lf 9297978762848117375020) (lf 1384601) (lf 1384601)) (node (lf 15906709733) (lf 134149546344456) (lf 15906709733) (lf 15906709733)) (node (lf 3490079) (lf 8117513259410799607882) (lf 3490079) (lf 3490079))) (node (node (lf 12550627467) (lf 13087146062) (lf 12550627467) (lf 12550627467)) (node (lf 12027736550504854511682) (lf 138546787516512) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584211023) (lf 7231862348601457147924) (lf 7584211023) (lf 7584211023)) (lf 3408215)) (node (node (lf 417827) (lf 6346382606463792283672) (lf 417827) (lf 417827)) (node (lf 133605092909203) (lf 972867685841567780) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710259417176) (lf 7305793448880598712356) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 119859854393379))))) (node (node (node (node (node (lf 155653) (lf 89620666875920) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 9297861658262689251352) (lf 1351717) (lf 1351717)) (node (lf 8929206034056095482002) (lf 1062972118612672548) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018101) (lf 8707745998485074772004) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268778631) (lf 878307490923020316) (lf 10268778631) (lf 10268778631)) (node (lf 95119165653132) (lf 1134992876326617116) (lf 95119165653132) (lf 95119165653132)) (node (lf 9224371956382669815962) (lf 990899676537126980) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 129756868477016) (lf 2023615) (lf 2023615))) (node (node (lf 10537312403) (lf 878301994572759086) (lf 10537312403) (lf 10537312403)) (node (lf 16711688345) (lf 8043645201829859950636) (lf 16711688345) (lf 16711688345)) (node (lf 15906676901) (lf 8117450172732132589576) (lf 15906676901) (lf 15906676901)) (node (lf 3260709) (lf 9003056054142271029322) (lf 3260709) (lf 3260709))) (node (node (lf 33537051025421) (lf 117660831187030) (lf 33537051025421) (lf 33537051025421)) (node (lf 14430036103) (lf 860277697908342792) (lf 14430036103) (lf 14430036103)) (node (lf 16040911023) (lf 9002749779680795328532) (lf 16040911023) (lf 16040911023)) (lf 3391835))) (node (node (node (lf 1597579) (lf 13086867472) (lf 1597579) (lf 1597579)) (node (lf 127004935774343) (lf 774702705234247704) (lf 127004935774343) (lf 127004935774343)) (node (lf 7852466197) (lf 12819251250) (lf 7852466197) (lf 7852466197)) (node (lf 16980599027) (lf 11408998442) (lf 16980599027) (lf 16980599027))) (node (node (lf 13624500363) (lf 95668787241006) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260774) (lf 95668786692142) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138553297944732) (lf 945866978798223434) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050817) (lf 945863679390810172) (lf 17249050817) (lf 17249050817))) (node (node (lf 10268893319) (lf 864791194952532022) (lf 10268893319) (lf 10268893319)) (node (lf 1126004372998013082) (lf 7084369475098456277038) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16577781959) (lf 8559955859918876213260) (lf 16577781959) (lf 16577781959)) (lf 3227955)) (node (node (lf 990879889489084564) (lf 138549404860512) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15638143113) (lf 1099000913752653832) (lf 15638143113) (lf 15638143113)) (node (lf 16577880243) (lf 134150351650836) (lf 16577880243) (lf 16577880243)) (lf 3178857))) (node (node (node (lf 11074084997) (lf 107213659242520) (lf 11074084997) (lf 11074084997)) (node (lf 1044928033423917192) (lf 963853889584152600) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 9076798002144061472918) (lf 14497079384) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658419804) (lf 107764085456946) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1171471) (lf 13087604832) (lf 1171471) (lf 1171471)) (node (lf 12013838485) (lf 963875884648546368) (lf 12013838485) (lf 12013838485)) (node (lf 942115) (lf 1004423677678944344) (lf 942115) (lf 942115)) (node (lf 3227913) (lf 7453376426261984362564) (lf 3227913) (lf 3227913))) (node (node (lf 119307280507029) (lf 963877535123947578) (lf 119307280507029) (lf 119307280507029)) (node (lf 516151) (lf 864793389479493690) (lf 516151) (lf 516151)) (node (lf 7315742795) (lf 118756651761676) (lf 7315742795) (lf 7315742795)) (lf 3440961)) (node (node (lf 1826977) (lf 85768349646864) (lf 1826977) (lf 1826977)) (node (lf 1663117) (lf 1004423672578670604) (lf 1663117) (lf 1663117)) (node (lf 16980549861) (lf 7969939277134040809492) (lf 16980549861) (lf 16980549861)) (lf 3178869))) (node (node (node (lf 11208302727) (lf 89620398997528) (lf 11208302727) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 7084324429206577840156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16711884953) (lf 1004421476105519154) (lf 16711884953) (lf 16711884953)) (node (lf 1056863) (lf 118760409858116) (lf 1056863) (lf 1056863))) (node (node (lf 5570453523) (lf 837764099630121004) (lf 5570453523) (lf 5570453523)) (node (lf 1581239) (lf 1135026964140097626) (lf 1581239) (lf 1581239)) (node (lf 8929278100447367282850) (lf 7231790284410349322248) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 8560280149878373056580) (lf 3424537) (lf 3424537))) (node (node (lf 6107144219) (lf 105564055928896) (lf 6107144219) (lf 6107144219)) (node (lf 614467) (lf 981902372551442510) (lf 614467) (lf 614467)) (node (lf 68727060930605) (lf 8117450174931155845132) (lf 68727060930605) (lf 68727060930605)) (lf 3162443)) (node (node (lf 4362346513) (lf 819750793317302288) (lf 4362346513) (lf 4362346513)) (node (lf 61028197556295) (lf 1099000914557960212) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577781975) (lf 11006345252) (lf 16577781975) (lf 16577781975)) (lf 3359103)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11274838032) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 837761899868667928) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5973368853) (lf 1004410480183771174) (lf 5973368853) (lf 5973368853)) (node (lf 17249018073) (lf 9002956954059747770404) (lf 17249018073) (lf 17249018073))) (node (node (lf 11342651529) (lf 89620667432988) (lf 11342651529) (lf 11342651529)) (node (lf 1062944631225090188) (lf 819749701456150572) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332555816989) (lf 1062957271447273535) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105473) (lf 134155183489116) (lf 2105473) (lf 2105473))) (node (node (lf 10537312389) (lf 107214061289518) (lf 10537312389) (lf 10537312389)) (node (lf 33539064487963) (lf 9298023798844391161900) (lf 33539064487963) (lf 33539064487963)) (node (lf 7449944167) (lf 9002920909869565952008) (lf 7449944167) (lf 7449944167)) (node (lf 3227943) (lf 8560280157574954451026) (lf 3227943) (lf 3227943))) (node (node (lf 51131384569869) (lf 1117010368419266646) (lf 51131384569869) (lf 51131384569869)) (node (lf 1777863) (lf 1004400582565707784) (lf 1777863) (lf 1777863)) (node (lf 1657395039200723052) (lf 8117333085738890510356) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3408225))) (node (node (node (lf 872488965) (lf 10939531280) (lf 872488965) (lf 872488965)) (node (lf 8486285992611741450374) (lf 7084333434206809341976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7852302357) (lf 1826876) (lf 7852302357) (lf 7852302357)) (node (lf 16846315739) (lf 120957688315946) (lf 16846315739) (lf 16846315739))) (node (node (lf 24740152582149) (lf 107214867333178) (lf 24740152582149) (lf 24740152582149)) (node (lf 1466419) (lf 837769597523804214) (lf 1466419) (lf 1466419)) (node (lf 778319) (lf 990902975072010314) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 1062957271447273532) (lf 3187075) (lf 3187075))) (node (node (lf 12282159239) (lf 981891933365026870) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311931) (lf 9298023799943902789678) (lf 68723839311931) (lf 68723839311931)) (node (lf 1908841) (lf 7231862344203410636812) (lf 1908841) (lf 1908841)) (lf 3359031)) (node (node (lf 270363) (lf 138549404860528) (lf 270363) (lf 270363)) (node (lf 50033081278475) (lf 860280996711710732) (lf 50033081278475) (lf 50033081278475)) (node (lf 9224480056519836713138) (lf 9002812830075578630164) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3178861))) (node (node (node (lf 13221601413) (lf 878296495538143256) (lf 13221601413) (lf 13221601413)) (node (lf 58827026571307) (lf 1116976278525575192) (lf 58827026571307) (lf 58827026571307)) (node (lf 8120901719) (lf 14764728412) (lf 8120901719) (lf 8120901719)) (node (lf 139105067245805) (lf 134152364916786) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5301985295) (lf 13087604848) (lf 5301985295) (lf 5301985295)) (node (lf 2007189) (lf 1116998271979421760) (lf 2007189) (lf 2007189)) (node (lf 1990885) (lf 1062970465587028060) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 9002902928456405270596) (lf 3244301) (lf 3244301))) (node (node (lf 119307817394325) (lf 102265521045562) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564855) (lf 1116994970223116346) (lf 1564855) (lf 1564855)) (node (lf 16040960235) (lf 134149814779916) (lf 16040960235) (lf 16040960235)) (lf 3547567)) (node (node (lf 1826971) (lf 100066832859152) (lf 1826971) (lf 1826971)) (node (lf 14832722061) (lf 9932890132) (lf 14832722061) (lf 14832722061)) (node (lf 8121147495) (lf 8117540251321749930004) (lf 8121147495) (lf 8121147495)) (lf 3424633))) (node (node (node (lf 11208417415) (lf 1116982327987077144) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964965) (lf 9150359765465805717532) (lf 59926403964965) (lf 59926403964965)) (node (lf 67626206978123) (lf 122609640030268) (lf 67626206978123) (lf 67626206978123)) (node (lf 115457138689183988937637950) (lf 134153572876356) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12013756563) (lf 94568939372588) (lf 12013756563) (lf 12013756563)) (node (lf 12953510057) (lf 136350717116528) (lf 12953510057) (lf 12953510057)) (node (lf 7047258149) (lf 7231862342004387381256) (lf 7047258149) (lf 7047258149)) (node (lf 3473693) (lf 9003056050843736145988) (lf 3473693) (lf 3473693))) (node (node (lf 6107389979) (lf 1135012670153392192) (lf 6107389979) (lf 6107389979)) (node (lf 1663171) (lf 136347495694414) (lf 1663171) (lf 1663171)) (node (lf 16980484331) (lf 9002983962463372509196) (lf 16980484331) (lf 16980484331)) (lf 3342667)) (node (node (lf 12953329821) (lf 1135002771930857488) (lf 12953329821) (lf 12953329821)) (node (lf 1728595) (lf 882810541331480612) (lf 1728595) (lf 1728595)) (node (lf 66528440295513) (lf 115459727441956) (lf 66528440295513) (lf 66528440295513)) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 107214061027344) (lf 1335429) (lf 1335429)) (node (lf 15369347237) (lf 981877087944785944) (lf 15369347237) (lf 15369347237)) (node (lf 7852417093) (lf 1099000915765919782) (lf 7852417093) (lf 7852417093)) (node (lf 8389615731) (lf 8707908128071660404772) (lf 8389615731) (lf 8389615731))) (node (node (lf 5033271307) (lf 1116999920441557020) (lf 5033271307) (lf 5033271307)) (node (lf 61026049810471) (lf 981879288041783340) (lf 61026049810471) (lf 61026049810471)) (node (lf 8389402717) (lf 909835982755938374) (lf 8389402717) (lf 8389402717)) (node (lf 8658067521) (lf 882803388063383602) (lf 8658067521) (lf 8658067521))) (node (node (lf 1677910023) (lf 95668451147822) (lf 1677910023) (lf 1677910023)) (node (lf 32439015923739) (lf 981879283209945132) (lf 32439015923739) (lf 32439015923739)) (node (lf 7986798631) (lf 9003001974662858768392) (lf 7986798631) (lf 7986798631)) (node (lf 3195179) (lf 9003002018643323879512) (lf 3195179) (lf 3195179))) (node (node (lf 85837127663781805736280076) (lf 119859854573658) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1908933) (lf 891787499385962504) (lf 1908933) (lf 1908933)) (node (lf 7852679219) (lf 107762072190996) (lf 7852679219) (lf 7852679219)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 136350381572112) (lf 1409392645) (lf 1409392645)) (node (lf 92919941079177) (lf 837753100017549336) (lf 92919941079177) (lf 92919941079177)) (node (lf 1761367) (lf 13289119814) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 7748434245155675324458) (lf 16846119099) (lf 16846119099))) (node (node (lf 9887652997285959254020) (lf 107215269986368) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12550856883) (lf 1116992774421282870) (lf 12550856883) (lf 12550856883)) (node (lf 12986944728738600517664) (lf 1062972121162809418) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260675) (lf 990907372917112892) (lf 3260675) (lf 3260675))) (node (node (lf 13745439023113) (lf 107214598438966) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738221912093) (lf 1135002771931267118) (lf 35738221912093) (lf 35738221912093)) (node (lf 1621361843598311524) (lf 7231871351402665394188) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3506491)) (node (node (lf 221199) (lf 92369177477136) (lf 221199) (lf 221199)) (node (lf 12175328513094792527882) (lf 882810539720867852) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8389599349) (lf 7453367392674450538516) (lf 8389599349) (lf 8389599349)) (lf 3342701))) (node (node (node (lf 1105927) (lf 837759151089598488) (lf 1105927) (lf 1105927)) (node (lf 102816082665643) (lf 837761900137103388) (lf 102816082665643) (lf 102816082665643)) (node (lf 66526426882073) (lf 15571083368) (lf 66526426882073) (lf 66526426882073)) (node (lf 139104664527069) (lf 14496235580) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 9346855575561) (lf 136352529449080) (lf 9346855575561) (lf 9346855575561)) (node (lf 30239992635415) (lf 136350717116494) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990887) (lf 1099005865245966440) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 8707773037675025088580) (lf 3457297) (lf 3457297))) (node (node (lf 10805780617) (lf 1135009371618508858) (lf 10805780617) (lf 10805780617)) (node (lf 1441222253865320508) (lf 9150566950839874437184) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 16846250155) (lf 972854491232043020) (lf 16846250155) (lf 16846250155)) (lf 3260741)) (node (node (lf 1318945) (lf 11275075600) (lf 1318945) (lf 1318945)) (node (lf 1613965) (lf 891794096455729172) (lf 1613965) (lf 1613965)) (node (lf 7986896951) (lf 9003056024455457079316) (lf 7986896951) (lf 7986896951)) (lf 3187075))) (node (node (node (lf 1122313) (lf 107213659275292) (lf 1122313) (lf 1122313)) (node (lf 33538124849165) (lf 9150422815860589019164) (lf 33538124849165) (lf 33538124849165)) (node (lf 67626072629275) (lf 891820484734795844) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105567) (lf 129755928952906) (lf 2105567) (lf 2105567))) (node (node (lf 1220629) (lf 107213927219244) (lf 1220629) (lf 1220629)) (node (lf 1581225) (lf 783720899605282860) (lf 1581225) (lf 1581225)) (node (lf 7852564549) (lf 118756383326216) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 9002956972751445442630) (lf 3408159) (lf 3408159))) (node (node (lf 14698127515) (lf 10939531342) (lf 14698127515) (lf 14698127515)) (node (lf 1876165) (lf 1135026961187078234) (lf 1876165) (lf 1876165)) (node (lf 16980484269) (lf 9003056020057410568204) (lf 16980484269) (lf 16980484269)) (lf 3227987)) (node (node (lf 303139) (lf 6443089936) (lf 303139) (lf 303139)) (node (lf 7718264915) (lf 909817291058266148) (lf 7718264915) (lf 7718264915)) (node (lf 13872528070710259515496) (lf 129753378816036) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 107214866432035)))) (node (node (node (node (lf 1335431) (lf 107214866432016) (lf 1335431) (lf 1335431)) (node (lf 10847144912192639614982) (lf 1134999475275661336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7852499033) (lf 1004410480452206634) (lf 7852499033) (lf 7852499033)) (node (lf 8255332411) (lf 107763280150566) (lf 8255332411) (lf 8255332411))) (node (node (lf 11476770955) (lf 94569274638371) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 1135001675372658732) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16980353243) (lf 1004423676470984774) (lf 16980353243) (lf 16980353243)) (node (lf 8657969249) (lf 9002956961756329164850) (lf 8657969249) (lf 8657969249))) (node (node (lf 5838659603) (lf 1116999921649516590) (lf 5838659603) (lf 5838659603)) (node (lf 102816351084699) (lf 1135001672419639340) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638257863) (lf 6567707499954620760076) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 9003074078436385194076) (lf 3359023) (lf 3359023))) (node (node (lf 121506840682637) (lf 10939662432) (lf 121506840682637) (lf 121506840682637)) (node (lf 15637979273) (lf 972852292678778888) (lf 15637979273) (lf 15637979273)) (node (lf 16846332147) (lf 118757188632596) (lf 16846332147) (lf 16846332147)) (lf 3228003))) (node (node (node (lf 4630683653) (lf 702645109250031640) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402121) (lf 9150449835259330035736) (lf 128104447402121) (lf 128104447402121)) (node (lf 119311441748119) (lf 14966931530) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329366109) (lf 8117513241818613563434) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537246853) (lf 119859855032410) (lf 10537246853) (lf 10537246853)) (node (lf 8929061901273685835922) (lf 102265856589882) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 843877) (lf 1062964968028889170) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 1044956066809086012) (lf 3326211) (lf 3326211))) (node (node (lf 10330573015638421454868) (lf 864793393975787578) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11658900736126696767532) (lf 837769592691966006) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16712016041) (lf 7748398199865981878284) (lf 16712016041) (lf 16712016041)) (lf 3277117)) (node (node (lf 1319067) (lf 92369445945360) (lf 1319067) (lf 1319067)) (node (lf 1053962173196812426) (lf 1004418175020449804) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712114419) (lf 8560172037099036901396) (lf 16712114419) (lf 16712114419)) (lf 3457393))) (node (node (node (lf 4764803079) (lf 107212584894488) (lf 4764803079) (lf 4764803079)) (node (lf 6862972516324592599178) (lf 92369446633500) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 66526963769369) (lf 16375513183) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153060609606910172) (lf 16375513148) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1204243) (lf 138551552704636) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503480342) (lf 1135024765116842070) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1925315) (lf 7231754255613330292744) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 9002956971651933814852) (lf 3277077) (lf 3277077))) (node (node (lf 1269787) (lf 963877535526600768) (lf 1269787) (lf 1269787)) (node (lf 140750441922720) (lf 1135012667535917120) (lf 140750441922720) (lf 140750441922720)) (node (lf 68727060930667) (lf 1098955282677465100) (lf 68727060930667) (lf 68727060930667)) (lf 3211591)) (node (node (lf 6509830173) (lf 783720896249823248) (lf 6509830173) (lf 6509830173)) (node (lf 15906611397) (lf 1004421474092253204) (lf 15906611397) (lf 15906611397)) (node (lf 16712130791) (lf 7231889378995314442276) (lf 16712130791) (lf 16712130791)) (lf 3416479))) (node (node (node (lf 1188959098322862084) (lf 878301993364799516) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 95119232770189) (lf 85768350056476) (lf 95119232770189) (lf 95119232770189)) (node (lf 138003407855771) (lf 945863680263340100) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056415) (lf 129756465823826) (lf 2056415) (lf 2056415))) (node (node (lf 1946361877) (lf 1135001672419213347) (lf 1946361877) (lf 1946361877)) (node (lf 2039977) (lf 7084387488397454164012) (lf 2039977) (lf 2039977)) (node (lf 16443580645) (lf 882780298319200264) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 9002956974950468698186) (lf 3522847) (lf 3522847))) (node (node (lf 14698111115) (lf 136352529055822) (lf 14698111115) (lf 14698111115)) (node (lf 12027664488512300269574) (lf 1135043453861691504) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584210991) (lf 7748371182666264117268) (lf 7584210991) (lf 7584210991)) (lf 3424599)) (node (node (lf 1351843) (lf 6862891440528599253016) (lf 1351843) (lf 1351843)) (node (lf 1089990970954113218) (lf 1004421475165995044) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710125199448) (lf 7748515306650433257508) (lf 13872528070710125199448) (lf 13872528070710125199448)) (lf 13087146019))))) (node (node (node (node (node (lf 286725) (lf 107212852920336) (lf 286725) (lf 286725)) (node (lf 1315075282931302404) (lf 774711505085366296) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 6241853523) (lf 1099000915631702052) (lf 6241853523) (lf 6241853523)) (node (lf 16712114409) (lf 9002893903664964468772) (lf 16712114409) (lf 16712114409))) (node (node (lf 11342520455) (lf 107212853329948) (lf 11342520455) (lf 11342520455)) (node (lf 129753983303844) (lf 1134992876326748188) (lf 129753983303844) (lf 129753983303844)) (node (lf 1810525) (lf 1004423676336767044) (lf 1810525) (lf 1810525)) (node (lf 1958111) (lf 134154915053656) (lf 1958111) (lf 1958111))) (node (node (lf 86321931657349) (lf 837765199141748782) (lf 86321931657349) (lf 86321931657349)) (node (lf 1116998272919339160) (lf 864785692898099244) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 16443547813) (lf 8560172030501967134728) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 9003074068540780544074) (lf 3309861) (lf 3309861))) (node (node (lf 33537050976269) (lf 117658683834454) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035945575395639430) (lf 1004392885984198664) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407344877742) (lf 91269397528596) (lf 131407344877742) (lf 131407344877742)) (lf 3490139))) (node (node (node (lf 1335443) (lf 117660831105040) (lf 1335443) (lf 1335443)) (node (lf 100617059360903) (lf 774702706307989528) (lf 100617059360903) (lf 100617059360903)) (node (lf 7852499013) (lf 14966734898) (lf 7852499013) (lf 7852499013)) (node (lf 16980599019) (lf 107763548586026) (lf 16980599019) (lf 16980599019))) (node (node (lf 1155085) (lf 100066833752118) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 95668786823214) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 794719) (lf 1004418179181199434) (lf 794719) (lf 794719)) (node (lf 17249018049) (lf 972885277557686332) (lf 17249018049) (lf 17249018049))) (node (node (lf 14429659287) (lf 878307492667850806) (lf 14429659287) (lf 14429659287)) (node (lf 9224227823600260169882) (lf 819750796135940142) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781927) (lf 6272631652368769122316) (lf 16577781927) (lf 16577781927)) (lf 3277107)) (node (node (lf 990879889489084556) (lf 138551552344160) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1044953874094915720) (lf 860277698176778252) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16846315731) (lf 7231925398996240449556) (lf 16846315731) (lf 16846315731)) (lf 3211625))) (node (node (node (lf 13221568645) (lf 774702701744513048) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 9150548914451132366872) (lf 1400875) (lf 1400875)) (node (lf 9076798001593970114710) (lf 14496292952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419772) (lf 115460666966066) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1140973575) (lf 11275206691) (lf 1140973575) (lf 1140973575)) (node (lf 16443138197) (lf 981890283158061120) (lf 16443138197) (lf 16443138197)) (node (lf 106994141370981130044981282) (lf 1062968266563772504) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 7748524331441874059332) (lf 3293449) (lf 3293449))) (node (node (lf 10268893321) (lf 981891933633462330) (lf 10268893321) (lf 10268893321)) (node (lf 516143) (lf 9150449853951027707962) (lf 516143) (lf 516143)) (node (lf 7315742763) (lf 120955675049996) (lf 7315742763) (lf 7315742763)) (lf 3473729)) (node (node (lf 1269911) (lf 1134992876326060048) (lf 1269911) (lf 1269911)) (node (lf 14832722117) (lf 1062954524816015372) (lf 14832722117) (lf 14832722117)) (node (lf 1135043461982863588) (lf 8117513229723985657876) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3277173))) (node (node (node (lf 13355786375) (lf 107212585041944) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 8043555121041219354652) (lf 1417261) (lf 1417261)) (node (lf 136354006220952) (lf 1099000916571226162) (lf 136354006220952) (lf 136354006220952)) (node (lf 1007735) (lf 120959433146436) (lf 1007735) (lf 1007735))) (node (node (lf 14161191059) (lf 878304193461829676) (lf 14161191059) (lf 14161191059)) (node (lf 1499305) (lf 11275206752) (lf 1499305) (lf 1499305)) (node (lf 7315726437) (lf 7748299118475156291592) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 8707854102468317904964) (lf 3490073) (lf 3490073))) (node (node (lf 3959644179) (lf 107215269527616) (lf 3959644179) (lf 3959644179)) (node (lf 680003) (lf 117654187327566) (lf 680003) (lf 680003)) (node (lf 13429788193594314408036) (lf 8560172032700990390284) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195211)) (node (node (lf 6509830161) (lf 864786790262095888) (lf 6509830161) (lf 6509830161)) (node (lf 43435743043599) (lf 12819136548) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577781943) (lf 107763145932836) (lf 16577781943) (lf 16577781943)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 13087604752) (lf 1106053) (lf 1106053)) (node (lf 10773348923200854310916) (lf 864783497632940056) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6241804357) (lf 1004418176765280294) (lf 6241804357) (lf 6241804357)) (node (lf 16712016089) (lf 8117540260117842952228) (lf 16712016089) (lf 16712016089))) (node (node (lf 756688309476966532) (lf 107212853477404) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 129753983254668) (lf 864785697729937452) (lf 129753983254668) (lf 129753983254668)) (node (lf 8389369947) (lf 1062957271447494724) (lf 8389369947) (lf 8389369947)) (node (lf 8658067577) (lf 129757942218856) (lf 8658067577) (lf 8658067577))) (node (node (lf 702645114753925252) (lf 963877534318641198) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 67624059232307) (lf 1116987273641574444) (lf 67624059232307) (lf 67624059232307)) (node (lf 7986815079) (lf 8117513223126915891208) (lf 7986815079) (lf 7986815079)) (node (lf 3309863) (lf 9003002015344788996178) (lf 3309863) (lf 3309863))) (node (node (lf 85835946946058649289785356) (lf 1135024766928781398) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1908935) (lf 882810539452432392) (lf 1908935) (lf 1908935)) (node (lf 1657395039200723048) (lf 9002776801278559600660) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3440993))) (node (node (node (lf 1409359877) (lf 13087014928) (lf 1409359877) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 783709904489005080) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12544308438262711205956) (lf 13154902084) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 16846315707) (lf 127554758180906) (lf 16846315707) (lf 16846315707))) (node (node (lf 24740957921293) (lf 105564391079971) (lf 24740957921293) (lf 24740957921293)) (node (lf 63225878437907) (lf 864791195288076342) (lf 63225878437907) (lf 63225878437907)) (node (lf 1827035) (lf 1004423676739420234) (lf 1827035) (lf 1827035)) (node (lf 3195139) (lf 1098986069003108412) (lf 3195139) (lf 3195139))) (node (node (lf 14429642887) (lf 100066497658934) (lf 14429642887) (lf 14429642887)) (node (lf 33539064438813) (lf 1116988373153202222) (lf 33539064438813) (lf 33539064438813)) (node (lf 66528037642343) (lf 7748371178268217606156) (lf 66528037642343) (lf 66528037642343)) (lf 3424567)) (node (node (lf 270359) (lf 138551552344176) (lf 270359) (lf 270359)) (node (lf 58829174300683) (lf 12818939916) (lf 58829174300683) (lf 58829174300683)) (node (lf 2007157) (lf 882786895388966932) (lf 2007157) (lf 2007157)) (lf 3244397))) (node (node (node (lf 11074183301) (lf 783715955561054232) (lf 11074183301) (lf 11074183301)) (node (lf 58827831894059) (lf 774711505353801756) (lf 58827831894059) (lf 58827831894059)) (node (lf 5973401625) (lf 14967079004) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245789) (lf 13153894460) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 11745222795) (lf 136350717116451) (lf 11745222795) (lf 11745222795)) (node (lf 16443023509) (lf 1135012670488936512) (lf 16443023509) (lf 16443023509)) (node (lf 1876163) (lf 1062972122370768988) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 7748542345840383574084) (lf 3293453) (lf 3293453))) (node (node (lf 10268876937) (lf 107214866874426) (lf 10268876937) (lf 10268876937)) (node (lf 1564847) (lf 1135009369001033786) (lf 1564847) (lf 1564847)) (node (lf 16846266603) (lf 801717703512834060) (lf 16846266603) (lf 16846266603)) (lf 3178821)) (node (node (lf 1237135) (lf 102265856147472) (lf 1237135) (lf 1237135)) (node (lf 15906463885) (lf 14966489108) (lf 15906463885) (lf 15906463885)) (node (lf 8121147479) (lf 9002983966861419020308) (lf 8121147479) (lf 8121147479)) (lf 3449251))) (node (node (node (lf 13355901063) (lf 1116999920173121560) (lf 13355901063) (lf 13355901063)) (node (lf 33538124898317) (lf 783712102304301084) (lf 33538124898317) (lf 33538124898317)) (node (lf 51133398212635) (lf 118753631862844) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105595) (lf 118760544075846) (lf 2105595) (lf 2105595))) (node (node (lf 14161240211) (lf 107213927071788) (lf 14161240211) (lf 14161240211)) (node (lf 12953510041) (lf 138549740404848) (lf 12953510041) (lf 12953510041)) (node (lf 7852630117) (lf 9127297032) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 9003074065242245660740) (lf 3490077) (lf 3490077))) (node (node (lf 10537361555) (lf 1135014321366990912) (lf 10537361555) (lf 10537361555)) (node (lf 1728707) (lf 9298140915524447191126) (lf 1728707) (lf 1728707)) (node (lf 15906726061) (lf 8560280119092047478796) (lf 15906726061) (lf 15906726061)) (lf 3359055)) (node (node (lf 12953329817) (lf 864791188308672528) (lf 12953329817) (lf 12953329817)) (node (lf 6107619411) (lf 882795693293994020) (lf 6107619411) (lf 6107619411)) (node (lf 70926621122665) (lf 118758262374436) (lf 70926621122665) (lf 70926621122665)) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 100066497314832) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 92369178066968) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5570600981) (lf 12819185706) (lf 5570600981) (lf 5570600981)) (node (lf 8389615707) (lf 9003056033251550101540) (lf 8389615707) (lf 8389615707))) (node (node (lf 5033517067) (lf 1134996726765027356) (lf 5033517067) (lf 5033517067)) (node (lf 61026049810447) (lf 94569275064364) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510321693) (lf 1004418178912763974) (lf 6510321693) (lf 6510321693)) (node (lf 8658034801) (lf 7453367409167124955186) (lf 8658034801) (lf 8658034801))) (node (node (lf 3691192343) (lf 107214061436974) (lf 3691192343) (lf 3691192343)) (node (lf 67623924949035) (lf 9298140892434703007788) (lf 67623924949035) (lf 67623924949035)) (node (lf 6912794663) (lf 9003056017858387312648) (lf 6912794663) (lf 6912794663)) (node (lf 3244331) (lf 9003056061838852423768) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 1117012567442522202) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613961) (lf 909801897895477256) (lf 1613961) (lf 1613961)) (node (lf 7986896947) (lf 108861583835156) (lf 7986896947) (lf 7986896947)) (lf 3539297))) (node (node (node (lf 2483134469) (lf 136352529055760) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402149) (lf 9150422813661565763608) (lf 128104447402149) (lf 128104447402149)) (node (lf 48934106587207) (lf 13288333382) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072701) (lf 9002812842170206535722) (lf 2072701) (lf 2072701))) (node (node (lf 9887652997286160605188) (lf 13087604814) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16308953267) (lf 864793394311331898) (lf 16308953267) (lf 16308953267)) (node (lf 106390194929471084095537184) (lf 1099000918181838922) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3285391) (lf 1098993765584617532) (lf 3285391) (lf 3285391))) (node (node (lf 48929945346069) (lf 1116992774085738550) (lf 48929945346069) (lf 48929945346069)) (node (lf 68723839311917) (lf 1116988373153480750) (lf 68723839311917) (lf 68723839311917)) (node (lf 16712016103) (lf 93467883945996) (lf 16712016103) (lf 16712016103)) (lf 3522875)) (node (node (lf 778267) (lf 774702701744422928) (lf 778267) (lf 778267)) (node (lf 12175328519691862294538) (lf 882782499154460684) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121131109) (lf 7748515297854340235284) (lf 8121131109) (lf 8121131109)) (lf 3285391))) (node (node (node (lf 1006706695) (lf 878304192119652376) (lf 1006706695) (lf 1006706695)) (node (lf 96218878664843) (lf 864783497901375516) (lf 96218878664843) (lf 96218878664843)) (node (lf 8120967257) (lf 15839256684) (lf 8120967257) (lf 8120967257)) (node (lf 9445872513900345131228) (lf 14764703804) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 18143082815497) (lf 138549740404771) (lf 18143082815497) (lf 18143082815497)) (node (lf 65424633258023) (lf 117659019247702) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892547) (lf 1099008066416705644) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 7969939303522319876164) (lf 3490065) (lf 3490065))) (node (node (lf 14563942553) (lf 1135014320964337722) (lf 14563942553) (lf 14563942553)) (node (lf 11806492703664705601568) (lf 9298140903429819285568) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15772246187) (lf 990868890009960460) (lf 15772246187) (lf 15772246187)) (lf 3293509)) (node (node (lf 2214830105) (lf 11275206672) (lf 2214830105) (lf 2214830105)) (node (lf 1941725) (lf 909808494965243924) (lf 1941725) (lf 1941725)) (node (lf 7986798647) (lf 6272640672762163413028) (lf 7986798647) (lf 7986798647)) (lf 3219847))) (node (node (node (lf 13745036271623) (lf 774708756574732316) (lf 13745036271623) (lf 13745036271623)) (node (lf 59927477723173) (lf 864776896805077020) (lf 59927477723173) (lf 59927477723173)) (node (lf 104575551798932480008470554) (lf 1004411581708681284) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105535) (lf 134153975529546) (lf 2105535) (lf 2105535))) (node (node (lf 15944596496403) (lf 94568939651116) (lf 15944596496403) (lf 15944596496403)) (node (lf 1581209) (lf 7084369473998944649260) (lf 1581209) (lf 1581209)) (node (lf 7852564517) (lf 120955406614536) (lf 7852564517) (lf 7852564517)) (node (lf 3440927) (lf 9003002008747719229510) (lf 3440927) (lf 3440927))) (node (node (lf 12550627475) (lf 13087014990) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 9298276025712291807322) (lf 1630279) (lf 1630279)) (node (lf 1135037413930598572) (lf 9003074034455920082956) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3424597)) (node (node (lf 319523) (lf 1135026961187029008) (lf 319523) (lf 319523)) (node (lf 63227757748243) (lf 1004413778584485924) (lf 63227757748243) (lf 63227757748243)) (node (lf 13872528070710259515480) (lf 134151425392676) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 107215269134371)))) (node (node (node (node (lf 1597575) (lf 105564055535632) (lf 1597575) (lf 1597575)) (node (lf 100617059377319) (lf 6862963498122637312024) (lf 100617059377319) (lf 100617059377319)) (node (lf 6241853461) (lf 1004418177033715754) (lf 6241853461) (lf 6241853461)) (node (lf 8255266907) (lf 118758396592166) (lf 8255266907) (lf 8255266907))) (node (node (lf 13624254603) (lf 94569275613228) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971431) (lf 819750800967778350) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832853149) (lf 1044943972181205062) (lf 14832853149) (lf 14832853149)) (node (lf 8657969217) (lf 9003001997752602951730) (lf 8657969217) (lf 8657969217))) (node (node (lf 5838659591) (lf 1135002774548742190) (lf 5838659591) (lf 5838659591)) (node (lf 855786745484361882) (lf 1116987273641852972) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15638257831) (lf 7231790286609372577804) (lf 15638257831) (lf 15638257831)) (node (lf 3457327) (lf 9003074085033454960744) (lf 3457327) (lf 3457327))) (node (node (lf 121506572181645) (lf 13087146080) (lf 121506572181645) (lf 121506572181645)) (node (lf 1908953) (lf 990866691188293640) (lf 1908953) (lf 1908953)) (node (lf 16443662547) (lf 120956211920916) (lf 16443662547) (lf 16443662547)) (lf 3260771))) (node (node (node (lf 4630814725) (lf 878287699444989976) (lf 4630814725) (lf 4630814725)) (node (lf 11342749833) (lf 9298023787849274884120) (lf 11342749833) (lf 11342749833)) (node (lf 9076798002144061571270) (lf 14094426194) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329366077) (lf 9002956957358282653738) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11610988677) (lf 11275075619) (lf 11610988677) (lf 11610988677)) (node (lf 1466533) (lf 1116994973444538426) (lf 1466533) (lf 1466533)) (node (lf 876645) (lf 1062972121699680338) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 1062970465587003452) (lf 3350935) (lf 3350935))) (node (node (lf 10330573015638421454856) (lf 878307492936286266) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 11658900734477227884572) (lf 864791189248278582) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1117020816129425576) (lf 9002776796880513089548) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3350935)) (node (node (lf 1319063) (lf 774704900767711248) (lf 1319063) (lf 1319063)) (node (lf 1663173) (lf 972854491702034444) (lf 1663173) (lf 1663173)) (node (lf 16980549875) (lf 8707745989688981749780) (lf 16980549875) (lf 16980549875)) (lf 3482023))) (node (node (node (lf 4765048839) (lf 963859940656201752) (lf 4765048839) (lf 4765048839)) (node (lf 8633913991695816810658) (lf 1116985077034582044) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16711885015) (lf 16376389748) (lf 16711885015) (lf 16711885015)) (node (lf 1139548161054703836) (lf 108864805060676) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1543675923) (lf 783720904101576748) (lf 1543675923) (lf 1543675923)) (node (lf 12282388647) (lf 119858042503258) (lf 12282388647) (lf 12282388647)) (node (lf 1925283) (lf 9002641686692668473352) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 8117540277710028996676) (lf 3293461) (lf 3293461))) (node (node (lf 1946378259) (lf 981891934036115520) (lf 1946378259) (lf 1946378259)) (node (lf 1597507) (lf 1116998268758130752) (lf 1597507) (lf 1597507)) (node (lf 62129722712109) (lf 7305793435686459179020) (lf 62129722712109) (lf 62129722712109)) (lf 3227975)) (node (node (lf 2214797329) (lf 864785690750451728) (lf 2214797329) (lf 2214797329)) (node (lf 14832672909) (lf 990873288258060308) (lf 14832672909) (lf 14832672909)) (node (lf 16712130775) (lf 7748398213060121411620) (lf 16712130775) (lf 16712130775)) (lf 3441021))) (node (node (node (lf 1188963496369373188) (lf 837759151358033948) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130303739125925) (lf 1134992876326469660) (lf 130303739125925) (lf 130303739125925)) (node (lf 9224371956933029675210) (lf 1004418178778546244) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056383) (lf 134154512400466) (lf 2056383) (lf 2056383))) (node (node (lf 10182728842672787832836) (lf 1135001675037114412) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 2039961) (lf 837764095133827116) (lf 2039961) (lf 2039961)) (node (lf 15638241445) (lf 990866690986704904) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 8117540281008563880010) (lf 3178789) (lf 3178789))) (node (node (lf 14698373275) (lf 138551552344142) (lf 14698373275) (lf 14698373275)) (node (lf 12027736546106338197510) (lf 860264503768612872) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449927727) (lf 7969732111551181389844) (lf 7449927727) (lf 7449927727)) (lf 3473751)) (node (node (lf 1368227) (lf 7084252369413516525592) (lf 1368227) (lf 1368227)) (node (lf 981902380672499858) (lf 990882084351082532) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130805) (lf 7969876235535350530084) (lf 16712130805) (lf 16712130805)) (lf 136352529055779))))))
set_option maxRecDepth 524288 in
private def p23050 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12b41f543b386ca0eca1dbc365076d0ec61b283b0896f129c25b44b3894e12ca25ac4a709693c962118f249fef07a47fb4fdd86963f727e3c2351f8d3ee60ff8fb89f570d2c7d54fc386de3f0a7c8c1e71f2106ae35081aa9a1f152c68744058b5610127aec4f31eb93dc61b18f70854b0d3c15242ab869e0aaa12ec20104b90986100826084bf080412f447f895e11fa1dec36d07790b8e1a682e287fb0dbc1fe432786960c9a190c34b06410c7e1a5831e845f07fc117422b83fe08aa118c1ff0461098e100826287ff0dbc1ff422983fe08a2223c4b1088d11162588444888712c42214f3786963cda15ec20305790996100826488070dbc201443f896210fa220c4b1088112162578484890312bc2404483895e120a1c3c36b070d3fbe2308fee850714141414fb786de3eda7d2c2011f4940160f68f929eb312c47ac5003827a40063c786e58f9e1b9237ac6f503751e063ca87808e5f1f3c3974fff82e606827fec1ed06b907be0f7835c870f01c429483869ff70344067802a9ff3005c26782169fef129c35084b69a8f367c72b81871a8d3fd67fa840b084a10846db4ff186563fc27facff5083210546dc4ff59b8a10b476b4ff38c52128432d440186de10027f8c4971f613fbe0938fca9fdb132410b4feb83b60cac7f4c16303253f9e20c8ed89fcb1a642558fdf07de1e0c3c287e70fba1e2c3bd870d035e10ea7f1c69908ae125c7e98fe183ba1e5c0c986f18e9a1bc27d8c1e91f613f7e0b6862307de11e27eec62b06413f6e12d83209fb335f46fe8d7b0826380225dc4a709753f5e22b844d15ad291622d8457089a29127eac78f0f9b1f3c3e64fd3894e077424b84b69fa3147c29f450980ca010c04740518a1201427e7cdc11dc6103476e4fcd9ba63ba420b8f0e880316ac2004b01960229e453a832914d902e60b880b903413f2e25885e50706111275bcbe51982105c6494db39b663adc20b8eae9f9339b46d284171cfd10060788400946f28f41958a369f63129c35084b71ee60d62580cfb116160cac580428380960a0c10b432386960c8a7e3c0451f8b0194047471b8a8e024c26382510f461cfc38d4fc381ce100a7e0cfb51f713efe021810f1f7b006c0474fbb8962119a7dcc065045d3ede25784b107f93ed629385230d153ece12a8320856307ec1584fb1865e0cd45a34faf84f634a27d6c36f01ce10027d5c62b064535f67d58d7d081e36027d5c429082e382a7a7c36f08011eae288805d0a6a01fc3d586c78f121b1a38ec1ff0a3e08aa35fcf4f0e39165e064829c8a2b14542cb82d7098e087435f87a2864b0d2c1924fa9869618ac1924fa782e6069a7d2c557014a098a154c34f05513e8e69b8d4104e2352a7d0c4eb0a693e7e1528f9d8b0a160c2724f9b83f2024c1294f99870e0e9a7cbc6910c913ce60de81c702b5343e0fc809704a51d5e3c487568dbf1e2436f46e18e7e1b82028c051042d34166878d15082a341238bc5291e711c3622b84b68dab1a9432e411b83ce1a74253857d068e0324184878b0f221f9c3df86f30e3a1f9436a87bd1f2a0a7406c80db0b1a163c123851300b6024c016854709ce094c38c87170f121f2435c879d0e1a0034263821d023617540dd866d02ba184c1924f958afa0d1c064829a9f271a941ae43578d2a0d5a7c8c4a70d3a12e27c7c36109e20dca107c4ef0062083a3d3c4ef0f4d3e36279854703f2024c7ae82511e961bfa7c5c6270d461a2a7c4c6010c161a2a391c7d50e453e1e7c384f709e63bba7c3ce0509de381a202c0f108090b6e1a282da80f700cc1b9807b0d871b0c3a841ab868206aa7c2c03306e53e0e27f827d1f03012c10b4f7f8fce1c727bec4a7097206447bdc78d0dd71f7437546278c4e1894272421783fa085a116c1ff04593ce60ff8f389ef313f4303853e9eef059423d4f75894e07a40d584b91ee71d243c9c7950f2506ae0f4835a835306a40de81aa9ec7131c7b1856a841b13b41064f718a2e017c1c04f6f84163db603e87d78e021b0e3eb86c2841f07d413b820e9ed70174099807e9ed31ebc3814f6783ea08327b2c6ad0e9d3d8e3d687d50f313d760fa80371eb93d8606181970336074a7afc3730ad61d4c3d7c7c90f5d3d7613c820e8ecb1d943ea874e9eb71d943ea86fe9eb317a409884429eaf07740dd84b70de61f9c3c54f558e0a1b763db86dc9ea71b9c3ca87d09e8f027406147118a8a15aa330c4e50b0e16743454007800e001438842a7869e0a9a32fc65f0cde1982388c59505611afe35f87108ec31e243b047139e8e1c4a7a8c66d0b1e1f947a7c7e70f711d6e3ea87648d5b1ab43ad4f4d8eb61f543d24f4b8faa1c4a3d3c63f0ad51c9e09381d28d631ac43d346b78d6e1c9a3aec6b10eb91dd63b487c90ee93d262b587651e8f1f543d6476b8d22163a385c7d70e150a8e1a782a28d771aec3b54f458d2e17da7a1c7251e831f2438b4f3f8f223cf63df86d4825304ac097802a824b04b4094802a82470494091802a86bb0d241ae4f3b8192036a79cc071045d3cde0f6835c86b30d041ac4f359a6e09e47184f339a5237d4798c2731bb5291e22c84570896291a797c1bf038e069a796c1c10392069a105c1f504153cae33b866f02e60c8a794c06900da074a793c233051d3c96204841b1b8d3c8e13d82711a6d3c8613882771bb5) (q (ReplayFast.packedGroup 6 0x348a877cdef1d0a09e46a250ed8262111a875c617207143a60f1813ea1cf173c2fb50e5822e4142077c16f034103ae07780eb03a5414634c81e308ba4142871c493076d43861a5817303a50eee0ba83bb0905437e1358be6a1bb02f408681a8a1b737946a0826b1c49427e84f8372a1b31544130502383d2408a86bc4a30cb94356108828ea1a705cc7d550d183ca3e5434f8f7f219f1d041ad50cd81960764865d06320bb3cfc06c42278d3a079c82e40d181a2089c15450c98082030a7e7c4a708a604647e784ba843b016c10e50c78546073c17150c58c2e192a861c3e921831dc43c850bb892a078c85d50bf8262111285ec127088942ee22c9007896e401c32450398d2640e285ccffb055142de1b7836d090142d634881d90aca02bc36c50b3824217647cf50b180ea036a806c0db201a064a857c6f1032942b637286f29ec315943498f9120121e443348f60a157016c2898fb2a153012406150a782ca11e23cdc6b10f351aee1f583e90a221aec1db50a5874233ba851c1670631428635c8718a13f14d484ec6b10ea1426e33f865c835b06b423c4fc180863f0401550999f82023a84bd007096d42563a2835a8283077422c80fd02823f4a849c1e9203942462658260a11f03f40c8508d8f0a1e32845c359032a1bbc3a450898196036282ec57b01961b6282dd05d04aa0d740de81c120b5410633d90408ef307041ae41158ef21e2c25d4113822a044c15886b70d6941660b19058a10f1afc2c6508582de05c4015505986664162800c175034d3ea60b98fa8828340040a050798afa03243c587911efe3cf43de8f9520f20362841c6710cf21972840c6d10f6941fe1248e24a0fb1784345507b8b020fa22d2c5a50d153e9e0f68fa6a0f309cc2c650778a6a41d63588700a0e719cc15450718e9241be3c984ba8d771aec37d506d807202d2835c633064941a6064857d0db1419e19c83568ad3076483183330ad1419606480d8a0c71264830c6930971417e35281eea0bb09543378673064a0724820505ba08219ec19250598c320c6a82bc55104bd1c9e2588726a0ab0d6432581078f8e1d0a080c107020200aa829c2490635405e80b858ca0a312ec800813ea0131a748048f90a09f0a8c154858304c541363848758a0973cfc25d5049819a0faa823c6350909411607e813c8aff07740578f9120421e440da8f3d01b115a630c81630686126434981dd094e1e2c3c687330dd61f1c18d83190326065432586491ebe024c2a3859501c215a43d68f4b0e461e6412882b10bae15fc3cf501b8af6406a821c359204a036215dc62f02ee0aec193504184aa0a9a37ac6eb0de91bc637887e2a07f05b4311831aa07b065480680d8a077091c1445039a01212e281bc175090540d62bd83e8a0670594249861708f540c627982791eba40be7b4856aa0430774810502d82fe18d4241502b81fa064a814c69f06b1409e06d90258dae1d22811c6a106b140867c88f7b0329407e3c98720a03b1a841ac8f730971406e06583e8a0331ef42c747c38e961f0a80bd011097540560b2861707de11e2809c4b920231e4c3e0500f8ede1b4a67dccf519e2108467d500d9e7a1bb2805c61708f1402632590078f8e1e327f2cf911fbf3cfc06d4fdb86e61d5c37d4fcf8d7a1e2a7e0c06100c6074a7d9c6b90df53ebe27d853e9f3f06ec3d146d981b2163436c87c29f1b00640474f858196036a7becde709ea37da7bbc693093212da7bac4151b293d863de858c9ebf1924277864a82370d2c08d4f5780923d8238dc1f90e353cee2538f568fdf0d847af47ed8b9e3f9228ac1f70a291fae1a78f9e8fd307fc7e047e783ba3df203dc36100f51f767fa8fce8e1b1a6438647db86823dd23eac4a91fbd1f3e1a78fda8f9309dc7d74597868e165a3dfc34f1f650d5e1a083568f2b09e47c6478986c23e123c3c4a91eed08360fa820c840f07d4103435b86820d6a14dc3470535094e0fc825284a307e412843b986ca0ee23a6c1e51e7512e625384b886f70d8c1bd438186c60e0216ec34505b908760fb821c843707dc10d429d868e0a7214cc34705310ed61b283b4841307d410442b383f60aca1aac34106a90d4e1a0835286e70d841b9437d86c60df21bfc36306fd0fe61b383f888ef12a423b447b895211ea1f4c4ad07d11bde3a686f68e971d343a547378e9a1cda36cc74d0db106ee3ca81ba8ddf1e5437747738f2a1dca39fc7950f0d1b5e3ca86d68dcf1e54373400d8e7e0032384c73f0e111b4639f86d08d931cfc364472b8e7e1caa35cc7890d711b3e3c486ce8f7b1efc3de47718f7e1dc238fc7bf0e3d1dde3e787768efb1f3c3be47c78fba1f6a3c2c7dd0f091e7e3f3879e8d7b1f9c35e47838fce1e0a3bcc7e70ef11dbe3f3876e8e671f9c399472d8fce1cb23dbc7b70f8d1cf63db873c8ed31f243b4473b8f921cea366c7c90d991e663ea87988d571f54355466d8fde19b23f2c7e90cd91e8e3f6866c8f431fac336479f8fca19b2263c79f098d1e763ce84c68f371e6c26347998f32131a37ec7a3098d1bee3d084c683771bec0dd46f98df206ea37bc6fd03751bce37b81ba8d7b1bcc0dd400d8d7a003235cc6b900191ad635a800c8d671acc00646af8d5e0032355c6ab00190c661a1831886370d0c18d4479895211e221cc4ab087110ee255843a87d7) (ReplayFast.packedGroup 6 0x463e5fc82cf198130f62898511059e31ca616c7a9185a30f462a84e7231e0f4462a84e706e630ca8c7c545012a12bc3ac87530da2463a616c27b185940360ec900ca31f1ebc05a856b231b0604825c637094932be276820a994715441314c9983d21a841ad8f731fed1ea65e787a9189e32641c991751946101c20e8cc09947332c2088cb8993b054c7dd4c99993231068ba8c40993332bc6274c778196079c82580da88df12c42898511181a0e1c63b446d88de11b47cf4c11896230441c38c9898e712c460a83871945304e25885130a22304c1c38c9c8f5331545e787a9231a321c275803906e61d6438482cf1802082c13a8c72a31b329c657c40f1865329e8b98c4097db15442bb47a9a2e631541e98393072e0e243d48ca71956101c65747a9a2e6313c3d4840718911ea665f8cb91736325c273802d00ba14445f6875f0f520e025f6c76917d91ea636287a900fe115429a4bed8d9a2fb28c5c4ed231300dc1054bed8f5e02542a28235076e2fb413c82cf17f12fb604a8beca30f0b1c5f546b38d661da48ad4fd59faa17ea379c77d0de546161c59183859a056a8c0c0390aaf13c43f740a5895e02942ab83bca2ff404425c4b6f896212bc2448b6ea2fb1a7c2bd81e5203340641ad517b8d3a3e44808d0110b1d45e636686b2a03340643a34107820e19228bbd14d010545d625884af177545ce2cf8fb69777039c1ff4bab97760e1c5d551718c6a05fc1924a3386720ccc51950558d2a185c82a516f894e12542da870d1faa17da299d09d0a65086e02f821aa2db09d4105516b8c5211fa0abd075041505260ab814903a545a60ba8484a2b702548ad51678a2201741bf515b8a8a0ed28aac54704e63e6a8a5c2df045d0876289821ca28f144429a50ed8bd243b27a4c0950a8a3d241da473b84160cfc39d8702a24700dc0188cdca2330394159820b0e461bfa845d067205f1af43a04feda05e3d9a5e3c1db21152ed627c803f04152eb66148be71fda2ed401f84f92246099c1348277175a44a45e34fed97ce30bc01f84f91fda4416383875721c713e401f83729fdb082c13382692256305a7a1c5470ad51f4e3a587d299ab0acc39586fc99131a6c2fb87d30e960d6a604c69b06b52e9e2658b8f89b6171a5c2c05b22092dfe01f9124846f016c03f4235812a11ac1db4229971e0f5411b8b7f046a08a4276820b0dfe1c1c381875b0d9e1ebc5c28b7f171e08d4114823709da2ebc1df83d118762e9c6254bed816a124c3884ba78e2215148714b8598ae0f4c5c74b7f971e0dc41148c09174e2dfc5c24ba79812099c66a822904d6305a5c7c235185e08a411b84ed06e61d6438482350452083411b4b859812099c66a8229175a09b48b34b7f87c20f2c8aa9166846b30248ad8229006200dc01f8b8f07aa2dfa114cc09191208d41148b85174e00e41cb8bec991308a45c28b89005a2eba61ac30b1e852e161148b85191200cc8a38c08970b3fb41148b8518693fb6604823517cd30d61ea8bec845308a45f38233181108ae2888532845330d45f38c8918123fb41a7834d069608ac26982290032099414583d3185d32261ea8c2e986b30248ad8c34846f08dc6284c35971230241b8823717ce32248a587890eb21b2488c805d18694466604914b186a2f9c03f813318120dc411b8c890f121d44358834d069208cc18385eb223231428b3cc0904ce33546178c57182e0f841358bae8e3b167c7a7423d8c863da211bc395185e459c27c834d18120d3c38e8237047a2e148925167869a30241a7871d046e2f9a5c2c03f00662e128b2c28f050a154413251638ec21bea7f6c34d069e08a40078feca28f08d45c44fed869a0d3c7f6822a99ab0d2c1a6834f04be451c12e4c89a2c6322427a82cb19a9458e2758c2e846b08d488a477f8e5e1bca3b8c7710efd458608c90e71ea73d4c09e46bfa2221afc2cb5159807e45647b3515f80ba01fa8aec59f1f59456e11c9114a2b31c043589118a2af454c7b351558cfe0d2c344834d069e099c8aa84d30ab208c400c825ca2ab0d2c1a7826704da097c60b51538e0e1d5c3c451518aae0294132514f806208323cdc79b0a6941be8378730a0ef13b483b820ca29b1f5c10546af8eba1aba35cc6b90e0d452e1a6834f229314a40388230a28f134c8a2c01904613da6279820b1ed21c42871c09521c602d28a1c4f9228300fc8915139812a44e289fc51106f544f604a80b4a247448c105513b8e621b9c09e51398e0e1b3c05a51378e0a1edc2dd513583420f7c0d251338b3e171a898c34b069a44be07885ab057944b6053903a9e87000c00282531e860aca895c34b069e447a894c34b069e415a893c093016944967b391238e0e44863ab8372a23f027412e511d8a22446e02e8380a23314447d051178b3e3f0a88ac34d069e444e0328228a22315f42c650f988aa43e2887c3430c321e7a886c69f20870794821510b840207fc15245a987f6111a2d2c5a90b49442630c864aa20f00ec10350b18a5a42c41d3507b819a41ea861c1e70196430c25d510580fe1f5c7b3510383c604f4372878f0975401e3499006a04b40941ad510182c6186418c50ff8d26122c25c50fd83ce422279bc2a9209e19cc79b50fb8932065287cc1190b9e10ea87bc7090df943d615685af05a143ce08b82dd8ba20b72878c18b031a))) (q (ReplayFast.packedGroup 6 0x1a640f1845d0975333e51284511445332622e8455162133165148b1b08a62c4a38cc6c70e311c3e38787611ee132fe0198556997707a46574cb7805e33b265ac09d054532be35090712045317e01c851318bd32ae01080c2994f3f5425d40b78ba217ea059c0b7000602ca64bc2c1034101f6019807d0d871b0c3c44c9182e60c8a643c29f0b0d31ce2ca80e1056514ce299837282a303840a84c678f9617da632c35d037a0c8a62fc4eb213d31662cc9118988311548b04c3d83c63f3a38dc2730e352f162f08bc487e312241f84be381262f8a61cc03906e52e8e3478ba29867122c87546bf8afa1afa611c1dd21f5291e34990ba8fdb11443f647e9a22a1fa2522ca45148d2e1e0f38b86822b114408a4b6f892a2dba60fc4f10e2130660f29064982b079c80e4c1189224052386c4a70e1909461398250981b00c46574c0b807e448a2d4c5e10b51301619991008777127c1dd4c0183b6419a5fec1dd20c51f3e31987ce97ef13ac3c442518126151c1284beba09e09725e2c4e309c204a4015838508892eae2f490be9753146428d868a974b12648044ba388ae45ba16dc5d105b52e6e12a9170973312e486083ea9727127c2014b8d8d121a04258812f088a01ae03581d296e3109c2168dd094970b040d2486183c204f242fc85f10c21392158c4510561262e4c584531341291e5238a4b148e113c5b84b87819241747c847db8d421f6a5c0c0cb0af60faa3d4c09d04c51ca635186108b2315ec8bd4405881a10942118c9322e631fa1f8c44b0faa423425a43bd83ba064a1c3c1e721fd0ac634c90e682a3165415841158d32078c08a90f881bb054406e9173070e0ef45e08cb907a214b40fc841319890ef61de838701ba14b420280f503f20f445e243bd880e0e1c8b9852d077a2ef21c3c3d501bb05441c3836308de14b461984eb01ba07e460c8bcf0f5245d41f8859117822ff46648cb918ca07d401f85991fb615042a28c231955164606e8bcf22ea306461984eb16fe10245fc43f181ba31020a8c151072630ca0a8c3f102a21ca41d085908e5313ac296803301ba07e48ab8ba88b2314b45c083bd81ba07e20a8cca707e20ef41c380dd09d612c42968bcf0f52301401f8f6722b21c1c2f586c708ce04cc0a8915f1745101606e8bce877b0ef41f8c0dd18310ef61c380dd081e2f3c1de84af006600fc5c38c01183e067c5d543bd89d60d8c23783bd080a1ab41f8879903ea07ec8c343f189d611bc1f88599070201741638b8d17d6307c2f59158880b1d3c1b943bd89d615042a28c2317ee45647b385eb22a6307c5cc40dd81ba45cc606803b09da302c1c384b1077a164463f8b93081a3d9c2028c828b2345cc01d84ed0962108c20b8cb917363d9c202c6090e0e119c3638f6a877b303401d84ed224a03748b98c0b18fe10341d08c82875f12c4304815908cd03766058c33181a00ec2768c0b01ea0e1c23784b1095e10b42118eb7182a332c1b7840507fe3edc63380dd0042006c26a859109b60ef465b872905620b4c11791590bd6119c1d7808d17490ebe27681f506c601747b386ff0d5a1aac3cc83af22cd1ca68908728981b302c6088c39181a2fc42168c06981b03d425884af181a10b42118eb7182a332c1ff8fb7046630f2606c4b1095e30346498c7f046610941ff8fb7190630f600d84d518b130e6608917305962fe2608cc0b082e10645f882cb1925302e1e88393181645cc6088cd1084a3312608c42b083e332a605cc0b083e104c65c4c0b9976103466244a58cb212921c3c4b118720e1c6054c0f87aa0e9a237c5110a2611bc6088c0f1879316611782e905d6119a607c5110a263164216841718e645cc6074c598a22144c2378c11179e45d46138c0f082a31ca609c7530f5e159a5d5c5c1094911be2888513182631cc8b98bab181e10242374c138a22144c205842518b2303a5d5c5110a2614b48b98c0f081a101c0fc8c1307be2eaa62cd175179d303e2588c0f070e325a620c2c7179d30f61c9846e975712c45d54c2d813a0982613c6091939308e257809f077930861e88bb8983f05447dd4c1985922f3a5d9ccb508d632fa3d4c1f907b62eca0fcc7a9078607e25f1c26f0fdf063405a41f9979e1fbc3d481f9078230045f183bf17e12f8e8ba840f17f107e65f187a9078207e22c9d09d1f4107e61df80a503f2308460e9175081e307a0fcc3bf186631541df91750b26308c2738c1903f20b3c6608599058a319a611cc3d18a907e601c83610a8e09cc0fc879d1ec61b3424d91268b27164c21384151975164e2a3827303f2139c63f846f190e0d9c31e85931ec530661678cd097c71ea43f78be3180a45d465f8c19078e333c167841119ad30665f18c05192245d465f82cf082a335a3f7c7a918aa30b43f784ed014a308c01b820b0e0e1d5c1b983bf19211fbe5e78c190f5202946168c2318aa31040fa84ed006e12c41b387ef18720e1c605851304161bfc38383bf224231623f7c3670a8e14441df83c11866313c3f783730c7a1d3c62f8799058e16646134c598a8e1e642cc859318c60b1c6494c198f52029460c4c2384f209ac6114c2d8f520294616826b183130b601b8c5509da31643ac83731859316662a8709231530b63d483c918651ea63d48c2d07a200e46194c2d985a464462c519387a232428c8c3d70f51) (q (ReplayFast.packedGroup 6 0x34e48fad1f723e9481e9018e671d1a10b46cf51f38852398a8f8c4c909a615da8f1ce671cf6105c6cf51c38aea197a8dac54f0aed449606081a88d730ca483f40dd81ba3152103c1f500b61ae41034a55865a2952824c189031a364a799c36b1e653f2652b8acf06662ada5a8cb51238508b614f822c9f331a743498b609c5f09ac7174c3989e230e23f6c4890fd9148e2a985229c2b13e470a4f59833e47ca790c55b1e412d6634b8b589e6b16048244c918c5e324266ac629224901c629480708b5304ac2d443bb8c620eea236c4a908d9333e0fd8cd48227045c0894cc9a3ae3e62662ccc51992333a799c52109c9262e02292049307260c4c5886c93073ccc432845513053cce22e845110bd3cc679991191e6a09ac6a54d39a3ea10842118da49447112c22c8a229a5734ac693c27b04e209dc6934d2b9bbe34ac1368d389bbf09e47984d3fa36a3d6269ec14703a52b5e5748ad708aa285a69dc7dd1fea108c2048dca9a631164434422d80ca08b2697cd3b1a7a377c1378d2f082a34c269ec27504d234f420a8d3e96ff13e45bf4d3ba3c609a413a8d3a9eeb47c47ba8fc8a40b141410b5203a40636942138d94a40710ac2148e6c946f125c2488ade940728dc50150138d3a404c2c65201955a0cac529470f8e1e286c2288a128e1f117438747c38f8647a2643c44f15ad148e2918c86a2333ccc1368f34968b078c88c4a7394e62d128ffd0290f871f0c8f04a638616298a8f1cddd04de34b27d9c01523c5378e1858c589bbf378c6ee84151bbd3446213840f1a21017e02f8fb2a3fb08040fe82869c2f13d470b42df85be0b4270ac4f109d638528fdc4ed09e613e4775422d8a4608b28fcc51320ed3df67be84f709f239b28fbce87085a36728face6d1cca10946ca51f3809247028f8cfc9083210b473143b58eca0ed28f7c17f1f55478e0138203021e0b428e2cac914b60cac55d517f8d3a45fa394c5c10e5146fe2d591c499cb00ec672504d89e63d9a790c4f11f0d08360198bf7209a08325a2cb4514ed38c68df8f211c6209a46fa51bd9c4a09cc72d4f2384de3c8c7184a01940246f28dfce251cb609b46f24b45968a0cbc5834a3d947a116c8f151bda37e46f22fcc69b0bf20d6a343c6890d0e03ac1ff51ed83d2078443251eb9b8e10546dd43bd82ca12341de51e98d3e0d6a8f3ce6523cb450c6f751e388ae28ea8f0c69f0b193dd67ba8d9aa3bf1a7480b51dd83ae423a8edc03720ed29ce8ed8a73065229a28edc33506562bfa8ecd1c10b5905ee7ee817b1f55475e1b58369074d28068df81e103b628025a8cb51065a0ce45394b51969e0cac5424a8984aa0a1a53aca89065a0ce453a4a8995120cac5a851d58a42161a8e9d0590e6a1e4c5fe51d18b6a115c24a90068bf31f4c2fc51cf840207f414251cd8a5a02da8e3c67b0ce6128c8e3502b893640aa8e5c0f5027947260f484baa38f15d432e44b58aea1b520c8c1e3096a064488c4ca78d32173c2288ca6a38b03c4201514da29a01fa84bc499212d325e0b98c970645470e53b8b4506662d728e0c0e7021d2d6634c869b16b13dbe0188f6ea28313cc8a051bf83d207740f189fe8cc7461c33151bd9476075c53b4289840207f414451bb89e201f28dcc09b0132074a026c04d018546de2a98260a17b118485e51b5826245e417151b38042043a8d8c1c9064d468e29690fe948f18641988a468dc7468c37151af88b63eda8d6c11105c546ae30b8b4aa35312340b28f3a9ef712647bd8c229547122c55141918f1a06cc37581908097012c7a350c7a00606cc7f14c91857232427f1c0fd1fc51cc610081ff0406431a373c2db0e621cb43c986e70f961c3409e842b0bed469e3b98748a34b079c25d51a382ca1af27dbc0fd03c20ce424d83570e8a1d2437286ef1f6d3d4e08b85d11ea505ee0bd8260a34306f41ae519f8222111a378c49b0de117f62fe8a2908b22c6a86bc67b0ce6435a8cec1e31745466e0b982b506453ede7db813c8fcb1e143f2519989aa136c2c3519785720c8a8cac68f0b6a17da8c8c049021d462e32c83d70cb5461e1b7836b087d45e6101836f0b5613928bbc849109a139247ac8f311ea1392801c45903c603f48018fd2a2df188c0b684788cc704a422245fd88b6115c51245f98bfa198c2fc516182ea068a4e1c1dd1385456624e8482a17f111485f843ea2af078c08b91188de319243788192a12f425c884515382ea127c2415125894240da891d17901693d4e7a985f6a2431a6425d5119a00612d288ac13105c54406090843a819f033c82750ff80ea09127f0cfe1097143ee0f181df13a93dee7bd84b6a1d71a64576470f88a62b6a10dc70f0435439e5d58306a18b126419c8fb0a17f04ac20150bb856a3eaa857c2b51f5642b60e382e2a13f045c16d509d890611fc0bc8f4ea0df1a64832c1e32039418e08b813ca03b43cc22e906e825f04bc1185015806245da804d0ad027918e631c879e9edb05fc0bb84028a2f00c4606805d1ed9086e28b821a999333246624fd58f0a1d0a7e7c165215e43127adcf5b076d3ede0d981929f43121c1f14f6b80da08ba65aca1908b22b9a526cf6b149a11645bc4a3d947a11645ad407180e208b2067c0cf19693dae22d845714913ade2e88ba29bab36f45b88dd49ba3174408b8f9e99af019403182e299a3) (ReplayFast.packedGroup 6 0x1bb40128f37039207b426e8ffd149619cc795826305491bb617a80c11ffa19cc00f84d71e5a253a23fc0f9004a005c3e080a70186416c43a82f508fe1bb446e801f09ae1a9425a835d0cf607044a7cc2305511bb680b81d90dda06544a590cd12851bb60ec86ed0dd63cf43c68bfd211225da43ac2f510e91ff643e90ed11111f06908904f0ffa226c443855b112615ec348858d0f821e4c44781e712b212e23fed04f2422156c26784dd0aee416c13381d908fe1ff44a789a71296405c1998e56929f475c4a1897f12e60ccc61947fd86be26bc3fe894f0ad2267a23fc36d06de11fa8ebc57b20261264246899aa09f48442ba82f50d4a0d740e091d7209e196a8ebc02509ba19ec3158263054d413e82782c32039413e352835d0382007c01284d71846413a8d0c36d06de45aa85bc57b23bd407635291a11f5511fe85b847f037a19bc1ae5017a02e124c24c8990a02f223c245888a92b3126c24a888e924f1aac360807e8bbf09541454431824e11021f9c45f070f177c8c3437986d60dbc2e885cf124e43b44ae411da4fa257a07cc96712b22084148838712c61a740f38075116a15ec3fb835f06d20db408e85eb0a7a475c224845f08ca12ec80b90c312ba216c3c7878b0f22156c03b80790eee1dbc79e87bd170243f42c78379014e0254273853507ee0f8c3d284870d5603e41f98430823b258c34e81e70af61fdc1af896b203a04cc858895d0b9e114425d90c30f1e1e2c3c8877d0ede3cf45c090fd00ba0254016807f0d821aac08e83f3087542c61b5836f024e1184220501d92d6258c34e81e70af6032c1b4836b06de216c668878b0f221dbc79e87bd1702163c8588467086a43b410d901d124d0e1e4ac896710424a1c1c3896ea50f4a1c410528986664422943c96712b2032c4b1923712be079c06d8f3d0f2212247c8523786da0dbc3149236a50b127c93e4387870e258a941c93f0c2e411c4af43878196079c06d8f3d0f223e441c38bfd090e257c93e88849e2b071c0df81a49e133c2476f84151e294a061b4836f1e123b7c20b8dcca4ff03041f1527d82ea42da93dc1ed149549e67958ffca4ef07ac08481a482df05bc08281a4a4eb16d47a9c45b1ea549ce0f681a4a2c307ac8b05271865a4742937c5a3080540e624c81dd207149b62a6854f0d1549ae2cf82d0a4d3498c1ae5073837e073c839835ca4cf0e0c69fc5e91a7d47ee2b9856f09c938262e1850a84b309641434d7f9bfe382420b8d7e9c2b47ec70a8e0509ce380a56bca5b14be11744fc470f8e1e2b5a56dc45708962b6a932cdc1083a36ea931c1c10551498601e837287f70114108808e82570dac1c1812b07f50ace2ca82b287f7110c1fd84e4a4bf0a3c04e828688c7049c2ef846308851e1630d8784a243077424684b88ee3079c89044558b9e115408c857b01960fa43b8843aa4bb0d142e887a29e473c8c7d151158f9237d413a8d4a8b2717a488a43f78b262fda1b3c05d06ce1ab435583f72239496e28382168bf711342fd4d0f892e1f6a3bfc1170efe427a389c2710ad61c4c687419582c60ccc0ca4fcf89263f3a86ac0c1034d1fbe04a87eea0fb12c483e4c2385ca08ba38dc0c121a916962d282bc8baf1ccc24c861902c64164199910f22123d7c61185d50bae1c6a8b6c4f722d949661a281170ded495e20f841d1b4949560e181d102b52f1e34a816509262f1a886c0cb221911ee25c908d08f5465e3179196a4a716bc32d52518946197a927c57d0d3a404490d524d8d3a41e490d524b89da0822430c1e110c1492627884eb09ea3c7a70bc4eb1c2d491e27584f51e2d132e26984cb0a7d491626c84d10a7d484e1009212a48700d40c380b4a0931ed43d34e9d83c207944dd4dada092346c0c58d4083ef09fc902405f83ee017a1dac3b521c536a674e8dad082a36a274ec42d082e3a7283ac4ed181a41d48a3524189320774803523fa4363dcc8f450a7891e1f523c2c491214d1dee2ef843e8dc71e143bd417d8dc604f20bcc17d02f148f60f5815a997b05fc31a83228fa732f420b8c8e8beb1f4c2fa523b89a2138c2e3523989fa171a0bcc1790055411e0bf9046a46f127423f46318c5a18c427251b3802246ca919c4ad095248ca652c7651949378e2138cc28ecb00e4917876506e50ee61348de2812f12b425480970a960ee291ac4ad0952129c5b44b67895a12ac2538b66a4671d7c35687690e9e0ecc0018372a45f12b4254922ea46312b42548545076144fe25684ab227d48be04a83b2a45b1ab488e522b80ba0df28e1c4a3238548a62a283b6a44f118c041522589320ce460a4f299e5208c22d3c5e50889168e2d385a30d15488e2f0868b0b4e111a6fec4111bf9382e20a8e0a9b03109c2168d808a3f147c117459d8b3a166c345522183b20cec05781948c8b185c2478644a43f04140868ffaa0e31a840f4907106b5176e2ee85db09c948762bd858ca04b079481280da90c304642e7869b06b61d14372877d0f9a218487c84190bed486629b9218a4371a748d252198a76189a041c5df0889020604180010101485e7438e8d083639b2292c5250d153c4620784271e214856885802b1ff60194154521383fe0aaa908c36d06d20f8a907c1e506b1483608481a8a417409406c520980763d9c7aacf5501fd2e3e2808b8f0aed47de2cf83fc9a73)))) (q (q (ReplayFast.packedGroup 6 0x2374296807d08e203e440a890d0b2e245a238c36b1cde33d402e83691cca11c4412882f237615ec0f491de88e30dac1b483a70a5a11c437ac1e5247d1b0e361807e88e345f44bb407d86d6175c7378cf500ba0da473283a70a7a2374296857d0b1e1eec3e68471106e01f437a84f50be511c6296857d0b1e1ee47bf836d1ce60dbc73c8c471886138426784dd09ae493c7ca89a30e6e23d4124894b208e26442388f510b92173c8c389848e6f0da47328267228608446f746f58b92173c8c388268baf0dac1b483a70a5a231440788cd116e1a742cbd21b0af64042242cdcf082e3c2a1f9c93b21da263a1bcc345068e241208ec963023a25bc1f991a112be0de405380f912ce242c41080c9004a13740f38b8701b2123436988851efe03047ca826111d6092424243f386f2029c4b3882101f2242c2438b8712c50de64b18967104203e44858379090e2e1c08e896f07e612744af43f3904203e44b381e7121615f4243901307e61a747c89079023a45ec2738f490f163dfc2cb85131f2a151c3c1896f0fee0d7c2518f63110a186c3c344859f5224fa1bcc967023a25bc8d0921112be156c244837887e720840f389670d3a03e4485857d019204744b787f706be121c8098f9122f62e643c5879120f2139c2888f7f0ede1e0c79e8f95206a036c049854b005a3d8c2b584a3093a1eb4442895f06ce1e120c8c4491a7504761f9896303222214243848b02390fce4b1869301f2242c41080c903ce12e43c88f3d07e6029c06c43f392c61a4c41081e709721e2c7bf80f912160fcc2ad89670aca3e5447588b5048e0844146447f83ce417425c43f392ce258c1f9848706f10fce4b18191110a49f44af848b06f303e4485857d054a20820c8c96307e606444b5868f06f203e4485834706da0dbc25381dd093211fc25b878b0f261e8c887928287e703e41f9890a88ff114422e895d2162216a1f9c57d12cd06464b1849903ba1a4c1b6836f0322411c49f816306660fcc4ae844b096e1e34375902b05fe216a0c8c96312be06441f9895c832312640ee86930896304484684b6822b17248cf40f981f211fc0c884850dea21d42eb848705f2045c0ef834505a6007c26b836b06da0dbc7fe88dd05ea19c43378673045e45a483982a9088e031446284a709721e2c3b786bd119a22dc45c88bd11aa40d423981148deb0bdc374c2f51089121607c82e505ea22a2170c2e1045d0bbe49882ef10cd0a960f39012832303e423f85d7090e064437a82a5090a416c1b5836f0dd225fc4ab893b134e032c1a1816321da263c4d7869d18791ba6374873712620bb44624737866618640ec903917fa474c2ad878d048e1bac14580a703291ba682d892305da22b2242c2a50dea416c2eb81d9090e007c26b836d06de0b4c1a281170e6e1ba44a1894b095a032c5fe878b0d7a05740b28947090a19bc33d82f506ba08bc93146e9822e0d140ec848702c60ccc37489770d26116479d8f7b01aa429472a46e98666058c08b834503b212b406592590d7a06ec3f186e90e6a065482c80a7048e0a2c2ad91090d221a4c4cf473783b225fc4ab89a7095a032c0b192590f2e3e444d742a58bae0a9406582f710b90a9637a85d7054a0bdc1728852854b1cdc82d82a502c60bdc42b4737894e12b44bb42a5854a1e5c17b887117fa219a152c34505a6416c0ec84e1003e133c26e84d706d60dbc39b86f70222048417a822f109a0bdc42b885f20b2111c12386810549213643890b1131d1bd62eb81d909c2133c26e84d70dea23bc48184ad0196228c17688e311ea2ff43cb88e724b20c0442648e786da0dbc0b2816311e2411c47348a38dea228a3e4c863208e215a37ac5d7015e060401280170186076424384cf09ba15dc37a8d4b0aca25fc06580d91e7a1e447c889a68deb02bc4bd89af219a267a0c8c0f908fe064417a88c50bae060401280170186121c61182f51ff21a940ec801f09ae0b941ae86f5045e07043e482a90af2404c4664c2385ea228a37ac57f1199064607c86a506ba06fc82f905b08fe175c0ec848709c2133c26e84d706d60dbc79580a7093a1bd42538c230322218c435885707e2188c34e857b1f220d0c79b419181fa11640c846f583b225dc4a58867095a032c1a18163209e1bd48474f2b81f2417c2ba8f2b051d413e1b5836f022e046480bc93121da2612795c0290302005c0878f2a9e6f217c3c584470b921e7a795c36906de0b2c7ba4c2386d60dbc4a1897712e621741f880fd08b225c48ab90ed1251175e41788330bae0be441b4a4b8aca442240cc81921da209a2ebcc23103a0d0c34e84871496201c0ee882509721e343e386eb0f261e2c2bd84ad05220d7c40782ed1032175c2e8883b0f461274311882a98471a742438a4b100e077441284b90f2615ec2568c23101e0bb492e881898470dbc1b6904710560c2424386170c3e186c41d82e510321a740ee84b90f1e1f34397835f20be200c22e915720ca02dc84f80f70a2614c46674a4b904a12b4243836d06de0b9440c834505f220dc34c85d1106615ec376878b0f3e184c8b4882b0c2e128c41d46ed8d323344259880308a242c4413447f81f211fc376494f8e5e43ca376c2f5101d11fe07c86ed08fd237646e89a30d3a26aa46ec6970d32267a3e0cf3f21f90aae79682aa8ddb0bd400f84d71846) (q (ReplayFast.packedGroup 6 0x24d42e88623094e1224177c343035a1e7c3c584b2835f237405b81af132225cc25385b9068606b41b5836f0af60bbc3cf861d0c420bcc44581dd02c63f4c3cb83f101f20474489905f019a218c61e9259086d0fc60d68ff085e715ec3fd863705e606b48e487970e961e443de81e906be0d648ef858f065214bc2988f6285df06b43c58fd323920bcc44541af91ba0d0c05b81ad06d60dbc254862302da0fc442d88ad0f3e1e8c3a087810b1a24c4876898507de43e421d81af05de47a408e458d8952237445680b710b61e8c3c0866d035a11ec4c2882f107e42c443381df24b111ee1f7910087e323741f883f58c4612a41a180b70fda122440a85d107ea1e7c3c586ec87eb15ec41243f182da188c1a181e707e202dc0d6921b0f161e0c0f384a90c6e122423d847907ea1aec3fc858d0ba21e7c2bd89708b1b06b490d87910f7a1e2c0f3835f0ffe1e7c2c6917b0b9a15142988f63247e22a407c87f68d7706b490d87970f16079c1b5836f0d761ffc3cf85c9088e044437b80cb10311ffe2bd88188d7706b490d878b03ce17443cf857b0afa243491f80f88c3f15ec2c0891a8b730dac1b785cf0ba210da2d9cf4d228d02de35d89a3094e1ffc0d6835f1356237405b85b90f161e447bf876f1e7a1ef42d9879f0c3e247441b81e71f2a4444064924f0a8e036c273850f0a6a25f43d28f350d5a1e642e9911c8c3f268c2dc89ab0f2e1d2c07c81e923d116ce2dc87910f7a3cf43c5876f134616cc4cb8489135602dc3ff835f0c2e187c30d889501f225f441b91e121fa30545c0917b04f614442738f62912b24742d989970c46254c2dc89ab13461ffc41b81ad06be22a408d46bb86820d1c07c891c8b73268c2d98997091223740d684b28b6716cc94288948b67268c91b89b1092a0dbc1b6904712a6186423489ab016e23743ff81ad06be0da41b581dd1fa60ccc0b1878b0f1a401c84b8f7b0e661dbc37585b90b6615942ae9059104211c40498419085a0e7c76d8ecf1d8e25f41f386ba916b1f6c08e42db905e20fc25488d50e5a1af445a82db02da0ab4869894a916b223c46a882f02ca20fc35e48878f1e1cbc3c58807116a22dc35e80cb110d22de0ae816d11023eac85d82ad213e21f245ac341068e03e443d43f386d60dbc2e783f29153079c92648a386da0dbc3cf910f0c2e2332444c4e1099e137426b836b06de173c2e8885f21da214a43ac1e71fbd21be17b811c90b70dac1b785cf0ba2405a426c4ab0952260241fc0cb12ed1f261b6836f0f9120861998fe890330dac1b7892921da25c240ac36b06de20623fec16920150ac634c81ad06d60dbc2fb82b107e717441f947f786d60dbc48290ed121d1e161b5836f0b9e17443fe4437930243b44964431835a490480381e3107d06b64548449086e06b2179d005023906b640a81ad05e6269a0d6c815035a1e143fb888f10ea0da41b791a113220fbc2488ed90842170478742f3835a10c43c288150fee223c43a836f12b20bcc41084091d69205622588748fef10c40d6836906de49f43fb8981130a122440a8f251b7621162068ed8902b042421847f7821206b493e836906de112c792899107de36dc20f8ed88f0b216c42246d38af647fa218c785109a26121c3c4071b6d06b61ec86d3089206b4225838708621164437438788ae26320d6c6d308920e1c0d6878589c2133c26e84d7109a116442f41ad8da611240d688a30a7a112c2248387117106b6182811d08920e1c369848706d20dbc0d681910b82263c8498339065a22244a281eb1ffd1b4e22481ad130a10de1c38431102a268a0d6c1ad05960da41b784371cfe108473142f386721e120d6c8b7116a22a446a87f7095611241b4836b074e0f5c03a882f12ee032c0d689a710ba48dc0ec884d132211340b289a305e6036c49886d302421af20d6c0cb11aa22b43fb84ab090e1a44473888f093e21344c8844d07de185c4d182f3126217643cf87a30da61cfc0d680da91cf032c0ec88e701f2409c60048e783b2032c45684e1099e137426b8917216a036c47a86d31efe40ec14d48d586820d1c07c8916916f1fdc225899e916b22a445a83d7116d23364c89047129522de27084cf004a137426b828f11ea098479848b5915220bc07c89770a5a45f2456c57b12ed22a622587f690671a742bd883291470da41b5814f074d22162768c588fef11243fb8874906720cc3d1486f88ae21ba43ac98508ae263426e84d7099e138422c82ff10bd2116422898c90bb128c447485b889611344d1484d8896113c433484588ae2612419c793224110de1b4836b0812102c21b8ecc90430da41b5836f1d4a10dc750481588b6219a407c57d12f51fde21883870fee21bc22b88668fef11241c3845b08b2268a0c9c1db02ca064a2ebc6170d2a1922218c36b06de10c22cbc36906de165c940841308523b5a2cbc36906de36e46e2840f1b9911c61b48e650b2e0dbc2388e788b2f175c16785968f7705cc18f459786de36742cb84171cf10fe625584a907f107d60fa84f30a8a43dc10542358eb608d23c3ced7082636e23c2c30502391cde03e836f029e37122ebd1e50b2f0da47324471882a3a1a05bc57b12f901f61b58369074e175c29e852d06de237403e899f106626ac8d281e70f1e1f3405b893521da329c4c4407d86d60da41d385d70a7a) (ReplayFast.packedGroup 6 0x122493b87c880f7007c91b807b023f047c24484971115047e4478491132101ee00f9237016e06b403d811f11aa216c433882f111e264441f816902ca076425482e9126211ec09086f2823f06b434c870d1fa6079c403407b856201ec00f923702da0fbc08f87c885630ac41f9816886bf007c91b816d128e215c1f790b1128908c63e68777016e06b41af823080f701ec0b483ab07e7200c0f381ad0dd2047491f886a875701ec158d0b105f622e20b4c16910cd01ee3c7877d016e06b42e7843b024201ec43382e9126108c62f98433085e1444275803d1fb501ee03d816d0f92007c91b811f85f622f203dc0b70d3206b43c7877d0b9e10ec0d9878b0f0611dc23c85490c3608c4158842d016e16dc0d6878f0efa173c21d811f087210d43e6802906d2005c1b785fb0a2201ec7fa8737021d01ee00f863706be0dbc23383a102a6371c67383d707b200cc03d8bf71b9234843a785570f3202bc3f8437980661b0a158c36f06d2398a118c1ad016e173c3c787cd02fb1a642fb40cd81fa05f200fc01f134e08c405b85b50d1e007c2dc84ad09c2133c2e3816d06d60db41b7894b11aa216c8238991091e191406687d911460f9421b83d71e0d08c600f816d06da0dbc118848f119908c611880b70b6a1a3c00f816d035a0db41b7894b10b6411c4c886170c92184c3ef4231816e007c2dc84ad0c76235439f4169a1622612066cef707ae3be200fc01f035a0ac402fc4951931007e35d81ad016e0ac424a84310f1e1f340b6801f00be248a00fc1ad016e0ac424a84310f1e1f3400f805f8ba2465200fc36f06da411c0d680b705621254218878d0f8e0fcc34c892d0c2e1914324855b003e03e419c833710fa238c06085de803f138426785c707e602dc34c82b1035a1254218878d0f8e191430b878b0ede1e3c3bb87930f2e16e4256801f06be135c1b5836f06f208c44828581019a41ec79a87a3075a0eac2e485cf0b96173449590b1088e214c08881e30dee11cc0b4842f0866388c278803d00bd0ac61f980b7035a0dbc1b6816d12ae411c4cd848908621e3c3e682b087e706b405b85b506de0db40b68957208e266c24484310f161dbc3c7877d0f2e0fcc34c85b9095a0dac41d89af03ce032c2bd903508ea24ec876898f07de43e4174887088eb06b41a2847b0f3e263c23a90b124b221c22dcc0b70b7216d44bf45b982da02dc0d6836d06de25fc4a189770d1e411c2538495086225cc3c7878b0f1a1e4c30b877d0f9a1e0c3e386450b7220642e783ef087606cc80545b98d1e06b41a285d10be61e8c2c4897a8b1b105477945318ba2467221bc36906da0dbc7698efb082a3c0a218c69909650fd62e885f685df09847d4424986d60dbc4a290ed124506be33c865a82db05b421b80b70a62223c3f680f9004a0c2426e8265023a16d427084cf035e171c0148369002e0dbc1248e3f1c76105c6c782f7021d092621b80b70a62223c3f680f910f604742da89590c32138426781af0b8e0c240d6802906d2005c1b5836f049211c417b810f08ce10c4876830b057a36a474d416d82da49f43c0816d24fa02dc298868f0c32138426781af0b8e0c240d68029004a13742da84950fda19b407c82bd04ca3a7c720830b0c921bb43f0416d890e127c2c6866d016e14c43478343035a0dac1b78781094e1fb407c82ef0b9217442dc8447120a05b408881271112078c25b878b0d7a24d406483f485df121c30f84a70d1e1864177461f8fda03e430f880f12191fb630c81e924e11e0629880b70c320d0c4c884a90e7f267c42d868f035a22b43d086138f9a46522c6c66d0a6202dc0d6858d130a216c4c8893108f61b8c853458d8a6202dc2da84e1099e06bc2e384dd06d2135c1b7858d0c260cc4523885f021236ca376c793096519b61b5836f21da213405b85310d1e186427084cf035e171c1a1836d0b6a19b44c2885b1322429c1f7873f1dfa3bd43d183e512ed19b629880b70b6a0dac1b790ed05a61a3c30c858d130205b4309833123a219240f487d901f21ccc82987f68c2714c430c80b7035a11c4233866d23a2079c413458d8a6202dc3f6858d0c2619b6196886e8c271fb430c91d103ce20aa2c6c531016e16d40d6846710c6291c2384531835e269c0d78437113614c405b83f30686129c34c8613133612243f6898f0b1a1e2c3cf897f0af626ba309c1af086e4a1444d458d8e1a078c85888708a630db41b786130c4645a44cd443789c2133c0d785c7061202dc0d68029004a13740b184370a62269c34c81dd096e1e2c3cb874b0b1a19b407c811d04ca1bb415e87811fc60bdc438478186d20dbc188830f1c6638dc20a8e348ddb19b435dc2e5023919b605b81af086e269c0ee81ad0d3214c425b87970e9618822c6c699094e0fcc1a1879f0b1a248407c86218656408a2c6c58112fd14c624b89a6886f06044ac8333016e060427084cf035e171c0148369002e0dbc2da8437021e36ca21bc4e1099e06bc2e380b7086e0da419985b506de36ca21bc619016e1a3c19985b50c921f8437780f51fd621ba0d7d237035d0fc61b4836d0aea49fa179c1e123d106be05b81ad06d60dbc46e81af133e26543f68489131243b449a82f309661e3c3e683f101f2246c2c0897a87e317440d68fb10bee0ca419585af11f2470c44942f386d60dbc3f6898921da))) (q (ReplayFast.packedGroup 6 0x49e093922684e70804718422782fe04860ff820122160a8c3398778815b1a840f4807b02fe07fc100910b054615e406280ad2086029c46481fd040247fc2ad91190512227a056c17f221608040ff82a30392031433d8579104609cc418407b815a12dc65d812102fe12dc37a81e906a210dc40d807b07d102b625b81e902421a740bf81fd03fe080488582a30af2031422880ad2086408c8ff80a70e921d1c2ad8f310dae1ef414488ed1f0a468c2c740ad840605fc885867b040207fc15181c9064e07f4056821b850e0f6c8e740ad86a205fc21d8475015a086c053822707ae3cb2228c20302fe442c33d820103fe0a8c0e48327018a15e425b83510242208c40d827306520fa623d881084e707a4139883908f220141f48451102215948ff445181820a221f4c55b07ae0f0c6198483105109ce84990230e921dcc1f483a909124564414422786a205fc23a843711ca0cb447f84a305f611b432f421b819607a406c8f3d0e8e06aa056c35102fe07f410080ad221a089c194833708ea09c413b8d27086e255425183d51bc2106c6ee40ad8af607a434e81fd03fe080405687c30ac609ec13c82732046375c3a487470dae1dcc3de8f851702163c10d845108a61eaa25bc1210d3a0bd40bf910b0d021cc4248c4b712490486418812105ea2592090c17f09220c24885897906a20484196832b087226b48e3889088f7101c23d44b783fa07fc17d82fd10b225a422e90e519a201d43c782450f9a4732155c1ff0402128c8e380c1055511b62e085fc8243032c0f381ff0402442c15186810af219ec0e481cf0e6224cc35083412046424c65d8749090e11243b983eb07d20ddc1d484450906261c4c985d9024211b2248c20303fe080488582a30cf646c44a642d7862e0b5416b8f9e890b1724171447b903e206c195880488f312648494477865a239223ac43708e623a4441832f127911ce239887706562392239c329066a21fa238c8e912da0cc449e443b91da0ca44a0443991ee2594194894c886f080c100831f0642072433d921288630794369442f865a483a1f9c6e30fa90dae084916082ff0dac0bf88df075707f4100836d07b638c21b6c1fd0402436a1b5c17f11be0eac4848329066e241c1b5891e86b307f41008287050a156c0538fce831f156c144417f86da05fc0c791c310f1063e0bf836b120e0db41d5890912321a7c10181fd03b6058c19582d101ea0d643a486ef031e029c8e7417f923e0fcc43c83ab1212076c833874b02fe24521f9c3f3123d101e06091ce87e710bc483861907562424196836d12321a7c10181fd07e60b44084884f03c20d5c3a187c70c96125448a436d87562424203891f06da0ce41968879085e241a1b6c919080e247c2d783ab12121a7c1b68879085e241c1f986190c8e1f8c3a5835703ca204a1b6c407123e16bc1d5890906da244421b843086db0eac4848919080e247c2d7869f0232241c30c836d0c9210de3f1874b180110c624985d6885f080c10087ba880f07f41008575050d0fce0fe82010ab6030414643f18406390a1d5c2f511490dbe3488a4a86db126448a417f83ba12643cb9060823305fc08c436b840608047ee436988ba04f21afc69b20490d560f18459097504f62e881170dca1cbc3e6813d213e17dc07a90f485df0c8c18f855518590b6e2608c128563144c2768534849313e42758df28463367492b8d9e835b1a04339861083233fd43ee81910909041e34a810706a905b6210840b1db105a620e841b080e3b720a0c4910936125c5ba411f9b5a351a08ec1dd03b607644f841198406080431a832681f31a7c80c4017802e03e417c811c81f303e446282fd002d03e60d69070819b176423d40b7882239b203ec3d9034101ee1948cae805319ec32d402586820594845401f8d2612da00bc36f06da0334823807d00f600940f180b70d32129c099801f035a00a41b4801706d603e408787851116047c386878f0f9a17dc7fa846721da21f408b888681f3033400f90d3055a18ac1b7836d208e01ec01281e3016e06b407c919b023224b43a484890f261c3208cc0cd02e6007c8698025094649ec0d5811c81f3078c34c85d1022e1b9a066c07d00f600940f180b70d3204cc00f816d035a0dac1b78881019a48dc251894709121c343c786e50f9a04f407a859708ce10d478a8249088e1744338867924a617da03ec0b7004a1a6403d807d2006033603d816d022e0464124407d803e18ac1b780b7004a1a6403d8133035a0dac06690c720060cd4088847108ce111c338807c819b007c315811d0d4a01f605b80250d3201ec099801f035a0dac1b78fd30f1e1f348018141022201d403e8467088e17242fb85af2315009603d801f035a23548279237132220bc0ef883f019a05a407c816d1296007c01284dd111e21741f882ee82d320bc41f807b03be007c91b899102da252c315904f016e23540d6869b019a223c8cd893105b6433a066c4a9019901ee00f923702da02dc0d6802509ba0da41b5836d06de01ec25183f102d21fd44a58947103a215c1af82630d3212240f390b11df63bcc76c8e3d0e1a25142a5878f0f16173c3be8783087606cc23c861b046210b40848dc682d301ec00f84a302e605a493b886682d3007c03d84a307e2009426e8fa904c203e41a888b5003e01ec251817302da) (q (ReplayFast.packedGroup 6 0x5c3134297802e1982092c0170249048e00b81228253005c094402b802e00aa14ac01709c90a4e0708595199d0a260f2835a84e70cc41b7416d883a05b2127c339178d093601b916c849713e470b421b83d23a72101c1e523d107f63508f9882bb005c148807b1ff504661a28dd0822707747f0411183f6044a011c1d72055007633c82e2802b008c08c900503fa080410d801507e2057400e807b068e080c0ff8201102223dc47480c90afa079434f90291c4a386c6158741062a0c5c35e82d70f3e044424288e082bb007400a807b040241fa00ec0150406080408c8fdd00f607f440d832711ca253400e893d085e38c41b68e2503ca156c1f083cf049a092c3698e4f076a3942090cd3704d234a200ac0230232401400a401d823240140114015802a259409088b0802b080c10081191fba01ec00a801d05f60bf44368835135225440ef857d065223ec12791e8804f164c233401d802a008c101820102323f7445588d1065217048e1889e802b009c22480150406080408c8fdd003a22ac0118329080e227a00ec69b03fa0bec00e815d100207848f48745027a0b9c40b415d80f603240fe81ff21fe0d7a090c2fd05f61144101820102323f740fe8961127a207c42c89690242063c0ae8924831f1174668813d0f1d05764b0807b0192129c2be8347040607fc2c980ad05e2256c90d8969187a173c144878a804f009c00a815d12c2048445882e70921057608c820304023f7403d81fd03fe057412282fb05fa0b9c03a845123d21d143a486e50e5e1b5c0c7827305260a544a4882d10ca4344185909e852b01ec22e874d10010a4e03d874d106909ce10181ff040238ac7248e1f06160b544a490e910a9063e4288937125e205c22e923e82bb080c10081191fba22ac34f807b03fa080419488c11016227c0f48312804f2594464801d933a0bec43481e90d4207f417e82e7035626a449983690e89005601182030232138c013801d03fa0054296815d0d4617047f982d102120bf43078403011e11440c7829304e622c2149cd31133909ce0f9807a831f080c0fe820119ea37bc7158e491cf23a1c01884f707710576296807b248a0bec228815d031e07cc1018023040204647ee91c30871057692282fb0a5a063c2d7924505f61144296815d248a0bec296807b08a229340f9c57d01f105762fc815c831f01ec4b0881f12ca28f4927415d80f6268441a924f1351048635086990d3a259417c89a88047008c08c857523fa008e0908203040204647ee807b03fe008c472887711e6058c0ee81f307e2386c18b829505260574470818f11d20bb444f415d80f60a4c14a84a7068e0b5c44f86a102b907ce253887703ba080c10081191fba23940b1807b068e07f4239830b062223a482f82f9109223ec34c845d05ca23842e8813d0efe0a5c3d0418f894e01ec1a3820303fe1a8481187490e8206ec21b879e804704840fe8023002a0eac134826f018634a20aec2f511d1048608c8023002a04840ae86a503de0c9c0618877004e080400a8e251a6e061c0878d8882bb0484101820102323f7419388e908e63892090c12104ce080c10081191fba008c00a80c3031e34da090c267040201ec0fe8023002a030c6958121111a2014448857d0d3a421c7ca4121865e0db208cc11907b604840fe8272823304641b6812082330464090826703e6080c1008337067611c43dd8882823320e4090807b03e625b410081190d72255208cc1f312da079403d80c90242099c1a38203004607fc100801502320c7c19081731332057449c80c3112e12a419a80af1a66353c16a902f06a5093e3a387bd0e921b5c03d81fd040247841278c1882ff0c640bf831a840f00c4103412183e6080c1008359024223fc16c843b06720c7c0b9887685b3048447f835905b2138c26884df09b20d5c17d917686af0b9c0f083570e8a0bf447d869503fa238422d813c8243048416c442f83fa3792090c2fb05fa101c090435983e623a4193c1fd0402086a16cc1f311620c9c03d8347040607fc10088d911560d6434a880b1c3630ac7128e43019207942178295062a1d243a081bb221e044416c85c905c6229a228d1ed12c2078c42c443b88ee23a221bc5c923590d6646c832d11550c9e46c820304020c7c0b981f306b20c9a1f4c599186a31621acc8b1067221ca193c1f3113e080c100831f02e6046445888bb10e61a540ed83588643080c0ff820106420c7c33c90ac8627473c14380a70ab641a2155c45d168907ce17a81f2844f07b480041f3844e099c460807b03fa080440588c911b2079c2be81f311560aac43981ed06262e1c12790128627121c24588bb02ea4352155c61903fa0804199849902c62e94810824f8ab6029c14641f38fe601ec10181f304021eec08d8bfd10e5089e0fe84d109be08042bb8e31113d063e43f80af103505fe1278514824307f491d8fb280f701ec0bf818f024225820c7c22702fe01ec4ba81fd0402063c885882d0af226740f2910d1bbe47fa0c7c22700f625d4479882d03ca26742bd910d23fe029c0c7422780f605fc21b8949044e2584194832d065623cc4d282ab111901ee113807a815b138c10184d109be07fc26c859305d20bac4c1407b82fe02b403d88b1086e22ac194832d0656227c46c82ab10e50a26189879e815b01ec05682271161) (ReplayFast.packedGroup 6 0x37946a082791cb5191660b90df175d18ce08b913b21e504ae5e2812b0b5118be319862f037118c62378f788c4f2aec30c8aea89ff13fc7c046258d321a3c5bd44f989ea13e47908e188ab319e42ac461f89ba15da2acc5590635186e2b8856d063512be1d784ae8c2713b4904431380320c4a2fdc407035917e60ee81d913a917ce214842d1c25179e21485208bcb14842168fcc8a9f153c31782948627003c18945e3a0fa179414a45df93e227bc4f9906f1371176e0f189b88bb33e941f145d781d63d3a2e6c423084a107c774431b8bce178c14a42bd863605e60bc848284c7098c26d82bc852f15c414b45c38aa20a522c1c58305e2324413140d38142034a2dcc1eb034116de31585b684bb0274177825c8a4f0d8c1b28eb085c3149c1704297852e15da2dbc5c10b4b1a8c32c431380360c620e0c1c90382069214bc313052d14ce352926889d713ac29945a3a1b210de05084368b3b0b9c8a445978c7a190c72e458f8a8a3d6a2bcc03b0479158e2a387128aaf0c6c241454999a23dcc0d5453ba2e246fa036c06d00d2074a29bc3d11d591496022925a8a4314842928dcb084e36da292c40f08223702290d1eb1ba5145622d904489cb028c0e944e383da3ffa270c39107421112035c4f30411002e005806a89bf002c84c442f801610ba193c00b064d10de005843689bb002c93644d9801649ba0a4c00b0291135e00585a489a3002c91144cf801646e225bc00b0b4512c6005859c895f002c794446f80162ea2202c00b21c103ae00580ea85db002c17643c980163d5a1d7c00b1f690c9600587e885af002c7c4429780160b5a136c00b052d07fe005868a83a7002c0e941f981fa3d4a0e2c1c508b2321a0e2ca130896285a06ec00b03fe1934328856d1f6a0a52052cfab0b8d002e0e280a5001603741d1826d1972105c1928c4f03f20f645e0426d838a0374052917322ea332c2168bdc839b0ce484941c580160c9462783d9074602941b884d1081210148b983c8814b12dc0528c8301bb0e8400540a589a20c9462784b7014a0f645dc40a5814a07e41d1800a814b12dc0528405190502961d7800b838a2fa406e8b8b00160e7c26b400b971600c406e800b014a31545e7846f02a613647dd40a58c1e0e6464e8bd28017133c06e8b8b039a0c946278c21064a313c8c9803109623d7413c87070dbe1b3c0528181016a002c07f813308ce17ac3078c5508de41da052c325189e0f441928c4f095e412c7ae87030f5e13cc1369031183a15140528c7a89b317ac83b44d7841a315206ec0dd1891124638086b1045503765c580dd0962291417d84908817133429f40dd8816071406e8c0722e60b345fc840d179d037633a868301ba0b34308839509a1037633a8683179e04ec202839501ba1842205c6750d0616bc308839508151346202840b19262f9420491751981102e202842108162f4c8ba8c7e894b00c483b423780622e1206ecc5501ba08dc8a741c5838a073619283d7189d071616584cf038a0b240e681a10949133e19283d9189d12961928c4f0cfa19d425784a4896f0c941e88c4e894309e48a142378fae00c411b4491896212167eb8adb15d109b61368f4288f713f4303846b84763f421f4c30b07d10fbe16085ac879f14e414a43258cfa124433a8487064a19721e4c1f917790c962429173064a11ec2429173064a10a420d8bd9184e32e2192c3d30826103c19284910aea12141f784af18d631ec5e9846b059e2fc41e483db17710f2613a818d14cd0c962488575090a0fbc33e81cd014a0f3c1e48325183a31ac5e98bb9058e09bc0c68a6318c5121633a867d090e1244242865689230fbc2578141092212242478a84892312bc0a08a83092a2a02242c4a1090a45d4248842b179d12465f2842909211286208840f09230f4c64944859982109c23dc3d318fd11e602c892688ef032c2bd85650db111d601d907688e30214015446d892a122458b43ef839a121c0e281a708da0fbc5b780a7095e1254244844b16d611c40f380cb08ea11cc25d44758d321a845bb82f916ad11ce3c88f3d06fd0fbe0e68487038a069c060847507de11cc1ea840f18d50fbe25884af16220fbc58a447388da11d42398487038a07340d28331091e19f40e684af16960b04191447588da121c0e281cd034a45d40d380c118da11d41ea83c507b631fc5d98643163a09dc213918e88eb12bc5ba8641059a3302239c4b1095e2dcc1f78b7488e312544fb446d890e07140e681a70cfa19d41ed865c88a707a48ff445188ae3f4a227c4030b3e189432d443b946627f419689fe88731764880443780220064051808f02aa34f2217c0412131101e2e185bd05290fce22b845914610fc61f8845708b2286a1f8ca1708b62ba21dcc45b08b22db21dac0af21950eae6e68f251b750dfe0f380d886df1bac910406f944628942278b1080d701bc03541b98a7614dc14a41a3862e068a00ed19b056a049400e413f837204fa1b6c175094249da19ac33521250da60f391d086bf3db47d5435983ce3f921abd16306fd0d4e3148658864f148429240cd87e6033200bc01723f50c8600b90b88637005c3184179802e05e218cc01724290c5e00b9084862b005c90c4313802e176a188c017243d040600b810085e3005c7ce42ed802e3f0216cc0170fd50b5e00b8f8a85ab))))) (q (q (q (ReplayFast.packedGroup 6 0x38c436f91e68a431794290842b0bcd17a66ca840f1b3517866ea85e10bd10ac635286ec82af0ac427681568bc337545b884291e351776351865a856b0ad48f745cda17e29122bbcd6b030e373218cd1d3156d003e1d0800f0592011e1cb8045859634e2007c047051e0e5c1d18577008e0e841c885cd0a4a0b248fa81ad008a0044068808f0632018c00780830cc201ba2e6c391074215dc02386470a120c6c2e682f90bfe17042de82c3059a01bc04190bf038e06fc65e81a114e6116437345cd808e191c28485771a72010c0478063010601ba2d3c6790cde18422bbc3970aed168e008808f00c22faa2bbc0470aee0a3c16582c909ad15de1d08577008e191c8f380470c8e17f22bbc2c90a4a34e22a5cdf5228639aa284d0ef23cd135e1d08d388817135420544c983920a9a1ffc40f1e150cb61968aba8717485c1c58e65084e3a021fdc5cd228636042f98d8483ef393c72e842d1b25011e0fb826707a60e8402382cb059a479c1eb82e1024b365420f8e66808f0e841e98047059234e2023c3a30742011c0d6839107a6034400881f704ce04948f382850aa20fec02182c1011e0c64031826501060c2465e83ff0a96450c2108df687f70e841e98d388717108420e8e6685c3450c2118d78852f495c11884251d1907de1d1804707220e841e9898b002a0e2c2e086a30e5206b417086850bba07dc2a882968717034400a804705d60e441d083d3131647c47dc81f70aa244a42d184070bf60c840218d3883ef17ac0fb86951a52376462f8de6864b18143614313899a15da170c2eb00ca0b841928fb90e5213248da422d9dbe450c70741f79a9237cc7178124808f011c4c583fb00c601140fb82bf05920b2c7e380d1002200541d183a107a60f0c1168293948a0a4a116cbc51f96005a056c67306424592023c047045a15d42b982670022034400a83a10722479c0568043011e018c1898bc514890c4e00b85a7148902b613391e71a7229142e391330bc1011e11680ad0022135c2a880d1002a0e2c023839b07ba023c031850905823efc7fe92790ce60c4a284c77d002e1cc45e282d1148a1c74284477d89aa169c5228f4f0a111cc62b9801722f22f1452285099b3a3a042098e788a070bc4154422d815a004426b82e501a2005486c8ca30a12140c2b886a5045a407493482b905e1140e5f685030a021b661eb92068a13010c16083190ce619ec63244d7850a0e841e981210ef108b63528011064a1cc435280d106921424889822d064a416c26b864d05a117a6776842b1dc915be6f28b7f1c9d152e6a18de7006e152a18dcde52286393a189c31322c9049673491431be502b61d083a3015903460098fbc815b0c1c0688015015a049428082cb05860a142a8831b19ae099c2f442df9d7636c42158eb8824b0054068856f060e15cc18d80ad04ce004409287a10db20b7c15a82b722ca0a542c283910a551b6600a831b19ae17a6047804723cd02b60688307015a15cc2b78307148a04c418d84e081a30c1c1a6898b0bd2186c06882c3171e16fc06e85930db103462f480d08c3737bc6a282751ca909366f78d451caa09d48f340d1931603446f78d451d0e39547158121006e09348f3870707ba1b3c5f18e808bd30c1c056834d0bd215b430d85710f421df4328864d0b7e07fc5228f3317551df64c5830701a20b7c090877d198917a64c58307069a1aa43d585010aee2fb426e81210bd233123d5c98b01a204842fe40d18022262c183834d0b46328c15a82d100861e84047868101a1152e6f38e45110a398a149ce731c3e39947158e831d0e36747248e5506ca152c923851305251a5634a8e5f1cd2350c28891da8d2b1a548a147a18086023c1608cd683f3075c0fc40dd8ae20372012c1db00491e16347927487eb1a6c1fa4321a2160c8216cc01505b1012e13e804a8c4b1a5c312478183ba3dda228c69908a1021e0458087002a00aa1d7c219075d1dfe25590b2898b12a44194025895200921b3c4c506cd1df69338baa8ef317f48f3469596fe1a520ccc19d033210ba149c30b0525049600a830706360c1c0088015008a3f1c0928216802300447c6444b8896479a325c64b1ca91d366f38e6b04f2350a2e6c74d0b9a49923a6cedf1dc610ac6dc45e78826179c76e45e18bc210fa076c0ed03a51d0e3a18fc906720cac560474394c2295452b473f95d6285c5648fb714b51cde39b8cfe8bcb3f342f28fe70a411cde75e8df920ea3aca075c0eb09b1178e2f181fe8dcf1b9c51047318c56328a389c33315f91bb631481fe8dd341c458d465d8cf6197228ac1d70a291b9e515832d143d1b8e1968afe821b0414086802a8dbf0c1c5d58cc48897112c58d844d1621112e22b844b1625042e085810300551b665478a9b140e218454943af84520eba0fac36503e9123e2478b1483230b4420081908d8717fc36146d38a02171a135ce391aae09ac6fc46c389ba101a35dc497092a298235ccaf1143a2b3c4308adc896312c42e346959a86379c1358e268d1712245414217857e0b8a007c00f0032424410b4125824a048c1834683899213542e3467d8aaa07fa33acaeb19762b3a336cbaf18ae09e45f346619e4646f47d1465788762812325ce8504ee37ba23ac51308e909be60b826917cd048686d812104ea09bc6ed464584ce44a43224647a22a) (q (ReplayFast.packedGroup 6 0x3b2140c2670ee1089605b82f505ca0f5c17c857504ce03d43b881ff8d0a179a0e2c6bb0bcd06b623984b2825f1a1c2d6412d9cc639b42088e6681a7478c20991f281a300cc01e8ce0816f1e1413f8267016e034406986730d1219ec34081ff08be18242f5855123aa0f0c1eb9199213a1dc41fe87ba81a702dc33986890cf61a0406881ff0aea1e1413f80d30ae60f5c29191990b8e481c160859c81a702dc3c2827f0a460912068c3c30f0a09fc05b829f048a161412a867b0d0215d4100826707ae005c06885eb01a611241c6860908ca117c0979125206e2eec1f740d38b0a1a2419281ac81a302dc2c287850402005c1eb857304fe0a7c12a86810aea1544140824500c603442ce85ab05821482031c26722660b34892874300c5034612280d301a20c1a069c2b7025902de05b80d307ae099c3c2827f0ee215cc2ba857906360894304860d08be13540fe81c4844b1aa4258920309aa054c3208aeb159e2bc42a48a1c83fb100434a82d0838b10442138e62825f1d0c39f87a30e6d034e133878504fe02dc8f383d70ae60e9c2ba87850aa20a0413f82010af2034c17f81c50706101c0a040d38d520fc424284b1070e0346906867c816f1e142ba82fb05fa0b9c25b838d08921aa413f8245043208a42a8820104ce156c23380d10ae60f5c25885e3025e005c11280d306361dc405b843d09aa1b647e1847d0c82074c0ea81fd0c4913566fb84d1a28639b20fec1fd20e212545b08b2d0d7e177a05bc6e7016e398a097c2190452135409784d081a31aa413f8245043208a42a882810402099c12a82230ae60f5c00b85e309a218b4797831b0ee203445a844b785fa1e1413f8245043208a42ba8201074e14a4354857307ae005c25884b702d116761688153004d01c62ce80708f0b0f6c3c247a1882a394a3c2c7850f41155e7d68bbb09aa155a3ddc16d07fe198483a87aba286397a3d1ccbb092e125453d47a1850a1e1e16486d88f0b0b2c142421f843e09123bec3d703511dc66f891431ccd07fe0ff83a68d1715f43d146258d162cd42be8b7a89bb287450a848b142d0b8e31286930d3a2df20ffc4dd23aa07fa014c673005106be33881ae825b34fc171812d19911cc604780828e3b17c48fc46ed88de3eba36fc1871add1b0e12584f709da3bb2345c68b16ba477c5b0468ba0e21a2a330c6c30cc21bb234ac4b71f5905b678886de82d305a40b6467d8d2a1d0c33e46958e861a52376cdfd1c0d1b9e8a186608dbf3b6c2088eec8d87384c7058e008be73c6c77284151e190ffe6888d030822342a0b4c16907fe109c2f943ff82d20ffc771467d8cfa106c20e8eae8cfb3aec2138ea6881319c433e432d95d60cb4564416d9e1205b477484091e1d1a5675c8ec108423aa2345c7c316f5009e01383068d0b122424a849715ca2bc411380ec8cfb19e434085e28cc3109c2078e0c8caf0bfc00746118cf21a0434285e28bf70ba400745f388223b5a29dc53b225d100e8df926b0805179e57489d5142e2ac457581df0f09126e24d8a5a86d318641b443b583ce0ed22d1d12f0c6a46fa272c4971931028605084e48af330bc5bf8be68ab3004c65540bd817a02ec0914145828a069626790a880fb01f40d2454f961a41c458e4503963a2d741948b4e89c32a5c8388a8e89bf397472d863d1cad11d65bf8d28889727344ed89d9136a275434781e3031d10ee4e88cbb13a910164e889bd0672276a1e4d12b0cfa1ea21d5c9df20e227821c3c3830a9e178a16dc37305b613aa195c4f118263e3a020cb510626117402043138876195c51f832b1471010653a8040809f013c90242e1a16e2962149d0fb216d08b650d8a17136a27e45088771015e1f0210bc4431489085605e802a833b141c7c041998ada0a520c8c4fd0a7d05061eb838a821f06fc7e540ed94c2296c4fc853114a503a68f4835b16b22de2068c141092a1a2a020c041168e0ccc5b1408f9e4a023c20f8386811f3c9442283aa810708b46bf91430f0d01be8388b0880cf136c18940639fb2450c7548daf08263a92030c57d0af629ba00ec01d1aca062c68f404194ea29e200ec18d030e36ea007c3a3001d00461148bcb18a211d45f3400f87420044007804101a20304087800f07b20e5c00e800f0082023c033806301060714149401187420042022c64b23cd00460078011219203b40cd806100a20112030c01d0022003c864804101da06740cd81bd011e0184074806700c6020c00a83d507b6382403785a3232e140c17782c3032103b60078041011e018c033801d010603b40e28c4481db003c020808f00c6018400890c9080a03a45f58067003a020c1e4819907aa0f6c022806f9c6201bc14940e9801e01047e2401d872e0072032c0e901d90076007801d0692085403282cb09ad0196007806504ce0e841ec83db078a0c6c8f3854b05c2379c6ca8e610af2399a032c01d001e0104047806100ca018c00890c91ffa07b433884050b460e841ed84e11c62112a00ec01d001e0c1c1a682159f7e01040cb819b09bd00760078041011e0c1c0318065002a00742f382170506085413e8681078a15622f3c01d04ce0e840078041011e019c1838bab0bcb29148f342939b3a39942148e80803b0e840078041011e019c1838bab00ca004400a90c9003a0f6c1e285a30bca0b2c15f82928bcb) (ReplayFast.packedGroup 6 0x1cc013806f0ca202140568225038607448c14085804e01cc037808b002e14940448085029e193432a8501002a16fc1e183db0ada05e414a8fef23ee1cc4047861a815b01cc0378027002e0e9c328864d0a02005416685bf24aa02b2013c073004e005c00a800f060e0d3404385010c9a19442df86ed074e02b6193819880e7022c5c7806f802e0502013c2f70116009c1ed83d7002e0b9416582cd0352063430d811f15ad009e17b8086802f0f6c056812107ae005c0a984610786022c224811f035208bc039864d0b7e0b2c84e806f23ee2dfc6be4017802e0c1c1a682c30b7e03740134121815a1a940f780170caa0d740ea90050892156c0bd40ad84fe022c03391f1015a054c5c78072815b022c224855b015a1404125812102ed05ee166817a84ff0b241658072846b1aec24d8aea8403393c6c984291cad05ee08f817a82db18648d5412b9cf6105474640838402020c330812b02da1b9c6058f67094a41d437f84c11d8a357c11a8ec68403198409585f320ea3b242c68ef681e70c5c07941ff840207fa13ac69108ed09a613483e8811f1124047426b86920ac212bc6450cd9092e10085c282ff199c0bf423183b240f2116c36306ad07fe2c191b6838b0d143bf41a795c61234574418d949e063454d40b7949a02dc2bd83b91486115c520418f89f60f3a043c3d307ae005c1c5406f84ea379a027c087099a3eb200cc7a11c9d005e056806f00320f5c1c983a107b6005c224855b05ea013c0bb811f045a43ec0bd418d951a2a5c50385f9031d02b60c6806f003211242ad801507ae0e4c1c6839f07b602b417281a70ae21a9401481af0cb60b542958219054208c45468a9720de281a0d3c2e505422a342258a97149e2a6c50381d9031f1a640c740ad87b60e7c1c9818d001e02b20c6c2f500dd05ee52d82e114b905de54c8a07152e0a4c548407387ae0e4c903406f87b60f5c1c9806f0592481a037c39307ae00642248063054208bc18d817722861dc40c68d42803301bc00c807305ea0a0a039c019011609fc12b401987b60f4c0378467011609fc17281ed089200541eb83a1071a43741138fa703523cb4797816f034e092c07a817b003201cc0d78ca3043207140ff8d2f04d509fe17a806e82f70f5c1c682271e5e092c223406f811601bc1ed817b04af013c3be417b80de003c233843503020f5c1c9838d073e0f0c7be827f052e450c6a18e61012a05ea037c3db00de0b243be406f85ce022c23384350302112400a83d707260e841c6839f21ba06a41228105058201bc110802b0122095c150c27f052f2dfc13ace4f04ea350a13fcde71bee109c6f84257810605dc0bdcc0b2286082437f87070d5a1b3c05a8cdd1abe44746b341778ee213542138de680df08642ad817b02420eac12b817716b21afc0378b1882f705ec86c91f12289095e579907115e9092e7e180670d4a113a0d3c317034d08c65368b0f1636278c58f81d9216d08be5328a6914d61bd44df41c593922a6c5038a8d03be18ca0bdc55102f6415a0d1ca2120e22892078c0f11ee905de0bb8b0b0dea2c6a0bbcb7920e22d7a0aac08908e1051e3388610825f079c4e1412b87fe3412076c29704623a1c2158e8081170f4c0314087977605d42ab40838d86092c70384e91c05018e031801701060bdc007408385ea018e151854d002e15d403180830b0e09b43414083802e0f5c1d0838a80c715cc151801505e2021c2de80170106053c2b982a3002a0bc404385a10112167c04680850b0a15d41eb85fb045e051c344808b01e605dc1658062810f0a8c2c28017010602140e2815907ae15cc044801507860af40a783db02aa068c34090bd011a0bc43448575010e022c076827f057619f2076c017010605641eb814f04ce0fea045c015005610dc07640878b0a19ec34082a1229604ba041c5730546005c00a82f1038a003c11c812b07ae021c2cf85bd001e08fc1d08267148a0b34041408787ae0a8c00b800f0472021c045823f0ae60054178826707420fec08282568547005c1d082b707ae15cc00b857504da050415182f70d5244cc2588c2f1e4a3112151c141002e0b2c13685730aea099c00782f50d520a8c25842b787ae0b341c54285a38205a2136c2fd0cad095e33d868105824762043c08b010e095c07641c58722005a0aed137041104ae045815d0b52095c04340b7949a071451e401787b602dc1cf801705f202dc00b857502563ebc13682c90d0634e2136c26705ee0fc48f3412b85ea005e05b839f002d014e3178322802f005c05b86070281005e00b8575016e3ebc3418140802f02dc29e8053028202dc12082850aa215d405b8015048213ec1338539002e166c29c86a9054609b2029c2fb016e090414282570282154400a84fb04ce14e400b859b002a0b34029812b0bc90a8e6178281a2862f9a112c64d0c61071610d87c2816f0f6c05b82f70159057616c85a901db057415140ad815a02e61658786815b02dc17282f505f215d40568ab515d2286c08b82e301720f5c892811f14bd02e607a83f1220502b60e280b705ca0bd4112805301da3ff40f684e3017203bc05640ed8aea0f5c17c826701da0a020e2c0b70ae615d41eb822503890a7e5788ae90932297a0e2c2f505ca1c5c1d382f9240e1c5c34185c708ce44cc7b5859b088d03b60e2831b0316))) (q (ReplayFast.packedGroup 6 0x924685839307a2344c20f8d148493345c27392610eb21b442148d1507b20f0466f82491a1a09ec04a906c83170cac0c581871ae10cae6ad81891d7d0bbe0fd8ccf065e3d8a006c0e103f61cac006815100ba0b4c38b8ea08097012c1f142df9cc233c46a18365012a151413e904885671ed413ec6e10da209f2154c03d06c23c7c78e8d1917ee0f641e087591aee3c1c37086d1012a09f607f800d00ee02c2124c1871a990906120818b03123562120c6df1d7900d601a8240847f0e5411f4241805e00f466e423f85960b24109c39f1a7107fe34e81ac808f33bc09d8e54804f0b2411f8027008d06ae0ed8c0881db062c0c38d7280a30b7c212841f1d81001e0c38c28800b06bc00282c91b450016003800506e20b2c164804b8782481a003c005077e0b246ca40058ab6001c0768fa10592366416480ed1b2a0b2c1648da500a218fc02585450842460416582c91b4a13bc028863f009615142b587ad0eb648c400382bf1a3a348c002839f1a4903b616582c907a20e4c076400787b207fa002c3610b2a07ec31f84ef0a8a307c1258f630f5a1ec4286850f0eb61edc2dd84150bde14bc0d58003000a001c1db82b3068a0c3c3f2916e83ff0f1416582c91b4a07fc2a283d5042507fe16582c91b4a0afc0ff85951b5609041ea8da684830b2c16484271b4907fe02582cb0592369427780510c7e15ac3d887b703fe09042ad865f04fa240447e8f630b760f542f0852f164109061208f8283ff0b2c1e282c91b4a014415f83d50c7e13bc0ff82130ac60c2c6d384271b55084e6da84271b8507fe6c684271b1501461648d9280970b246c982670096014416582c91b4a18fc13d82bf1b22346c6ca81fb0b2a13fc7c08da106ae07fc0138ce283ff00cc12484271b3e0f341958d9880970b2c1648da50c7e09ec1c38267057e08cc1208213047e36446718da11a36361c0fd8595013a144c02581ff071636541ef81c117d60aa40b982ee871700cc12484ea870f0b246c982711b1109261b084ef0abe2fdc3a787550f321edc124432b8a8a0caa1c1cce91a3210b468443758afa0a721abcd9d06ea10846ca40c389e6030a0a2c4f306ad02b60418144803f125400f407380e602b2097c1e9025d0b6e38786b88357139c16d40e9835603a21aec4490b99014e00a8052834b020c0d24227893e0304113401f83c6116400f4357812a3d742c7854504f20a4c2499030857b0174018822504163dbc83a82bd03be1bfc34b8c4124590c9e02e86af22390c960d4822e84ff056454e41778056002c0948b8d04fd056626f817702b10c8e72b8e4b061638b218ec19f0cbd090e1e2804e801f090c0074083859a316c1ea8c2f0842311420a8083187e054c7ac408387aa30bc166808286330e6c122431787c2005a171c46d091e2c72157c61d055e428a0b6c16d0852108c740416d9b3a106c6cf40ef83d600542dc80ef02aa3ce2083c16d020d02f600a80bc829f053c6df4157806e055a170c57b08a50b6682087be85ab029c14740b59eba1c1c36786ff0eb600dc2a28095076e40c405a8469231908ae204843e829b451c1159167223a11548af4145829a051215ec4ed0922303215dc4ed00ba089215bc0931e821b343d79155016a0ccc7a1406d80da147a158d01f1f290a8e4dd8a3b145e4344524421b84360d6a150c08b051d0a5e329864f0b8211bc29f412d825a03048e182cf03dd04b62ba80c1051d04ae02d822480df04b4037812a852700dc89c9188850700dc0188cda84ff111422086710cf2120c26c426f8af615f4597422f94d208bc22b8a6d04de0bfc4fd426f94d21164117c22f05ea293a134c2690d3a43aa134cae70d2e2ba2131c54704a5057627b815c849b19cc32e424b89de1c9435b87230f5e131c3e28567049314bc2dd4225806245320f7c4a3035106be1e98016834f2b2c64c8ae68333295c18c8ace831f063c8788576831f36c46aa81891d7106363748b0a82f70f649034179887a175a0bbc6410b2e3a4a0acce8b0c7e3a320a7c1871ad10506339867b0cb104860d38a5e81e7025491440a389f23e1a032c0a300ca0c7413140dda492037477684ef1dd5037627384e91ddd033633b909a8187151c13440b98b1218e2039c21b00e502b610d80ad03be27c205bc49309322b7a056c21b00e628ea046ca95152e122c54e406795ee326457c4017815a005c033823f011a0bd417e855b07b602dc12640ad8742019a047c2491bce13b4734408784de30a2033c067010e02e400b85bf0c9a194428080150ada063c14a83af0489022623a8d4280cf022c033801705fa1b4c043c01705f60bf4043408596062bdc58280cd15f901ce0f385da8053005401580f30185005e00b8029002a183c30386010c16021418a8072810b13ec045861f185e31142108c5a8053005c01485c10116005c01485ff0c0a140416585790c3d01ce1eb85dc8053005c17f802880df109c2078e7e8053005c01480730e520f5c0d74029802e0e3422f80730d46003c2f5878707ae00a432d867f03fa0f0c1ed806e80e70f5c1c583d700e630bc041cc5b084e312a039c08b00ce005c22f83c307ae01cc33d909d07fa1834301861f0a0a0e341ed800f0bd601ba039c08b002e1834301861f0a0a0e3422f83d707860f6c00785eb03fa01be1508082804f05640074017802e) (q (ReplayFast.packedGroup 6 0x8ce62e822d188e08cc63a8c5d083a0f4464d4233988e17c427785b3227d08b6116823318ba13d43b281af046e32cc21383c1199908de27a876500723e3c3a786ad227e32541e08427193508b61198039035e08b41cf83a1193e334c5d08f8f1eca081a116cc5d09ea1d94116423398ba13d43b2838d18ba08b6210822b078232a204bcc1b012e31e2115c4211bc508a6213842d17bd081e25684ab245507f6108828683f7080c8d38b8083eb00ec7aa820a82e3079490540ef8b7205c407741db8aca404a0d5c69b0bea06aa0ebc4f31fd9074e11781db03b2277a0bbc5af0cbd001e00381768143001c05041d1800e0a5a0e6c007045501b6003806c80cb001c0324179800e05e20e5c00703f903ae00380ea838b001c257400b800e002a0e1c007085d052600381488343001c267418f800e1c9a0c5c00705d905f600382d682f7001c0e94157800e065c086819b001505462059238829f395c2148e4e82730ab42d780f500c503fe6bc8d971b42338c01782bc81db1ea42ec40e19be609dc74740dd83ae418a06bd09f07ea0ab42d78062819b16fc2e28294816712640e640b18c8e047c192406b8ca601ac0588cf119ee10a467140b18ca633dc0358ce3083e0e4c67a406b99de194467c82cf19d609dc035914319e101ae31b865119f20b3c67584f319de09dc03587030f5e1c441df8cf281230b240bd408788c21002001c30b09e6190c2a3833f0e721cf47a5870504a6000c105408380761cea031c00505a1012e1a3868a806f095418f81c905b100be27984ed1d1d009e064837e80230d9404a86b2800f0014017806307363114008845b0096316c0178063073631145f3803717960b0c612802718a213b40709209083e001c62583df175d018e5f38011004e314427685eb045208641a68349171209141838133046d009e01b8bcb005e07441a581c303960d240318c45185244d41ce8b8902b604ec189802707c20f7c0664027806e072c0e1804b18b600bc89a8bcb058630940708be704522ebc12b8027000e024441e8206804f095c5d78037005e0d2c0e181cb069e44d48b28026802300dc5e5804b18b600bc0e181cb0022181c6149135073a2e241cc81d10696070c1a48c45230604ec5014011806e0042025cbe7006e2f2c01d802f0452012c6288513010630fc8988c250b2a10ac62583dd07be315c12b81f5078e30ea041c03708322f2a025c04b188a018e1cc802e809700dc2128bca806f0b3462d8be70106095c031804b18a22ebc01b8229010e1c746224087805e08a410c834d0692054c18c830680c708a40258c5101062ebc2f5815680970e5401740358ba205f2017c035185e0d2c0e181cb069e30a460b91511876012c82b912b04be315c5d7854109e209ec017827b06960d241648be7052640c419c871280a3018c147404b800a018c16a8bac806b091c6178005010e0a02017c1a1004f08bc003c00717950076234904a801b091c1454005801a0014216802e801b00bc002842b001a0f5473383d9001b08fc002804b001a090400e83d11d550076002823f0482061c1e88d66801b012c01780050592003400e839307a210940c7401d805e02c431f8005030e13a415f82c9003a35440fd80e10b2a0f046b083650a8a0bbc12585130a22054469a8d5f05a60aca006c04b0162009c0028051006a3aa46a9802f057e3a542ca800501c207ec0138cfd09d20f0475183650a8a02548558e210466003437e84250a223a9c1c68ea080a3001416582c900a102c60d78005031614dc00281af03160b241e8814e809700bc0d7800505960b2402580b107260efc1e8865f035202cc2128f12816718fc53f8a87138e2a1421280cb03fe02cc77f40b187a2395a025c02f047e009c0d78005057e0b2c06e8035009633f474a8ead1d563aa46a9842503f603842ca8ea707820e3475185271d42151404a851104fa1bf2025c005004e00d40d782cb047e037401782bf009635446b38cdd1aca0f046b4863f084a358c2ca80e103f635841c683650a8a357c125805d0a2231cc0a8879d098e1bec116830f061a1ebc36e876107ce0f942b380ff223a162c09c81c4809700140138035005e08fc0d782bf05960b240258eeb070632346478ee71d3207ec07083c11daa0d9404a827d0ec61094770838d1d96017419391670d561ad41f384190d961b6c35b80b101fe31cc0a880d7026a0c3437984388097001401780b304f606bc1658027006a0afc164804b07823a5c0fd80e105bd02ce13d8545012a1e9c8409242805f0b2c0768e6d000a10a41658e8d059639741658005035e08fc15f8e4d03f6038412480ed01ba0cac930875906ae009c1e08d4d24c21d4435887590da21b243a786ad06c200bc0c382a904fa108c13d8417012a02cc780838d029a3bc21abc361005e3b0c6ba8429030e3c6c13e809507823c12195c2cb01da39b41ec82cb1d1a10a400242b384661c5a076c1af059603b4002839307a23c6420f8f1c81db001416582b306560f541e880ec86570f5416582b3000a35740c483d11d810ace00282cb05920acc028c39307a20142159c2b305960f4474642b387aa06bc16584870cbe190c0028249057e393407081fb047e0b240d48899083e190c0178393077e3c5c6b68f0109ce09ec04a82b30e210926165823f004e06bc0028d011a32) (ReplayFast.packedGroup 6 0x38a2072ce3101ce03942098d7881cf104c6d140e589e6030c6c88d9300063622061c0e303e9025e6f88e7b1d1638b472b80c31c95012e009812d00160b3c0ce81ee8027012c00580130caa025a025c3db00250006000804a8173000405c40d380024022067c00124b1027e00081188137000437c4083800206ea038c0010d79008600086f6803700043cf4013801604b404f809b0132128c0c080d30586001416681c10026033c88f82010042006c73540218c6e00a427880710042367a038c429228635e2014cda308523a2a009c4a300160b34002809f002600a48a18e110852360a014c099025a002c04f80d3030218dc2d790d70946026c16182cd038208ec11c801300521ea42a080051c2a15ac3d987b50eae1c241048cbf24c23382014c0051c2a0a9c038820101fe10a4010cdf10646020a009c2390476128c00582cd000a0b0c04f812d05f6034c04d8099002a06040098e6b0036027488f82210429006e71382011c8a379c0018e668027001470a800b059a3c542e082c3025a17f40098021003600a40728e051dc23424775820908ce0e3437f8435245a3b2a072c00b000a0b0c096818101ca03b47138e451bce1dc4001831a81cb001470a800b0c6e15041dd856b23ee1eb43da84350d5a1c241048ced1c0637fc88e838d1bf5034e00582c321a5027e04d8099014e128c841800b0b82435c80282fb00e604b42d782c3000a0b3417390d31c6207041008fa50792447c66a868d019e086404f844901a6177c08080e516a62d6c0738b5482032cfc5a18b4101cf032c24481ac81cb17442fb87d10f961e4c39684bb21e628ea069c0e920e20ca43a28a35169a253c59e409f8c9605b4092409b87aa0266251800b012f0b340d4402b998a479a005c1af24a1002606985e923c500060158001023e00240c380010012327c04b800b041a2fca004c00b001202641c68bfa81332dfc11b400b8016047c0048099045208b45ed409984a60004124800104520e342148bd4812f0024623800107420e345ca402b871e00aa004c0090846002a015c001186d002e000811f046e061a004c11f0012092c004811f036e002c0cd802b2366052c1648389012e2fbc5c8876d00621c2408f83db209a323a015c11f037a012400a8253013200ac073809b0796081a04cc1b7071206dc107809b0b3e0e147d6400b801206dc08f823f002a026404f81970016040204fc009047e005408f80490892026409182c9036e083c0d2826704a6027c5f7809b078a08ac1ed859f1f5a445c0738c790eb6323c00387ad09e606c4388409f88924614107409b8482083a04cc11f041e026404f809b031e0b1c8ae825707be025c63e80e518c1095e25684a9095612045b2423f823e08fc05d91b2847f06dc11f8389041e047c02491c1048331f41638c6101ca08aa11fc1b7023e08ce00a8156840f120491a41b78002047c0c3c3d518e9002611f811f07b2061a000c00118a644fc10381b7023e0f641e28008845b10a412042078002095c645825f227d000612b800104561d9c3ae82328003047c1e283d9036e0004004c207001232a2103c75f0ed212b42549233097e0ec2004c41b1959000608f83c5095a12a4255820706fa0dec0048001097a0dcc3a7875b07660e8c5cb41b784ae06dc1168b91040e097e3af87690457047c1ed83c50456323a116c1b704ae047c1ed83c5191e31e491887670eba44fc1d28c8a836f08b43af86ad0ed21d3c12f90e3036e09f4918827a84fb083c5f082cf180509ee871820f04f62fd41678bd684f70f1408f425f895a12a493084bf09e20ec40db811f078a32ca12bc3d5023d094e1ec811e846744fc1198c8a84970f545e8424187b2330a116c3a1073e08b20dbc3db023d061e211841b17bd047e25484a7095a2da411f8bcd030e047c1eb83c104820dc45d887d3082e13c46524187823e12741eb83c1036e08fc1208bb1095a129c12589f5015e450c1298257030e108c6374257847e09045d88bd717c213c43b24253894e12b45b3820f08c2117c520913301fa141c5e4411f895a129c0db8a7d047e047a0dbc4a9094e12b45b4823f04ad06c625384ad041e167c2d7866b036e06c433281751eda29f41298b4881cb1dd4072425386661bc2120cbb1047e090412984ad0952129c5b48257893e06a2129cbd1095a129c53e818718d1090611f83d1048107360e6877b174d09060d48bb107a2090412581891899092e25684a714f9090612083bf17ae48bc3b3875d040e0e245ea424184820e5c5c1424187a20e5c5cf841f07262e7211fc2cd041d08ce10383a3172108b689f8207174108a6167820e81cb166407283f8841f08a4107822d18ba0f441c98bc3083a2efa114c3d5041f08b40d78c5d046608fc1148bb7191e32142158bd105922fbc12086ff041e31a2120c75b078a08ae9188c78845308fc11981af18ba109c114822b199a0b245ff82410dfe1ab41038249871a326a120c20f18e108fe11f8b910466321462e841d0742320211fc23318ba109c11583a1173d025e04f809d012d08ce11683d9176108b61168233072630c2119c22d035e31741198cc7191e0e241ca8ca119a644fc27485f10b6508ce11684ad095608cc11f8c31072a0e5c64f8ba100ba0df43af876922b60efc658423f87120e3c6454233845a08cc11bc3891861)))) (q (q (ReplayFast.packedGroup 6 0x7f412c8247054607cc1f9404d8bfa38c4323809d009a0432093c0f90c0e043e17a84ca81f3181c07c8a4505ea0e7c3038151002a03340878f928243147428c826b06b903e616681050c0e03e407fc0150c0e0e7c06685390a3a439c52240f989fa44cc18980ff1b25018607c826f0356018208fc00505410416166839f072a0e3c082810d87b20262082c015059a001430381af073e13f40f79133039a2914284403d807a35ea078c6290da903864de89d50932276a00cc0191cb9034e1239170813305b404c8e6680bf045c069403781c203c4565803715ce32d402f40f181c2275c01b8a1903be0be400682e515663adc57340ef85f20032070c0e115962bbc0018a5d006e2b9c65a818881c30be40068aef000629745738497006e286407e82ab022e0b94559403795ce03bc570848913ae079c17b8acb006e2bbc17f800d0e1a115c2da878f0f9a0fd41748ab2806f00dc07040ef806e29740ba849f24ed00de01b8ad905fe00342e789d703b203bc5778ba315cd03be573905f006e2b6417f800d089a125c0d3403795ce00dc22b80e585fe003201bc03715de417c5658ae7092e3fdc3cb874b13ae076417f80e8806f2b9c01b87810f2e1d2c17b8c01159500de5738693092e275c0ec88cb118e115c0068463024e2b4c1bb80cb173203942b4858115322af455382eb04aa14ec01b40e589320482070c00314b902ee7bf912d053501be0d080f080db15ec34e90c280d3492c5da91071b79014e08480ee809f12543ed40459632013c022822e809f013c58c4045892e0112027c00316421254022c045144e1f6c17b8b08808b2a6458c8045163e152417a8b08808b2c6422c907105f22c2201fcc011faa40ca003c0c1000d005e2f8815c800f01141e282c9002e00fc1ed810505fa00540cf81970336042402485fd148a38c404e8006808b0b2401f83db07aa011200bc0170336065c08481c3007e303c05d8232802f02ec01f80150092005c300804f071e198a027c017007e181c1ea8015033e090c0b4401787aa005c0278053059202ec0cd8197033e01247fe84cb0ce601a403682c1059a0414190927901c20994143406985ca013e084803f033e0b3418381af063a013c07240538176099c1ed82c91c62014c2658261017601241ed82c9007e00540cb819b0c9601a4188817a80a700540cb811f0f5206e415c805280d304240948a44809f00540cd8bab026206840ab403f807e042423383d5007e182400a819f078a013c037403f88be03040cb82c1007e0974164819f062e38c403482cd05ea0382034c2c10336065c00a8049017604a40bd82c902120414086818b00d2164c183839f048900fe0248015032e066c188817b017604a2019c033007e33aa07ac0a701e901ee01f807a80cb07240324125839e04920a7c271056d02e62c580b881d30d440744065837a0192092c1bf02f10036574800d15d904861da8bfd036a0dbc3c6400d82422bc40be8a5f001a053c54d400d82fa297c0908af1053e049455f8aed13b218640b1833320422e94053855b001a474a092c8cf11a605f4090829f04ce05bc55489d9024a2bb20b7c12102fa416c0b74121835a2b340c7819d153605f40d88b9b02421f6a0d8c18f033a2bb44ec817d14be234c4678aa90236125c7c841ad93b2063c0ce8a9b0c562bb446988cf20b62aa408d8f91090e12d20cec18f15da05f452f819d090e048481683a915aa2764057901b201e43f20cecaed02fa297c0ee89d9015e3e4419a878d0f222b343758f3d20be036450d81b523b9063e576817d14be2afc24b819d15360cbc0c7419d82fa297c24b8abf15da27647c887970e9606743108acc833b05f452f8497157e2bb44ec8f910f1a1bac2ba816320be286c8ee80a7000a0a3a0c7c57f13b106263508fd30f2e1d2c10d417d95da05f456681871536000c57883370aca0b8456a417d95da05f44ec81e7030e2a6c0c480a704ea2b520c4c9d9092a07b40c38a9b1ec20cc47fe8abf0cde325a0c3c00501820a820bec00315e105be5788acd14be2ba491289d8829f0cec0ee84990aca076c3349038824b046c7c8411f8aa615540be40398072302c676802d1a590466133914281cf039c3cc41018d361a5c58440ff881a394a07ac0f5090e062419240b187a202c2078c0a10519026e04d871f053503b6078806281d704bc08e8a7681cf172c30a85b10d1e006c63340d1807e034201ec03d007632da058c28f016103960ac82da81c700ec13b823c81c3197c13f40c3821248f201cc039006600fc66c409982da365420f8e6480f700c4672404b8ab24642014c03103ad004e79f921a80170a4403d82f08007000c1ed80988007002c166800b0946004c2e08003200a0264025812d07aa00bc035814f0052025e6f884291bcd00a613b80291cd501ae6bc8da304ee364a017c5fd09c1000e04c831700160b0c86982e906da04240f58133013217040258013025a16bc31b8181012e194c78a81c102de068420180031f4a1ea45f584d309961c5c7dc806b01ca00bc6bc84131be100be01780e304ee03840618da281c739646c980c381c6184a017c02f018603fa072cded1ca639f4738803104ee3da204bc00b0586434c1b6810903d604cc04c804b025a0604251824d2106070407583c9000738c404b80e51bda394c73e8e470006) (q (ReplayFast.packedGroup 6 0x1a5c0c0806d0e86033c5638629093a2b0c841865f08ae032c2bd8061173216bc2df83a906ee42748b590bd07da283c07e8432819f00dc4e88f910f161e0c0368ab722de0fb4311834303ce007c34b8ac308ae1f54065857b173213148d48ac506ee0452036c1af004201b4048409d81aa01c409a80df08f1024e01081af13a2007c048806d156e024c0018369159d024e01081af012201b455b8247006e274452b8199092e3e443c58733207e2b1c24e8e5680db091c010801f13a200dc12a8aa108ae04da010c06b151d007e564803713a222cc45780e5141e01b455b80210302116404e8acf092a007c3c687c704e6024c3cb813f13a2039450781df001a033c1758aae812706d40b3816b0026024c087402180da2adc04e8acf01ca283c45788b313a200dc52b87431592058c34884990041027600c800c80db003404e806d159e1a8c2e081af06a501b604e80e501e62b2431a8a0f13a200dc8a98ac30752116403640f3806e27445648691013a11a452b8bfd09321e2c3c8876f1e7a1ef45618061243a16445c090fd01e615843b386b1228d02760a2809d159d05160d785b7001902760728a0f006e2744564869d06aa1e2c3c1876f158e122422c81df115e2b0c03090b718ee16445c083ad09ce01e48a3809d0f4904fe0658ac282772cac516803515420b9c59241378562486a057c0fd092e1c343c786e501ba00dc4e6869d015e042a098c137026226ea09ccbfd0f1a1f1c375878b0e66126430c8333180a208409c8f96826f0bd44da4131937204c468789b2826301ac0c389b6825f032c2bd869f03ca0d043a487410e8e1b5c3b987bd1f0a0fac90e80770a2215842ae879b0a6a18543d2801b0d5a174c1c04129890e05da010c02101ee044a05cc3472436493c3c7878b01721f347a240fb81820daa010cf910f1a1bac0f3802101f62082093c2550123024414541218afa12648bd40bb872e135a04bc04500d706bc09080bb07aa001403580ff07b2025c1004121824202ea04bc277012d048e0d780fe823b3dfc3998085810a0dd208cc1e106b61d14372813f204904460eb91430a8a398205ac7ab1bd1024614382cb07aa0242019c033016a03fc08882cd09a20efc1e88e77028a3a32088c0b5050603fc2798cdb04161c1c3ab83930f12350a05ac20501fe09e41c9808880670e4c07f803319e200c405a8e670c7a04447308f6904ee393a088c3a901fe00cc05a8e6719e200c410284ef078a350c3a68f5d0dfe1c1c38084110d5a1b1c358839f071a39a472f814d0a2d02d601980ff07b2350c025c0b507823982019c0330222067c08c804a822308143239142806703fc277842702220814019820b0e0e1d5c3c48cf6822303fc13b8e5681ff047473580ff072e33e207fc0050222191c2a580ff077e39d207fcdf501fe3a3c60687070d9e152c0888d4b00620f4474587ef1cb504461ea81111be903fe1ca80fe8243001c02482c904ce3d1c718411d800a2dfc6fa411196fe39aa07fc0ff073e3a1207fce6b001e108474940eb82920482061cdf51bca18fc6fb40999f0a45f415d81fa812700b403b9122810b016c2a38093005a01fc49386c10d8a3d2c3cc814f055e098a010c4991f221e343e386eb0f161ccc3cb869306864a246028163032a18648e980a90c921654088802100e2031c04c40198b82000c06182eb035e117c17c80050d460d4c32f85b70282072c243844907b20e4c1508647003202148388a72818717040d785a501fe169a01dc69f007502f608d84b880cb06bc793405380ca030c05e805280cb03ac06080eb0212018c22482e9000a07ac00181af07b201f40ac80651c62153a075c10900c6021c0d483d11ee9004e009837e80f70474097807b01d504860f8817a821f21d490d410b8fce06d423f4105835e00141ea828e806b33443c787cd0e5e117434c8117213e00d409c910281a3000c5554021868e0324010407b83ca271201dc57d007500f6068807b0079005600a81548203005408540ff802a0c5207cc0150245033600a8294812b0d0c066401d812a44f40c085450e9e1d4c3ad87af076e007460f40d381a60a6a073ce6b0c7e39b202fc34500bd035e2ae80e681370d1c04d40cd82c6020a05ac279016902ee0028646815b140c19b86e2814b1a7c0808b0a813b1514288836309ce1e6402e83630eb61aac1b387fd2451012e056804a8133024c850825080c3406c8608f90809b078408b91cb01ad011e0648358808301ec105403b81920a240b880bb0e8100a6504924f1369003e01484fd0c0e003c17d81d10816171a014c2cd072a0e7c04c400f801e06bc1cf80050c960e548f3400f801e0b0c27e80290a720bd40828607073e16bc296803b09b61f3c0528f6d038e28045228a3d149a110c2e480608077005414a859f0b36465c0e38216805311ec00786070322146c01490af0d0500a630384cb00520c1a007c60709fa11ac303800f021e003c17a86070053005427e8a45028e054406685bf0241003e02682cd020a181c1cf800f005203fc02080471b2500a62a0800f009a0b3400281050c0e06bc1cf8ba70c6e0274133803b19c635e40148da2807704ec6758cf90076075a04ec5fd00d6011c09b813b14e64144580404d859a0b0c0828607073e03e40938a01000a06bc2968a45147a164c1838a4d009a) (ReplayFast.packedGroup 6 0x15f487d9171048e026c08b82e5156100e606488bf1186004c87d803702ca057c0b0816315be2aec65e9171009a1c847bf86d70f72036406d91110156060c0c280770d56364c37f82c51eba3792016c1810469009e009801121f600940c0800315a2032c11a905b15760ccc0b180270461009601b8139004a008482d8ab9219a009e053811e804b2ff43c887bd1e7a1e2c7bf84990d2215f40908047004e03247ca9111053a139c28991550e2a1c2c358821d0a6a174422e80b88023004c00f8003005a00e45758a5b002246bc00640118006004c016803915d6007c52d8c010e823dfc3a486ef067201ac54b88bf13aa078401b82eb1562045c029804d22e202dc56f824f007e064c0129055015603dc06380cb0021014e5758c010e92275455d809501962b4201cc01f03c200dc8f487490f26021400f803703c21a7c07084b8805b06bc00f806b000600dc01c805313aa2a5c016832c80a7007c009845920e100b60938091005a008201cc0130302000c0298675087600dc00f869f023201e465d88bf1186078481487470f7a1d243b9834100d60184568803908624434036857b227a15840978511015900e601b803913a9014e001801307e217ac01b801f03c240a43a387bd00a62bac4ea88c3117e03945684053806e078481487490f261a7c1aa404d848e09547ca8020803301ac54b400380060064026801f002600dc006830700a6296c4de8ad70de9014e00f805308ba1392029c01f035e00dc17987450e921b9437780fd0a2a06cc02982b5093a471432f82cd1b25014e0358a97000a06bc51b82d523b9013600990fb035e024c17c82e507e209a4006804f009a275456f8ab102ca03f431981f900be08642d780c9028214cc010404d85f209a487d82f9001a0b940028035139a013405780a705422a32027ca5b006a294a009ca17006e013c02989f900d6281c009905b141a01f409c8a1d0686016c00681af01260b9450a8a0b0c4617442628a1080a7061c029405b85f2013e00f8a1700b600640278a1c80b7007c50b8131006e0fc437a405380d6281a016c24721a100a6009806b0052000c11782fb003e343c54b402980260bec035801f13922a74029822f244a2a5a009c0210026016c01b806b152e281c44e88a11392079c182800d20be2a740168029045e121c046810902ea49ca02dc30100b6004c010806b00fe0064514407f8262025c512884b108e00a40018497045d016e0098021060204c404b830300d628945158847109628a424a80298afa0a940148b86805b126402d83330059016e34e80c9068e12645fe802d008e11fc3c58163015602a404e8112805b15f406482a5008e2e1c7c8855d005a1e2c7bf83750536016c7cd871900fd004e17b8012810b08d47c84029819215f47c8917b008e1e2c273852f1efe1ccc0428f948027099c010813101920bd401b8a171082210c2be807d0166006400683f10052486c0878013026e477c273852f023a1e2a059c2f5006e285c03e8021143a04c4421884104ce02cc4fc8bfd0272046c50640b3806e285c03e80210afa2874098884310820324133834703020be4113800d07e21374014810f03fe04dc8ef84e70a5e00b489380ad81ae1b2a010c0d10041013624b80fd0215008601080ad16510086067802101ce037a010c0e70266035406e80b305e61d143e6872f0dca008422d804d05ce2c9a059cb33016602ea073c2fd00410396097806c81bb2cc4068c02105fa037205dc0d10175037e06a8a2e81bb033c06a40bb81762cea059c0b31656000c6878a70816702cc06ac0d5015a04ea06ac3f320e1034605680d101762cb459c84570de903464f580bb13da115c00189c103ba27a434b802100d6277410882e713ca11443c7813d05f604c2061c1e9035e17446448129193102ee05d80c300d62772061c0bb13d602b44f380cf0262117486280c3138102ee01082f500420bec1f980bb16561bd459b40bb815a033c05d813a816b17b405a40cf85f60082061c1af0e36008205dc45720e102d62c4801a81670c0401040ad85ea0082049c49d01e1023e03580c307aa450c073831a80fb079c0f1813080432a94049801f0fb600845558003092e2942010c093003e01f400685491412023c0598a5100422a8c3ed409381260bdc50440938126272c0568a51092e00dc34e80fd03ce12e43c786e508b20372056c0d105ee282417c800d0a62024e1728a9e80fb01f400f809305fe2822049c0371396116437a407d8d4e00647fe807d1555023e0358a8a80fb294405982f9003d01b62bd876a80bb2bec5158b1d006a2c8a01cd01b15a1007600283a1003a01ac02e8393071a02d48a1851119e2303483a82bb00721bfa02ec39f19d600741c9838d011e379c6f48bf70a2201743a783f706f200e635685eb0266446c21a8466803b0e7c035801d1be60e4c019d1431cd100761cf83931cd20e7c00e8e89059e109c748401d800a06bc07f806b07420e4c1ec80330072379c6948c390eb21b441e0801d1bd5018601b801f197610ec5c08ad0805f01ac01780538212018405d805280c307ac0848003003e01ac2d7807d02ea05cc17187db163a02b40834021893e03ea00fcac9003e008424a8ace8043007c0108497025a295a00fc01f14ae061c010401f806e27447c8878f0eee024c0d781e7003e))) (q (q (ReplayFast.packedGroup 5 0x6bc1028051003100ae0d7802700d60b3400a8205011e0442013c011040a005401e904d0e0e1d5c871802680534414826402780520f6400a8e4f004e00a400a8e6701c60f1473040298052081400a806b00a2350c6ca80f50096399a014c029040a004400a803d209a1c1c3ab84f324c100a62508d1a804f00546ca4025802233c400ac3d5035e0e5400a82cd040a004412282e705f60bf403283d1003301ac32f815900b900561ea81af040a02c2005c00b07aa002c10281af058202c2005c00b05820b0c109400b80160b041618d388017005400c8011040a09140d782c30446142c01282b9019a002c12d84c920d5009600c820500220b0c160821f225e3dd2011c01f24021d0c06191c480330b0c1608d390032005616082c30029006e17b800080330b0c1608d39073e004416081af040a0b0c051806b00821c1439e824503ee0bf417a82e705f601ac16082c31eea481c076853b0b56049489785a31eda091c1848b9300e6086401081f101d6071406286a9053218dc19e8f7f0e8203a200ac001010e3dd2008c397002200640a581030286042409982050036069401481af002a0a4407f80a101122dfc3ca8e268037004400c814b0206050c10281af00de005200cc39700320044102801d00d609b43bc40198002022c38d8011003a010c10282cd05420e5c009c3d90509004603a826d00260bec17b803700d6007c008802f1392074c8f487490dae3e14548401384da0e8c000823900d600441d08397072201a437f86ad000701ac1028b7f000600aa008c3970742043410282a0800710d472f8f711c39000600882e500220be4009800d000600040c3804e80070064009801100d6006c17c80031519006e1728010800700d400640018006060411a800300022bac01b801b1582058c34e806b00461f9c053811f1539008e07e80128037000c00089db00d62a7401b8aeb0d3a235c46d8181002643ec008905b004208d405e40018302004c87d8011000600dc00089d501c2009409c89cf20b600841a3857d22fe404c01180370ac215745fe878b101a2024348863b00360b9428789cd006a17543cd4023806e004c0008025002203f4001818101c243ec4ea84590d223f4c3c686eb1042273c82d80210afa1e2c7bf8023077a06d406989d2804b01ac4e440018022004c0358001152e03bc29882e51519000601b8691002643ec0088003004a009c010857d019200b401c800115be185c1728ab1013e03ba000c0c9118643ec01b803f1576189c199800101fa4032000c333019215f41a3869100ee011c39087350fc2000414e8f5f02fd011e3778083026a208201fc0c9006e) (ReplayFast.packedGroup 4 0x3e0018d78801b000c6f8400b800637da004c073008a02940c68067034600d409e9095160d000617e82ff0001001e17a801a800706bc0358007008a000c00089c902660bfc17b802f003e074c10187490dae0264548400780060814000828f24be001c080805507aa000c00082cd040a028c0a9813300d600441128cfa800f000c0008205051e0bfc17482f7017e497c07c806b00160044031800f07aa00f403487070d8e00240ad81d50006007c102828f018202440008133006e01ac00880e916fe1d0467880071efe0134040400988920814147800b00c603041ea800300020bfc00682f7003e0ba401b856f07b200242cf80130e861014544803b0041004e001800b06be008a003c2051c2a000c00f80370d3e00341a0801100f603a43a287410e5e004c6778d091a0e008c00380b4802704ac1a08003001a089480a805700b2079416e8071155a058c52940078a8618ec0eb40038246001c008800319de09dc8a04007804a000e00180310051000e01382cd002a0bec00e80030092001c0094003802a0814013801700a20074018904d0dfe1ab411d801505f60bf41c78002802f00c400b83c50055005e013801500d600c482687030f5e0b3400c801d0782393c0198e6d0c7e1e9c2618545002e3b4200cc027059a005417382fb05fa)) (q (ReplayFast.packedGroup 2 0x4001806b0016002400f8d0f0009002e005802e8013002c117400580162a5a001c2fb0016001403582fd000617f4008400385ce0bf40058005003a003c224806b0726000c2148008801704140028003001a007416680110842002a006c005001e0414001811f08520f6400640038006379a008c0031bdd) (ReplayFast.packedGroup 0 0xe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23050 : (runProg 6 (evenMask 217) (s23050,get4 s23050 0) p23050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h42 h88 h90 h92 h94 h100 h102 h104
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23050 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3974 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4917 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2133 u106 106),Z6220,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u92 Z3106 92),Z7253,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z4144,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1112,(R Z5183 u112 112),Z1112,Z1112⟩,⟨Z2343,Z6551,Z2343,Z2343⟩,⟨(R u127 Z3257 127),(R (R Z7557 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z486,Z4311,Z486,Z486⟩,⟨(R u92 Z1437 92),Z5361,(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨(R u113 Z2572 113),(R Z6838 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3489,Z7811,Z3489,Z3489⟩⟩,⟨⟨Z671,Z4676,Z671,Z671⟩,⟨(R Z1789 u36 36),Z5956,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2826 63),Z7049,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4008 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z949,Z4941,Z949,Z949⟩,⟨(R u42 Z2150 42),Z6336,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u63 Z3139 63),(R Z7343 u94 94),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4191 u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1174,(R Z5211 u20 20),Z1174,Z1174⟩,⟨Z2384,Z6595,Z2384,Z2384⟩,⟨(R u63 Z3274 63),(R Z7688 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4368,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1495 u94 94),(R Z5416 u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2632 113),Z6895,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3542⟩,⟨⟨(R Z718 u94 94),(R Z4714 u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6019,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u113 Z2947 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4053 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 Z1011 92),(R (R Z5032 u103 103) u112 112),(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2237,(R (R Z6380 u24 24) u88 88),Z2237,Z2237⟩,⟨Z3196,Z7485,Z3196,Z3196⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4238 u20 20) u112 112),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z5257 u20 20),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u49 Z2514 49),Z6672,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3351,(R Z7729 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R Z591 u28 28),(R Z4482 u103 103),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5603,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2700,(R (R (R Z6948 u24 24) u88 88) u94 94),Z2700,Z2700⟩,Z3614⟩,⟨⟨(R u79 Z744 79),(R Z4753 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6084,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u90 Z3004 90),Z7136,(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4100,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1072,(R Z5072 u20 20),Z1072,Z1072⟩,⟨(R u100 Z2277 100),Z6411,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R Z3229 u94 94),(R (R Z7523 u24 24) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u1 Z414 1),Z4262,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1376 92),(R (R Z5304 u20 20) u120 120),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u113 Z2537 113),Z6731,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,Z7761,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z620 15),(R Z4538 u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5751 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2764,Z6993,Z2764,Z2764⟩,Z3649⟩,⟨⟨(R u15 Z764 15),(R (R Z4795 u72 72) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1969 102),Z6163,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z3056 127),Z7198,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3981 u20 20) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z4922 u20 20),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u42 Z2138 42),(R (R Z6238 u24 24) u88 88),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u92 Z3113 92),Z7278,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u100 Z182 100),Z4168,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1125 u88 88),Z5192,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u42 Z2349 42),Z6558,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3261 127),(R (R Z7561 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4326,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1447,(R Z5370 u120 120),Z1447,Z1447⟩,⟨(R u113 Z2577 113),Z6846,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3496,Z7833,Z3496,Z3496⟩⟩,⟨⟨Z689,(R Z4684 u120 120),Z689,Z689⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5974 u24 24) u88 88),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2860,(R (R Z7068 u24 24) u88 88),Z2860,Z2860⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4030 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z964,Z4950,Z964,Z964⟩,⟨(R u42 Z2154 42),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3153 127),(R (R Z7405 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z249,(R Z4204 u20 20),Z249,Z249⟩,⟨(R Z1180 u88 88),(R Z5220 u20 20),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6611,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z7693 u94 94),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4440 u103 103),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1502,(R Z5460 u112 112),Z1502,Z1502⟩,⟨(R u113 Z2636 113),(R (R Z6903 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3560⟩,⟨⟨(R Z722 u94 94),(R Z4722 u120 120),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1871,Z6036,Z1871,Z1871⟩,⟨(R u113 Z2956 113),Z7101,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4058,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,(R (R Z5051 u112 112) u120 120),Z1025,Z1025⟩,⟨Z2242,(R (R Z6384 u24 24) u88 88),Z2242,Z2242⟩,⟨Z3200,(R (R Z7496 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4242 u20 20) u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R (R Z5264 u20 20) u112 112),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u113 Z2525 113),Z6684,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3359,Z7737,Z3359,Z3359⟩⟩,⟨⟨(R u92 Z601 92),(R Z4498 u112 112),(R u92 Z601 92),(R u92 Z601 92)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5683 u103 103) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2717 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3618⟩,⟨⟨(R u79 Z748 79),(R (R Z4768 u20 20) u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1956 102),Z6103,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z3018,Z7161,Z3018,Z3018⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4110 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1081,(R Z5084 u112 112),Z1081,Z1081⟩,⟨Z2295,(R Z6495 u94 94),Z2295,Z2295⟩,⟨(R u63 Z3238 63),(R (R Z7528 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4270,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 (R u90 Z1423 90) 92),(R (R Z5308 u20 20) u112 112),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u49 Z2543 49),Z6746,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3451,Z7765,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z631 15),Z4546,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5828 u103 103) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2776 u38 38),Z6999,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3665⟩,⟨⟨(R u15 Z768 15),(R (R Z4810 u72 72) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2001 u40 40),(R (R Z6180 u24 24) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3063 127),(R (R Z7206 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3986 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z901 90),(R (R Z4929 u20 20) u103 103),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u42 Z2142 42),Z6276,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3118,Z7288,Z3118,Z3118⟩⟩,⟨⟨Z194,(R Z4178 u120 120),Z194,Z194⟩,⟨Z1129,(R (R Z5200 u20 20) u103 103),Z1129,Z1129⟩,⟨(R u42 Z2355 42),Z6564,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3266 63),(R (R Z7565 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z512,Z4350,Z512,Z512⟩,⟨Z1456,(R Z5404 u112 112),Z1456,Z1456⟩,⟨(R u49 Z2597 49),Z6873,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3506,Z7841,Z3506,Z3506⟩⟩,⟨⟨Z693,(R Z4696 u112 112),Z693,Z693⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5991,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2912,(R (R Z7082 u24 24) u88 88),Z2912,Z2912⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4038 u72 72) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,Z4964,Z969,Z969⟩,⟨(R u42 Z2158 42),(R (R Z6363 u24 24) u88 88),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u127 Z3164 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4210 u20 20),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1259 u26 26),(R (R Z5243 u20 20) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6619,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,(R Z7697 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z557 79),(R Z4456 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1509,(R (R Z5503 u112 112) u120 120),Z1509,Z1509⟩,⟨Z2658,Z6916,Z2658,Z2658⟩,Z3578⟩,⟨⟨(R u15 Z730 15),Z4732,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1892 u38 38),(R (R Z6047 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2966,(R Z7123 u94 94),Z2966,Z2966⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4070,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,(R Z5058 u20 20),Z1046,Z1046⟩,⟨Z2248,(R (R Z6390 u24 24) u88 88),Z2248,Z2248⟩,⟨Z3214,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z343 79),(R Z4246 u20 20),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u90 Z1339 90) u94 94),(R (R (R Z5288 u20 20) u103 103) u112 112),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u113 Z2529 113),Z6700,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,Z7743,Z3380,Z3380⟩⟩,⟨⟨Z606,Z4506,Z606,Z606⟩,⟨Z1606,Z5707,Z1606,Z1606⟩,⟨(R u113 Z2733 113),Z6961,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3633⟩,⟨⟨(R u79 Z752 79),(R (R Z4773 u20 20) u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6131,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u63 Z3025 63),Z7167,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4120,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1085,Z5100,Z1085,Z1085⟩,⟨Z2312,(R Z6519 u94 94),Z2312,Z2312⟩,⟨(R u127 Z3249 127),(R (R Z7540 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4296,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u92 Z1429 92),(R Z5312 u20 20),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u49 Z2547 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3458,Z7775,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z646 79),(R Z4628 u103 103),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1712,(R Z5858 u112 112),Z1712,Z1712⟩,⟨(R u102 Z2796 102),Z7032,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3684⟩,⟨⟨(R (R Z810 u72 72) u112 112),(R (R Z4855 u72 72) u112 112),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R u42 Z2086 42),Z6196,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z3085,(R (R Z7211 u24 24) u88 88),Z3085,Z3085⟩,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4000 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,(R (R Z4934 u20 20) u120 120),Z917,Z917⟩,⟨(R u42 Z2146 42),(R (R Z6296 u24 24) u88 88),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 Z3128 63),Z7292,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4187,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1150 u24 24),(R (R Z5205 u20 20) u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2364,Z6584,Z2364,Z2364⟩,⟨(R u63 Z3270 63),Z7595,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4358 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1470,(R (R Z5412 u112 112) u120 120),Z1470,Z1470⟩,⟨(R u113 Z2621 113),Z6883,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3524,Z7848,Z3524,Z3524⟩⟩,⟨⟨Z706,Z4706,Z706,Z706⟩,⟨(R u100 Z1858 100),Z6000,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2932 49),(R (R Z7087 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4046 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u92 Z1004 92),Z5001,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2210,(R (R Z6368 u24 24) u88 88),Z2210,Z2210⟩,⟨Z3182,(R Z7440 u94 94),Z3182,Z3182⟩⟩,⟨⟨Z281,(R Z4232 u20 20),Z281,Z281⟩,⟨(R u90 Z1268 90),(R (R Z5250 u20 20) u103 103),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2478 u40 40),Z6656,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3325,(R Z7723 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z576,Z4466,Z576,Z576⟩,⟨Z1516,(R Z5507 u120 120),Z1516,Z1516⟩,⟨(R u100 Z2683 100),(R Z6935 u94 94),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3598⟩,⟨⟨(R u15 Z735 15),(R Z4740 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1897,Z6064,Z1897,Z1897⟩,⟨(R u42 Z2982 42),Z7132,(R u42 Z2982 42),(R u42 Z2982 42)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4078,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1053,(R (R Z5065 u20 20) u103 103),Z1053,Z1053⟩,⟨(R u42 Z2255 42),(R (R Z6396 u24 24) u88 88),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R Z3225 u94 94),(R (R (R Z7519 u24 24) u88 88) u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4250 u20 20),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1357,(R (R Z5300 u20 20) u120 120),Z1357,Z1357⟩,⟨(R u113 Z2533 113),Z6714,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3399,Z7755,Z3399,Z3399⟩⟩,⟨⟨(R u92 Z611 92),(R Z4524 u103 103),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1630 u24 24),(R (R Z5747 u112 112) u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2750,(R Z6989 u94 94),Z2750,Z2750⟩,Z3641⟩,⟨⟨(R u15 Z760 15),(R (R Z4782 u20 20) u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6148,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z3037 63),(R (R Z7174 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3873⟩⟩,⟨⟨⟨Z152,Z4130,Z152,Z152⟩,⟨Z1095,Z5146,Z1095,Z1095⟩,⟨Z2318,Z6539,Z2318,Z2318⟩,⟨(R u127 Z3253 127),(R (R Z7552 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u42 Z463 42),(R Z4304 u120 120),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z5348 u112 112),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u49 Z2551 49),(R (R Z6804 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3464,Z7796,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4638 u103 103) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1782,(R (R Z5869 u112 112) u120 120),Z1782,Z1782⟩,⟨Z2806,(R (R Z7039 u24 24) u88 88),Z2806,Z2806⟩,Z3716⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4904 u20 20),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2109,Z6212,Z2109,Z2109⟩,⟨(R Z3095 u28 28),(R Z7244 u94 94),(R Z3095 u28 28),(R Z3095 u28 28)⟩,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3976 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4919,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2134 u106 106),Z6227,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u92 Z3107 92),Z7254,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z4146,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1121,Z5186,Z1121,Z1121⟩,⟨Z2345,Z6552,Z2345,Z2345⟩,⟨(R u127 Z3258 127),(R (R Z7558 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4312,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u92 Z1438 92),Z5367,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u113 Z2573 113),Z6842,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3491,Z7814,Z3491,Z3491⟩⟩,⟨⟨Z676,(R Z4678 u112 112),Z676,Z676⟩,⟨(R u100 Z1799 100),Z5959,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2847 127),Z7051,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4018 u72 72) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z950,Z4946,Z950,Z950⟩,⟨(R u42 Z2151 42),Z6344,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u63 Z3140 63),Z7387,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4192 u20 20),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),(R Z5217 u20 20),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2394 102),Z6600,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3291 127),(R Z7689 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4424,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1496 u94 94),Z5417,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2633 113),Z6896,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3553⟩,⟨⟨Z719,(R Z4716 u112 112),Z719,Z719⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6024,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2952 113),(R (R Z7093 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4055 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 Z1016 92),(R Z5034 u103 103),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2238,(R (R Z6381 u24 24) u88 88),Z2238,Z2238⟩,⟨Z3197,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3197,Z3197⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4239 u20 20) u112 112),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R (R Z5260 u20 20) u103 103),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u49 Z2518 49),Z6675,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3352,(R Z7731 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z593,(R Z4484 u103 103),Z593,Z593⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5604 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2705 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3615⟩,⟨⟨(R u79 Z745 79),(R Z4757 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6087,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u90 Z3006 90),Z7148,(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4104,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1074,Z5076,Z1074,Z1074⟩,⟨Z2278,Z6412,Z2278,Z2278⟩,⟨(R u63 Z3233 63),(R (R Z7525 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4264,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1393,(R Z5305 u20 20),Z1393,Z1393⟩,⟨(R u113 Z2538 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3432,Z7762,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z621 15),(R Z4540 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5752,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2766,Z6996,Z2766,Z2766⟩,Z3651⟩,⟨⟨(R u15 Z765 15),(R Z4797 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1975 102),Z6164,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z3057 127),Z7201,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3982 u20 20) u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),(R Z4924 u20 20),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u42 Z2139 42),(R (R Z6240 u24 24) u88 88),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u92 Z3115 92),Z7279,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u100 Z183 100),Z4172,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5193 u20 20),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2351,Z6559,Z2351,Z2351⟩,⟨(R u127 Z3263 127),(R (R Z7562 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4328,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1452,Z5371,Z1452,Z1452⟩,⟨Z2593,Z6847,Z2593,Z2593⟩,⟨Z3500,Z7836,Z3500,Z3500⟩⟩,⟨⟨Z690,Z4686,Z690,Z690⟩,⟨(R u100 Z1848 100),(R (R Z5976 u24 24) u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2870,Z7072,Z2870,Z2870⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4032 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z965,Z4951,Z965,Z965⟩,⟨(R u42 Z2155 42),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3154 127),(R (R Z7406 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z258,(R Z4206 u20 20),Z258,Z258⟩,⟨Z1181,(R Z5221 u20 20),Z1181,Z1181⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6612,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,(R Z7694 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z551 79),Z4448,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1503,Z5462,Z1503,Z1503⟩,⟨Z2645,(R Z6906 u94 94),Z2645,Z2645⟩,Z3561⟩,⟨⟨(R Z723 u94 94),(R Z4724 u120 120),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1885,Z6040,Z1885,Z1885⟩,⟨(R u113 Z2958 113),Z7103,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4059,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1026,(R Z5052 u112 112),Z1026,Z1026⟩,⟨(R u42 Z2243 42),(R (R Z6386 u24 24) u88 88),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3201,(R (R Z7497 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4243 u20 20) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u92 (R u90 Z1329 90) 92),(R (R Z5265 u20 20) u120 120),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u113 Z2526 113),Z6688,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3372,Z7739,Z3372,Z3372⟩⟩,⟨⟨Z602,(R Z4500 u112 112),Z602,Z602⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5698 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2719 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3619⟩,⟨⟨(R u79 Z749 79),(R (R Z4769 u20 20) u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1957 102),(R (R Z6114 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z3019 63),Z7162,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4112 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1082,(R Z5085 u120 120),Z1082,Z1082⟩,⟨Z2300,(R Z6496 u94 94),Z2300,Z2300⟩,⟨(R u63 Z3239 63),(R (R Z7529 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4272,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R Z5309 u20 20) u112 112),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u49 Z2544 49),(R (R Z6750 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,Z7766,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z632 15),Z4548,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5831 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2778 u38 38),Z7027,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3668⟩,⟨⟨(R u79 Z785 79),(R Z4811 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2002 u40 40),Z6184,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3071,(R (R Z7207 u24 24) u88 88),Z3071,Z3071⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3990 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z905 90),(R Z4931 u20 20),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u42 Z2143 42),Z6280,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3124,Z7289,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z200 1),(R Z4180 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1141,(R Z5202 u20 20),Z1141,Z1141⟩,⟨Z2358,Z6568,Z2358,Z2358⟩,⟨(R u63 Z3267 63),(R (R Z7566 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4352,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1457,Z5406,Z1457,Z1457⟩,⟨(R u49 Z2598 49),Z6877,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3517,Z7844,Z3517,Z3517⟩⟩,⟨⟨Z694,(R Z4698 u120 120),Z694,Z694⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5992,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u49 Z2920 49),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4040 u72 72) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z998 92),Z4991,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨(R u42 Z2159 42),(R (R Z6364 u24 24) u88 88),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u127 Z3165 127),Z7413,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4211 u20 20),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1260 u26 26),(R (R Z5244 u20 20) u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2475 u40 40),Z6623,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3321,(R Z7701 u94 94),Z3321,Z3321⟩⟩,⟨⟨Z565,(R Z4458 u120 120),Z565,Z565⟩,⟨Z1510,(R Z5504 u112 112),Z1510,Z1510⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6921 u94 94),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3589⟩,⟨⟨(R u15 Z731 15),(R Z4733 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1893 u38 38),(R (R Z6048 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u42 Z2971 42),(R Z7127 u94 94),(R u42 Z2971 42),(R u42 Z2971 42)⟩,Z3816⟩⟩,⟨⟨⟨Z87,Z4072,Z87,Z87⟩,⟨Z1048,(R Z5060 u20 20),Z1048,Z1048⟩,⟨Z2249,(R (R Z6391 u24 24) u88 88),Z2249,Z2249⟩,⟨Z3215,(R (R (R Z7516 u24 24) u88 88) u94 94),Z3215,Z3215⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4247 u20 20),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1341,(R (R (R Z5289 u20 20) u103 103) u120 120),Z1341,Z1341⟩,⟨(R u113 Z2530 113),Z6703,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3392,Z7744,Z3392,Z3392⟩⟩,⟨⟨(R u92 Z607 92),Z4508,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z5730 u103 103),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2739 113),(R Z6982 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3635⟩,⟨⟨(R u79 Z757 79),(R (R Z4779 u20 20) u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6132,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u63 Z3030 63),Z7169,(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3864⟩⟩,⟨⟨⟨Z139,(R Z4122 u20 20),Z139,Z139⟩,⟨Z1086,(R Z5134 u112 112),Z1086,Z1086⟩,⟨Z2313,(R Z6520 u94 94),Z2313,Z2313⟩,⟨(R u127 Z3250 127),(R (R Z7541 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z455,(R Z4298 u112 112),Z455,Z455⟩,⟨(R u92 Z1430 92),Z5316,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u49 Z2548 49),(R (R Z6798 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3460,Z7783,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z647 79),(R Z4632 u103 103),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5859 u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u102 Z2798 102),Z7033,(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3686⟩,⟨⟨Z811,(R Z4857 u72 72),Z811,Z811⟩,⟨(R u42 Z2087 42),Z6199,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨Z3092,(R (R Z7212 u24 24) u88 88),Z3092,Z3092⟩,(R Z3907 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4002 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),(R Z4935 u20 20),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u42 Z2147 42),Z6311,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u63 Z3136 63),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4188,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1153 u24 24),(R Z5206 u20 20),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2367 42),Z6587,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3271 63),Z7596,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4360 u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1471,(R Z5413 u112 112),Z1471,Z1471⟩,⟨(R u113 Z2622 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3525,Z7850,Z3525,Z3525⟩⟩,⟨⟨Z708,Z4708,Z708,Z708⟩,⟨(R u100 Z1859 100),Z6008,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2940 113),(R (R Z7089 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4048 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 Z1005 92),(R Z5008 u112 112),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2212,(R (R Z6370 u24 24) u88 88),Z2212,Z2212⟩,⟨Z3186,Z7452,Z3186,Z3186⟩⟩,⟨⟨(R u102 Z282 102),(R Z4234 u20 20),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1280,(R (R Z5254 u20 20) u112 112),Z1280,Z1280⟩,⟨(R Z2479 u40 40),Z6660,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3326,(R Z7726 u94 94),Z3326,Z3326⟩⟩,⟨⟨Z580,Z4468,Z580,Z580⟩,⟨Z1520,Z5508,Z1520,Z1520⟩,⟨(R u100 Z2687 100),Z6936,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3601⟩,⟨⟨(R u15 Z741 15),(R (R Z4747 u72 72) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1905 102),Z6068,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2987 u26 26),Z7133,(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4080,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1064,(R (R Z5069 u20 20) u112 112),Z1064,Z1064⟩,⟨(R u42 Z2258 42),(R (R Z6398 u24 24) u88 88),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R Z3226 u94 94),(R (R (R Z7520 u24 24) u88 88) u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4251 u20 20),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1364 u28 28),(R Z5301 u20 20),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2534 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,Z7756,Z3412,Z3412⟩⟩,⟨⟨Z613,Z4530,Z613,Z613⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5748 u112 112),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨Z2753,(R Z6990 u94 94),Z2753,Z2753⟩,Z3642⟩,⟨⟨(R u15 Z761 15),(R (R Z4783 u20 20) u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6151,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z3045 127),(R (R Z7188 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3874⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4132,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1096,Z5147,Z1096,Z1096⟩,⟨Z2319,Z6540,Z2319,Z2319⟩,⟨(R u127 Z3254 127),(R (R Z7553 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z470,Z4306,Z470,Z470⟩,⟨(R u92 (R u90 Z1434 90) 92),Z5351,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u113 Z2568 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3465,Z7804,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4640 u103 103) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1786 u36 36),(R (R Z5870 u112 112) u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2814 63),Z7043,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3718⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4905,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2125,Z6215,Z2125,Z2125⟩,⟨(R Z3096 u28 28),Z7248,(R Z3096 u28 28),(R Z3096 u28 28)⟩,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3978 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,Z4920,Z864,Z864⟩,⟨Z2135,Z6228,Z2135,Z2135⟩,⟨(R u92 Z3110 92),Z7255,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u100 Z176 100),Z4148,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5189 u112 112),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2347,Z6555,Z2347,Z2347⟩,⟨(R u127 Z3259 127),(R (R Z7559 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4320,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u92 Z1439 92),Z5368,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u113 Z2574 113),Z6844,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3493,Z7816,Z3493,Z3493⟩⟩,⟨⟨Z679,(R Z4680 u112 112),Z679,Z679⟩,⟨(R u100 Z1800 100),Z5962,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2850 127),Z7052,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4020 u72 72) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z953,(R Z4948 u112 112),Z953,Z953⟩,⟨(R u42 Z2152 42),(R (R Z6350 u24 24) u88 88),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3151 127),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4194 u20 20),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1177 u88 88),(R (R Z5218 u20 20) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6607,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3294 127),(R Z7691 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4426,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1497 u94 94),Z5432,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2634 113),Z6898,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3557⟩,⟨⟨(R Z720 u94 94),(R Z4718 u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u100 Z1864 100),Z6028,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2953 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4056 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1019 u88 88),(R Z5043 u112 112),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2240,(R (R Z6382 u24 24) u88 88),Z2240,Z2240⟩,⟨Z3198,(R (R Z7491 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z300,(R (R Z4240 u20 20) u112 112),Z300,Z300⟩,⟨(R u90 Z1322 90),(R Z5262 u20 20),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2522 49),Z6676,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3353,Z7733,Z3353,Z3353⟩⟩,⟨⟨Z595,Z4492,Z595,Z595⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5659 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2706 49),(R (R Z6954 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3616⟩,⟨⟨(R u79 Z746 79),(R (R Z4764 u72 72) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6088,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u90 Z3009 90),Z7158,(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4106 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1075,Z5077,Z1075,Z1075⟩,⟨(R u100 Z2288 100),Z6432,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u63 Z3235 63),(R (R Z7526 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4266,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z5306 u20 20),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u113 Z2540 113),Z6738,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3434,Z7763,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z622 15),(R Z4542 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5823 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2768,Z6997,Z2768,Z2768⟩,Z3661⟩,⟨⟨(R u15 Z766 15),(R Z4800 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1989,Z6168,Z1989,Z1989⟩,⟨(R u127 Z3061 127),(R (R (R Z7204 u24 24) u88 88) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3983 u20 20) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4925 u20 20),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u42 Z2140 42),Z6256,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u92 Z3116 92),Z7282,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u100 Z187 100),(R Z4174 u112 112),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1127 u94 94),(R Z5195 u20 20),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2352,Z6561,Z2352,Z2352⟩,⟨Z3264,(R (R Z7563 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u90 Z502 90),(R Z4340 u103 103),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1453,Z5372,Z1453,Z1453⟩,⟨(R u49 Z2595 49),Z6862,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3501,Z7837,Z3501,Z3501⟩⟩,⟨⟨Z691,Z4688,Z691,Z691⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5980,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7078,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4034 u72 72) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z966,Z4955,Z966,Z966⟩,⟨(R u42 Z2156 42),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3162 127),(R (R Z7407 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z259,(R Z4208 u20 20),Z259,Z259⟩,⟨Z1235,(R Z5235 u20 20),Z1235,Z1235⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6615,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,(R Z7695 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z555 79),Z4452,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1504,Z5463,Z1504,Z1504⟩,⟨Z2647,Z6907,Z2647,Z2647⟩,Z3572⟩,⟨⟨(R u15 Z726 15),(R Z4726 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1886,Z6042,Z1886,Z1886⟩,⟨Z2961,Z7106,Z2961,Z2961⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4060,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1027,(R Z5054 u120 120),Z1027,Z1027⟩,⟨(R u42 Z2245 42),(R (R Z6387 u24 24) u88 88),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3208,(R (R Z7500 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4244 u20 20) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z5266 u20 20),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u113 Z2527 113),Z6695,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3375,Z7740,Z3375,Z3375⟩⟩,⟨⟨Z604,(R Z4502 u120 120),Z604,Z604⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5703 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2727 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3620⟩,⟨⟨(R u79 Z750 79),(R (R Z4771 u20 20) u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1959 102),(R (R Z6115 u24 24) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z3023 63),Z7163,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4114,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1083,Z5086,Z1083,Z1083⟩,⟨Z2303,(R Z6512 u94 94),Z2303,Z2303⟩,⟨(R u63 Z3247 63),(R (R Z7530 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4282 u103 103),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1425 92),(R (R Z5310 u20 20) u120 120),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u49 Z2545 49),Z6754,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3455,Z7767,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z634 15),Z4550,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5833 u103 103) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u102 Z2787 102),Z7030,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3670⟩,⟨⟨(R u79 Z787 79),(R Z4812 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2083,Z6194,Z2083,Z2083⟩,⟨Z3079,(R (R Z7209 u24 24) u88 88),Z3079,Z3079⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3992 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z908 90),(R Z4932 u20 20),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u42 Z2144 42),Z6292,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u63 Z3125 63),Z7290,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4184,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1142,(R Z5203 u20 20),Z1142,Z1142⟩,⟨(R u42 Z2360 42),Z6571,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3268 63),(R Z7578 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4354 u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1464,(R Z5408 u112 112),Z1464,Z1464⟩,⟨(R u49 Z2609 49),Z6880,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3519,Z7845,Z3519,Z3519⟩⟩,⟨⟨Z695,(R Z4700 u120 120),Z695,Z695⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5995,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u49 Z2921 49),(R (R Z7085 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4042 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z999,(R Z4998 u112 112),Z999,Z999⟩,⟨Z2189,(R (R Z6366 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u127 Z3166 127),Z7417,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4212 u20 20),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u90 Z1262 90),(R Z5245 u20 20),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2476 u40 40),Z6624,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3323,(R Z7719 u94 94),Z3323,Z3323⟩⟩,⟨⟨Z567,(R Z4460 u120 120),Z567,Z567⟩,⟨Z1514,(R Z5505 u112 112),Z1514,Z1514⟩,⟨(R (R Z2671 u20 20) u36 36),Z6922,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3595⟩,⟨⟨(R u15 Z732 15),(R (R Z4734 u20 20) u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1894 u38 38),Z6062,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u42 Z2977 42),Z7129,(R u42 Z2977 42),(R u42 Z2977 42)⟩,Z3817⟩⟩,⟨⟨⟨Z88,Z4074,Z88,Z88⟩,⟨Z1051,(R Z5061 u20 20),Z1051,Z1051⟩,⟨Z2252,(R (R Z6392 u24 24) u88 88),Z2252,Z2252⟩,⟨Z3220,(R (R (R Z7517 u24 24) u88 88) u94 94),Z3220,Z3220⟩⟩,⟨⟨Z354,(R Z4248 u20 20),Z354,Z354⟩,⟨Z1355,(R (R Z5290 u20 20) u103 103),Z1355,Z1355⟩,⟨(R u113 Z2531 113),Z6706,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,Z7746,Z3395,Z3395⟩⟩,⟨⟨(R u92 Z608 92),Z4510,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R (R Z1628 u24 24) u28 28),Z5745,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2744 113),(R Z6987 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3637⟩,⟨⟨Z758,(R (R (R Z4780 u20 20) u72 72) u112 112),Z758,Z758⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6135,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 Z3031 63),Z7171,(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3866⟩⟩,⟨⟨⟨Z141,(R Z4124 u20 20),Z141,Z141⟩,⟨Z1093,Z5136,Z1093,Z1093⟩,⟨Z2315,Z6535,Z2315,Z2315⟩,⟨(R u127 Z3251 127),(R (R Z7544 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z459,(R Z4300 u112 112),Z459,Z459⟩,⟨(R u92 (R u90 Z1431 90) 92),(R Z5323 u112 112),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u49 Z2549 49),(R (R Z6801 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3462,Z7786,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4634 u103 103) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5865 u112 112),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u102 Z2799 102),Z7035,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3701⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u42 Z2089 42),Z6203,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R Z3093 u28 28),(R (R Z7213 u24 24) u88 88),(R Z3093 u28 28),(R Z3093 u28 28)⟩,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4004 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z941 u20 20),(R Z4936 u20 20),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u42 Z2148 42),Z6312,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u63 Z3137 63),(R (R Z7310 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4189 u20 20),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1154 u24 24),(R Z5207 u20 20),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u102 Z2382 102),Z6588,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3272 63),Z7622,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4364,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1490,(R Z5414 u112 112),Z1490,Z1490⟩,⟨(R u113 Z2623 113),Z6888,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3536,Z7851,Z3536,Z3536⟩⟩,⟨⟨Z712,(R (R Z4710 u112 112) u120 120),Z712,Z712⟩,⟨(R u100 Z1860 100),Z6011,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2943 113),(R (R Z7090 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4051,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1006,Z5010,Z1006,Z1006⟩,⟨Z2219,(R (R Z6372 u24 24) u88 88),Z2219,Z2219⟩,⟨Z3194,Z7475,Z3194,Z3194⟩⟩,⟨⟨(R u102 Z291 102),(R Z4236 u20 20),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1287,(R (R Z5255 u20 20) u120 120),Z1287,Z1287⟩,⟨(R u49 Z2509 49),Z6667,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,(R Z7727 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R Z588 u28 28),Z4470,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R Z1522 u26 26),(R Z5594 u112 112),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u100 Z2693 100),Z6940,(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3602⟩,⟨⟨(R u79 Z742 79),(R (R Z4751 u20 20) u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1923 u103 103),Z6080,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u90 Z2995 90),Z7134,(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4092 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1070,(R (R Z5070 u20 20) u120 120),Z1070,Z1070⟩,⟨Z2261,(R (R Z6399 u24 24) u88 88),Z2261,Z2261⟩,⟨(R Z3227 u94 94),(R (R (R Z7521 u24 24) u88 88) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z406,(R Z4252 u20 20),Z406,Z406⟩,⟨(R Z1366 u28 28),(R Z5302 u20 20),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2535 113),Z6721,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,Z7758,Z3417,Z3417⟩⟩,⟨⟨Z618,Z4532,Z618,Z618⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5749 u112 112),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2755,(R Z6991 u94 94),Z2755,Z2755⟩,Z3644⟩,⟨⟨(R u15 Z762 15),(R Z4784 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1967 102),Z6152,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z3049 127),Z7192,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4140,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1108,(R (R Z5168 u103 103) u112 112),Z1108,Z1108⟩,⟨Z2340,Z6547,Z2340,Z2340⟩,⟨(R u127 Z3255 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u42 Z472 42),Z4309,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5352,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u113 Z2569 113),(R Z6829 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3467,Z7807,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z659 79),(R Z4644 u103 103),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1787 u36 36),(R Z5872 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2815 63),Z7047,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4909,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2130 u106 106),Z6216,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3097 u28 28),Z7251,(R Z3097 u28 28),(R Z3097 u28 28)⟩,(R Z3962 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3980 u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4921 u20 20),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u42 Z2137 42),Z6232,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u92 Z3112 92),Z7256,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u100 Z177 100),(R Z4160 u103 103),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5191 u120 120),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2348,Z6556,Z2348,Z2348⟩,⟨(R u127 Z3260 127),(R (R Z7560 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z496,Z4322,Z496,Z496⟩,⟨(R u92 Z1445 92),(R Z5369 u112 112),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u113 Z2576 113),Z6845,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3495,Z7817,Z3495,Z3495⟩⟩,⟨⟨Z688,(R Z4682 u120 120),Z688,Z688⟩,⟨(R Z1817 u103 103),Z5964,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7054 u24 24) u88 88),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4028 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z960,(R Z4949 u120 120),Z960,Z960⟩,⟨(R u42 Z2153 42),(R (R Z6352 u24 24) u88 88),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3152 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z247,(R Z4202 u20 20),Z247,Z247⟩,⟨(R Z1179 u88 88),(R (R Z5219 u20 20) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6608,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3297 127),(R Z7692 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4428,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1499,(R Z5439 u112 112),Z1499,Z1499⟩,⟨(R u113 Z2635 113),Z6902,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3559⟩,⟨⟨(R Z721 u94 94),(R Z4720 u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u100 Z1868 100),Z6034,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2955 113),Z7097,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4057,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z5045,Z1023,Z1023⟩,⟨Z2241,(R (R Z6383 u24 24) u88 88),Z2241,Z2241⟩,⟨Z3199,(R (R Z7495 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4241 u20 20) u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1324 90),(R Z5263 u20 20),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2524 49),Z6683,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,Z7735,Z3357,Z3357⟩⟩,⟨⟨(R u92 Z599 92),Z4496,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5661,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2707 49),(R (R Z6955 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3617⟩,⟨⟨(R u79 Z747 79),(R Z4767 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1955 102),Z6094,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z3012 u106 106),Z7159,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4108 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1076,Z5083,Z1076,Z1076⟩,⟨(R (R Z2291 u106 106) u112 112),Z6448,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u63 Z3237 63),(R (R Z7527 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4268,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R (R (R Z5307 u20 20) u112 112) u120 120),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u49 Z2542 49),Z6742,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3437,Z7764,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z630 15),(R Z4544 u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5824 u103 103) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2774 u38 38),Z6998,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3663⟩,⟨⟨(R u15 Z767 15),(R Z4802 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1990,(R (R Z6178 u24 24) u88 88),Z1990,Z1990⟩,⟨(R u127 Z3062 127),(R (R Z7205 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3984 u20 20) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z889 u26 26),(R Z4926 u20 20),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u42 Z2141 42),Z6272,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u92 Z3117 92),Z7283,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R Z188 u72 72),(R Z4176 u112 112),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5197 u20 20),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u42 Z2354 42),Z6563,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3265 63),(R (R Z7564 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z507 u106 106),Z4348,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1454,(R Z5395 u103 103),Z1454,Z1454⟩,⟨(R u49 Z2596 49),Z6870,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3505,Z7839,Z3505,Z3505⟩⟩,⟨⟨Z692,Z4692,Z692,Z692⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5990,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7081,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4036 u72 72) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z967,(R Z4962 u112 112),Z967,Z967⟩,⟨(R u42 Z2157 42),(R (R Z6362 u24 24) u88 88),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u127 Z3163 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z261,(R Z4209 u20 20),Z261,Z261⟩,⟨Z1254,(R Z5236 u20 20),Z1254,Z1254⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6616,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3319,(R Z7696 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z556 79),(R Z4454 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1508,(R Z5486 u103 103),Z1508,Z1508⟩,⟨Z2652,Z6911,Z2652,Z2652⟩,Z3575⟩,⟨⟨(R u15 Z727 15),(R Z4728 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1887,(R (R Z6046 u24 24) u88 88),Z1887,Z1887⟩,⟨Z2965,(R Z7118 u94 94),Z2965,Z2965⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4062,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1038,(R Z5057 u20 20),Z1038,Z1038⟩,⟨(R u42 Z2246 42),(R (R Z6388 u24 24) u88 88),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3209,(R (R (R Z7512 u24 24) u88 88) u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z340 79),(R Z4245 u20 20),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1334 90),(R Z5267 u20 20),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2528 113),Z6696,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,Z7742,Z3378,Z3378⟩⟩,⟨⟨(R u92 Z605 92),(R Z4504 u120 120),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5704 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2731 113),(R Z6960 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3632⟩,⟨⟨(R u79 Z751 79),(R (R Z4772 u20 20) u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1960 102),(R (R Z6116 u24 24) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z3024 63),Z7166,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4116,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1084,(R Z5094 u103 103),Z1084,Z1084⟩,⟨Z2304,(R Z6515 u94 94),Z2304,Z2304⟩,⟨(R u127 Z3248 127),(R (R Z7534 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4284 u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u92 Z1426 92),(R (R Z5311 u20 20) u120 120),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u49 Z2546 49),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3456,Z7768,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z645 79),Z4552,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5856,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u102 Z2789 102),Z7031,(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3680⟩,⟨⟨(R u79 Z790 79),(R Z4827 u72 72),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u42 Z2084 42),Z6195,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3082,(R (R Z7210 u24 24) u88 88),Z3082,Z3082⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3998 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z913,(R (R Z4933 u20 20) u112 112),Z913,Z913⟩,⟨(R u42 Z2145 42),(R (R Z6294 u24 24) u88 88),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3127 63),Z7291,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4186,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1145,(R (R Z5204 u20 20) u112 112),Z1145,Z1145⟩,⟨(R u42 Z2361 42),Z6580,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3269 63),Z7589,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4356 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1465,Z5411,Z1465,Z1465⟩,⟨(R u49 Z2610 49),Z6882,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3521,Z7847,Z3521,Z3521⟩⟩,⟨⟨Z702,Z4704,Z702,Z702⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5999,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u49 Z2927 49),(R (R Z7086 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4044 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1000,Z5000,Z1000,Z1000⟩,⟨Z2191,(R (R Z6367 u24 24) u88 88),Z2191,Z2191⟩,⟨Z3177,Z7422,Z3177,Z3177⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4224 u20 20) u103 103),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u90 Z1265 90),(R Z5247 u20 20),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2477,Z6628,Z2477,Z2477⟩,⟨Z3324,(R Z7722 u94 94),Z3324,Z3324⟩⟩,⟨⟨Z569,Z4462,Z569,Z569⟩,⟨Z1515,(R Z5506 u120 120),Z1515,Z1515⟩,⟨(R u100 Z2681 100),(R (R Z6932 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3596⟩,⟨⟨(R u15 Z734 15),(R Z4735 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1896 u38 38),Z6063,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u42 Z2979 42),Z7131,(R u42 Z2979 42),(R u42 Z2979 42)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4076,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1052,(R Z5062 u20 20),Z1052,Z1052⟩,⟨(R u42 Z2254 42),(R (R Z6394 u24 24) u88 88),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3224,(R (R (R Z7518 u24 24) u88 88) u94 94),Z3224,Z3224⟩⟩,⟨⟨Z364,(R Z4249 u20 20),Z364,Z364⟩,⟨Z1356,(R (R Z5299 u20 20) u112 112),Z1356,Z1356⟩,⟨(R u113 Z2532 113),Z6712,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,Z7754,Z3397,Z3397⟩⟩,⟨⟨(R u92 Z610 92),Z4512,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R Z1629 u28 28),Z5746,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2745 113),(R Z6988 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3639⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4781 u20 20) u72 72) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6139,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u63 Z3036 63),Z7173,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3868⟩⟩,⟨⟨⟨Z146,Z4126,Z146,Z146⟩,⟨Z1094,(R Z5144 u112 112),Z1094,Z1094⟩,⟨Z2317,Z6536,Z2317,Z2317⟩,⟨(R u127 Z3252 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z460,(R Z4302 u120 120),Z460,Z460⟩,⟨(R u92 (R u90 Z1432 90) 92),Z5341,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u49 Z2550 49),(R (R Z6802 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3463,Z7793,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4636 u103 103) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1765,Z5868,Z1765,Z1765⟩,⟨(R Z2801 u120 120),Z7036,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3710⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4897 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2099,Z6204,Z2099,Z2099⟩,⟨(R Z3094 u28 28),(R (R Z7214 u24 24) u88 88),(R Z3094 u28 28),(R Z3094 u28 28)⟩,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4006 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z948,Z4940,Z948,Z948⟩,⟨(R u42 Z2149 42),Z6328,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u63 Z3138 63),(R (R Z7315 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4190 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1168,(R Z5209 u20 20),Z1168,Z1168⟩,⟨(R u102 Z2383 102),Z6591,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3273 63),Z7629,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4366,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1494 u94 94),(R Z5415 u120 120),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2624 113),Z6891,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3540,Z7852,Z3540,Z3540⟩⟩,⟨⟨Z715,(R (R Z4712 u112 112) u120 120),Z715,Z715⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6015,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u113 Z2946 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4052,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 Z1010 92),Z5011,(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2236,(R (R Z6378 u24 24) u88 88),Z2236,Z2236⟩,⟨Z3195,Z7478,Z3195,Z3195⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4237 u20 20) u112 112),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R Z5256 u20 20),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u49 Z2510 49),Z6668,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3328,(R Z7728 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R Z590 u28 28),Z4472,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R Z1525 u26 26),(R Z5600 u103 103),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R Z2695 u120 120),Z6945,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3613⟩,⟨⟨(R u79 Z743 79),(R Z4752 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6083,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u90 Z2998 90),Z7135,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4098,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1071,(R Z5071 u20 20),Z1071,Z1071⟩,⟨(R u100 Z2276 100),(R (R Z6400 u24 24) u88 88),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R Z3228 u94 94),(R (R Z7522 u24 24) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u1 Z408 1),Z4254,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u92 Z1369 92),(R (R Z5303 u20 20) u112 112),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u113 Z2536 113),Z6730,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,Z7759,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z619 15),Z4536,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1659,(R Z5750 u120 120),Z1659,Z1659⟩,⟨Z2757,Z6992,Z2757,Z2757⟩,Z3645⟩,⟨⟨(R u15 Z763 15),(R Z4788 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1968 102),Z6155,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z3050 127),Z7196,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4142,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1109,(R Z5171 u103 103),Z1109,Z1109⟩,⟨Z2342,Z6548,Z2342,Z2342⟩,⟨(R u127 Z3256 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4310,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u92 (R u90 Z1436 90) 92),(R Z5359 u112 112),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u113 Z2571 113),(R Z6835 u94 94),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3488,Z7808,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z660 79),(R Z4648 u103 103),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1788 u36 36),Z5954,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2824 63),Z7048,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3721⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4910,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2131 u106 106),Z6219,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u92 Z3101 92),Z7252,(R u92 Z3101 92),(R u92 Z3101 92)⟩,Z3966⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23050 ok23050)
