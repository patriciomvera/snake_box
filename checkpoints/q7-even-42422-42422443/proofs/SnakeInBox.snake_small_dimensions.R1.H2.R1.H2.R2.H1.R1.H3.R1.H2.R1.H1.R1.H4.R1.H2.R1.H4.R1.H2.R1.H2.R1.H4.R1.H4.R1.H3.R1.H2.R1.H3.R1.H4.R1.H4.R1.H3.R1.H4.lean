import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
private def s29911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 909818391173873702) (lf 57349)) (node (lf 2214830105) (lf 1117012562409111568) (lf 2214830105) (lf 2214830105)) (node (lf 121509793849485) (lf 8265105227498765598796) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986667575) (lf 103361072848956) (lf 7986667575) (lf 7986667575))) (node (node (lf 5033517067) (lf 107212585173016) (lf 990895279094595644) (lf 5033517067)) (node (lf 1941669) (lf 981868289167409176) (lf 1941669) (lf 1941669)) (node (lf 104576584825608357357961290) (lf 129755190755336) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056863) (lf 76970377445384) (lf 1056863) (lf 1056863))) (node (node (lf 1677893651) (lf 138546787024931) (lf 1677893651) (lf 1677893651)) (node (lf 135801968418983) (lf 1008906378532012078) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450695200) (lf 105013293416468) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227925) (lf 6789167508031340363788) (lf 3227925) (lf 3227925))) (node (node (lf 14698111123) (lf 83567178874896) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 981902372551442484) (lf 1564735) (lf 1564735)) (node (lf 15772246187) (lf 945860936517435434) (lf 15772246187) (lf 15772246187)) (node (lf 3178821) (lf 846758098504220692) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204359) (lf 3473791) (lf 828760194950823986) (lf 1204359)) (node (lf 319523) (lf 918817891967942680) (lf 319523) (lf 319523)) (node (lf 15101190349) (lf 9150593980134220103758) (lf 15101190349) (lf 15101190349)) (node (lf 13872528070710259417144) (lf 122610311200836) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 42333143965709) (lf 3490037795) (lf 8117513259410799607882) (lf 42333143965709)) (node (lf 32439284441139) (lf 837755296490618908) (lf 32439284441139) (lf 32439284441139)) (node (lf 1810525) (lf 1004403881369075724) (lf 1810525) (lf 1810525)) (node (lf 2056383) (lf 945846087204503560) (lf 2056383) (lf 2056383))) (node (node (lf 1237015) (lf 1008908582051905594) (lf 1237015) (lf 1237015)) (node (lf 66524279119897) (lf 136347495432238) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925351) (lf 105014366863396) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 7748479264659274694668) (lf 3522847) (lf 3522847))) (node (node (lf 85837127663781805736280076) (lf 102258474074128) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 100063074844726) (lf 581699) (lf 581699)) (node (lf 16980484325) (lf 122607492431922) (lf 16980484325) (lf 16980484325)) (node (lf 3408207) (lf 8707854076080038838292) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4630618117) (lf 10939121680) (lf 846777891995222072) (lf 4630618117)) (node (lf 30239724199943) (lf 1134990677303001112) (lf 30239724199943) (lf 30239724199943)) (node (lf 8929206034056095482002) (lf 105012755791880) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599027) (lf 6980100166) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301739535) (lf 123151745138723) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376418857106) (lf 1008892084880932892) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725987057693) (lf 1004423672578670604) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969217) (lf 101159767834632) (lf 8657969217) (lf 8657969217))) (node (node (lf 14429905047) (lf 123158389325888) (lf 14429905047) (lf 14429905047)) (node (lf 94902964506261946789871642) (lf 1135043453861691438) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1941733) (lf 122606553202724) (lf 1941733) (lf 1941733)) (node (lf 3309867) (lf 1062926485121990668) (lf 3309867) (lf 3309867))) (node (node (lf 6936696433977169445004) (lf 136347495333904) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 43435877294091) (lf 9298077849736501100602) (lf 43435877294091) (lf 43435877294091)) (node (lf 1657395039200723048) (lf 1004406083345154104) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3490139) (lf 828752498369429540) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11208417415) (lf 89620398587928) (lf 8117513249515194957880) (lf 11208417415)) (node (lf 10994736874783047434250) (lf 1134990677303099416) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1108007568553951382) (lf 105015977410568) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672121417788) (lf 1062964973599031378) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5570207763) (lf 112155286732835) (lf 5570207763) (lf 5570207763)) (node (lf 11363464596172608667668) (lf 1008892085954936860) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1135030266232520908) (lf 1004403881905946644) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3383707) (lf 6567707499954620760076) (lf 3383707) (lf 3383707))) (node (node (lf 10805780629) (lf 117658683834454) (lf 10805780629) (lf 10805780629)) (node (lf 33539064504349) (lf 112155286831156) (lf 33539064504349) (lf 33539064504349)) (node (lf 1621361844068098148) (lf 1004413778718703654) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3277113) (lf 765693305211404308) (lf 3277113) (lf 3277113))) (node (node (lf 86441664369572614215221262) (lf 119852807749648) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 113257214492736) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980582643) (lf 122607895380024) (lf 16980582643) (lf 16980582643)) (node (lf 3178857) (lf 909817291662245924) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 90119) (lf 3506553) (lf 828755794488393770) (lf 90119)) (node (lf 2214797329) (lf 702645107840745496) (lf 2214797329) (lf 2214797329)) (node (lf 15906480269) (lf 9150566957436944203852) (lf 15906480269) (lf 15906480269)) (node (lf 16577880279) (lf 1062952873400983612) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624254603) (lf 819744752848519196) (lf 6979895364) (lf 13624254603)) (node (lf 12684927117) (lf 9298167903037351002136) (lf 12684927117) (lf 12684927117)) (node (lf 138003542139091) (lf 666609717040283660) (lf 138003542139091) (lf 138003542139091)) (node (lf 974959) (lf 828743699054886920) (lf 974959) (lf 974959))) (node (node (lf 1946361877) (lf 837769597188259894) (lf 1946361877) (lf 1946361877)) (node (lf 9076653869361651925142) (lf 927843783054671918) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843361) (lf 1062930883168428052) (lf 1843361) (lf 1843361)) (node (lf 3424537) (lf 7453286323483111211020) (lf 3424537) (lf 3424537))) (node (node (lf 1286173) (lf 981868287690473488) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 119854284357684) (lf 516143) (lf 516143)) (node (lf 62129722712141) (lf 105014769811498) (lf 62129722712141) (lf 62129722712141)) (node (lf 3293509) (lf 81368558632980) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1335435) (lf 107212584542232) (lf 846774593460338738) (lf 1335435)) (node (lf 1368227) (lf 1116976278525034520) (lf 1368227) (lf 1368227)) (node (lf 1728595) (lf 1008923971792142422) (lf 1728595) (lf 1728595)) (node (lf 2105593) (lf 129755190755396) (lf 2105593) (lf 2105593))) (node (node (lf 9887797112474236461060) (lf 100066497314862) (lf 8707854105766852788298) (lf 9887797112474236461060)) (node (lf 32439284424723) (lf 85769423585308) (lf 32439284424723) (lf 32439284424723)) (node (lf 53332555816989) (lf 76972189843468) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958111) (lf 828753594659684360) (lf 1958111) (lf 1958111))) (node (node (lf 5838675991) (lf 112161125400640) (lf 5838675991) (lf 5838675991)) (node (lf 12416639129) (lf 1117004865827602478) (lf 12416639129) (lf 12416639129)) (node (lf 1925315) (lf 90166329393188) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 909804095509397516) (lf 3260709) (lf 3260709))) (node (node (lf 103914386186389) (lf 119852807602192) (lf 103914386186389) (lf 103914386186389)) (node (lf 1728707) (lf 9150503894947532996662) (lf 1728707) (lf 1728707)) (node (lf 7584211047) (lf 945860937054306354) (lf 7584211047) (lf 7584211047)) (node (lf 3162451) (lf 765702101170208804) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10000375941) (lf 107214597963792) (lf 945857082321043512) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 819738702581776408) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6241689621) (lf 81370235961352) (lf 6241689621) (lf 6241689621)) (node (lf 16846315739) (lf 945866978798223434) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892706443) (lf 136347495284771) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579221) (lf 7896125283639350624284) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725718491165) (lf 1062954524816015372) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304157634784) (lf 1062950674377408520) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 31337759301653) (lf 138549404860480) (lf 31337759301653) (lf 31337759301653)) (node (lf 138001394393267) (lf 963870381587218484) (lf 138001394393267) (lf 138001394393267)) (node (lf 7047274567) (lf 860280998456541222) (lf 7047274567) (lf 7047274567)) (node (lf 3457327) (lf 6936714443421567451156) (lf 3457327) (lf 3457327))) (node (node (lf 8117414155484147122316) (lf 963870381587218448) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 99739700883462732043010058) (lf 9150566947541339553850) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986896947) (lf 105015709057080) (lf 7986896947) (lf 7986896947)) (node (lf 3375457) (lf 7748479277853414228004) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9739988966106397196292) (lf 878304192119652376) (lf 909830483788464188) (lf 9739988966106397196292)) (node (lf 1053944578863022218) (lf 8265060162915189489688) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 2040023) (lf 14965833736) (lf 2040023) (lf 2040023)) (node (lf 16980598973) (lf 120953259155548) (lf 16980598973) (lf 16980598973))) (node (node (lf 5570453523) (lf 119852807651363) (lf 5570453523) (lf 5570453523)) (node (lf 65424767508519) (lf 102258474123310) (lf 65424767508519) (lf 65424767508519)) (node (lf 794719) (lf 105013293121556) (lf 794719) (lf 794719)) (node (lf 3260681) (lf 666609715362562060) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 1135026963804553306) (lf 1269787) (lf 1269787)) (node (lf 68723839311925) (lf 123151745286196) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315742795) (lf 1062954526560845862) (lf 7315742795) (lf 7315742795)) (node (lf 3522875) (lf 7453286327881157722132) (lf 3522875) (lf 3522875))) (node (node (lf 1564833) (lf 138546787123216) (lf 1564833) (lf 1564833)) (node (lf 42336231399437) (lf 117655261069376) (lf 42336231399437) (lf 42336231399437)) (node (lf 16913465586) (lf 103360468910140) (lf 16913465586) (lf 16913465586)) (node (lf 3178861) (lf 1062939679261524004) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 548883) (lf 3375485) (lf 8707709972986590625834) (lf 548883)) (node (lf 6509830161) (lf 7526974227183351070744) (lf 6509830161) (lf 6509830161)) (node (lf 43435743043599) (lf 9298167931624653324364) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150697582724241866934) (lf 14965850180) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13624369291) (lf 918820090991108124) (lf 1062960569982206020) (lf 13624369291)) (node (lf 25841409253391) (lf 837755296490569756) (lf 25841409253391) (lf 25841409253391)) (node (lf 138003407855819) (lf 860278797688422412) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105595) (lf 990873288056143880) (lf 2105595) (lf 2105595))) (node (node (lf 86321931657363) (lf 981891933365026870) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558581) (lf 1116994970222805038) (lf 35737953558581) (lf 35737953558581)) (node (lf 876647) (lf 860280998322323492) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 828739301813977100) (lf 3391773) (lf 3391773))) (node (node (lf 33537319477269) (lf 1134990677302771728) (lf 33537319477269) (lf 33537319477269)) (node (lf 70922862567481) (lf 1117015860944044084) (lf 70922862567481) (lf 70922862567481)) (node (lf 68727060930637) (lf 1062972119015325738) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227975) (lf 1062930883168206868) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 10939293760) (lf 990889780730953778) (lf 7158066364012550996100)) (node (lf 1315079680977813508) (lf 83567179104280) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 50033618214931) (lf 1117015860944175200) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389615731) (lf 111057050353734) (lf 8389615731) (lf 8389615731))) (node (node (lf 112710479093893) (lf 10939269166) (lf 112710479093893) (lf 112710479093893)) (node (lf 92487031301390908245950482) (lf 837755296893321244) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725718605901) (lf 122604942311436) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067577) (lf 828760191729549320) (lf 8658067577) (lf 8658067577))) (node (node (lf 10268893331) (lf 113262784528448) (lf 10268893331) (lf 10268893331)) (node (lf 136351858475160) (lf 1135020364117164078) (lf 136351858475160) (lf 136351858475160)) (node (lf 8929278100447367282850) (lf 1004413778584485924) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211559) (lf 1062926485121695756) (lf 3211559) (lf 3211559))) (node (node (lf 103914654638229) (lf 138546786975760) (lf 103914654638229) (lf 103914654638229)) (node (lf 12027736550504854511682) (lf 1116992771199991862) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943823) (lf 1004423675128807474) (lf 16040943823) (lf 16040943823)) (node (lf 3424597) (lf 801730898323456036) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1105927) (lf 112161125400592) (lf 909828284765225016) (lf 1105927)) (node (lf 1368229) (lf 9297996766251510611992) (lf 1368229) (lf 1368229)) (node (lf 1761367) (lf 122606552645640) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 111063493050442) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 18143082815497) (lf 100060054863924) (lf 18143082815497) (lf 18143082815497)) (node (lf 33538930286629) (lf 9150503880653881835548) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709890977949) (lf 738671709124853780) (lf 123709890977949) (lf 123709890977949)) (node (lf 3219847) (lf 945859281344233480) (lf 3219847) (lf 3219847))) (node (node (lf 10330428900450345598996) (lf 112161125695564) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227824150620029098) (lf 1116992771199516724) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6912794663) (lf 1004403883113906214) (lf 6912794663) (lf 6912794663)) (node (lf 3227955) (lf 8117306064141126238228) (lf 3227955) (lf 3227955))) (node (node (lf 270351) (lf 102258876825616) (lf 270351) (lf 270351)) (node (lf 120410416455883) (lf 963882476215304256) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056435) (lf 1004413779926663224) (lf 2056435) (lf 2056435)) (node (lf 3490145) (lf 90164651655204) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1188963496839159812) (lf 107212584779800) (lf 1062952873400762428) (lf 1188963496839159812)) (node (lf 1941675) (lf 7896134288639582126104) (lf 1941675) (lf 1941675)) (node (lf 1843353) (lf 115461539381256) (lf 1843353) (lf 1843353)) (node (lf 141304224522429) (lf 129755190755432) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14161191059) (lf 123156241842228) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258007) (lf 117653515960366) (lf 65424633258007) (lf 65424633258007)) (node (lf 1843423) (lf 81370236370964) (lf 1843423) (lf 1843423)) (node (lf 3244301) (lf 6789140486433576091660) (lf 3244301) (lf 3244301))) (node (node (lf 6107144219) (lf 1135030262339436640) (lf 6107144219) (lf 6107144219)) (node (lf 11658900736126696767516) (lf 963882476215304244) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16040960235) (lf 860288695306485802) (lf 16040960235) (lf 16040960235)) (node (lf 3350935) (lf 6936804515414115024916) (lf 3350935) (lf 3350935))) (node (node (lf 1564827) (lf 1117004865827602448) (lf 1564827) (lf 1564827)) (node (lf 59929625468997) (lf 1117015860944044096) (lf 59929625468997) (lf 59929625468997)) (node (lf 2023543) (lf 122608163536956) (lf 2023543) (lf 2023543)) (node (lf 3342701) (lf 801731997700866086) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 93465468239914) (lf 1204357)) (node (lf 15100813465) (lf 9150287705672744402968) (lf 15100813465) (lf 15100813465)) (node (lf 13893197967) (lf 8265105228598277226574) (lf 13893197967) (lf 13893197967)) (node (lf 1693423836756623464) (lf 115455096930372) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 15944059559947) (lf 981874339434151964) (lf 120953259130948) (lf 15944059559947)) (node (lf 11142328850567594852366) (lf 85769423536156) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8191345281055680184474) (lf 860285394758287372) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105535) (lf 846766893925957640) (lf 2105535) (lf 2105535))) (node (node (lf 85772108734610) (lf 107214866481210) (lf 85772108734610) (lf 85772108734610)) (node (lf 66524816023607) (lf 117653516058670) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925349) (lf 860288694903832612) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 828739304229896204) (lf 3359007) (lf 3359007))) (node (node (lf 51131384569869) (lf 981870486713761808) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601568) (lf 1135043453861691444) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13429788193594314408012) (lf 846774592856358962) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3162443) (lf 8707773011286746021908) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483101701) (lf 89620398407696) (lf 846777889579302968) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 981868287690702872) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1089990970954113218) (lf 105015709261880) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255332443) (lf 120959097602118) (lf 8255332443) (lf 8255332443))) (node (node (lf 1171471) (lf 112155286855726) (lf 1171471) (lf 1171471)) (node (lf 133603213598867) (lf 9297996768450533867548) (lf 133603213598867) (lf 133603213598867)) (node (lf 8389402717) (lf 945832893937762316) (lf 8389402717) (lf 8389402717)) (node (lf 8658034801) (lf 990889780730806280) (lf 8658034801) (lf 8658034801))) (node (node (lf 12282159251) (lf 119859854393408) (lf 12282159251) (lf 12282159251)) (node (lf 67624059232299) (lf 1117015860944044078) (lf 67624059232299) (lf 67624059232299)) (node (lf 7047258149) (lf 990896932388569124) (lf 7047258149) (lf 7047258149)) (node (lf 3162411) (lf 8117513225325939146764) (lf 3162411) (lf 3162411))) (node (node (lf 103914386137229) (lf 112155286732816) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217821735768159698950) (lf 1135009369000771642) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 70926084186217) (lf 1062947375842844722) (lf 70926084186217) (lf 70926084186217)) (node (lf 3490135) (lf 828752495953510436) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2617368583) (lf 123156241842192) (lf 7748542339243313807416) (lf 2617368583)) (node (lf 12349391012) (lf 981868287690801176) (lf 12349391012) (lf 12349391012)) (node (lf 12618104422856248573974) (lf 105015306240008) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68726792364093) (lf 1062972121162809418) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1224996691971768328) (lf 4295393315) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 93089501971846011145191444) (lf 8043744272225569259548) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 139103322218701) (lf 1004396185324437524) (lf 139103322218701) (lf 139103322218701)) (node (lf 3318163) (lf 6979878920) (lf 3318163) (lf 3318163))) (node (node (lf 101715094462613) (lf 1135020366734786638) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548349) (lf 1008908577555300404) (lf 1548349) (lf 1548349)) (node (lf 66528037642343) (lf 122606687125542) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424567) (lf 6936723450620822208532) (lf 3424567) (lf 3424567))) (node (node (lf 516123) (lf 1116994970222805008) (lf 516123) (lf 516123)) (node (lf 8634058124478226456770) (lf 1117004865827602496) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880243) (lf 990893079467360312) (lf 16577880243) (lf 16577880243)) (node (lf 3195235) (lf 90166933356580) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2885787659) (lf 918841536568459288) (lf 909830485801779260) (lf 2885787659)) (node (lf 15906349227) (lf 8043744270026546003992) (lf 15906349227) (lf 15906349227)) (node (lf 1794139) (lf 120952655151112) (lf 1794139) (lf 1794139)) (node (lf 139104127525053) (lf 738667307118723080) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14161240211) (lf 7516741684) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 136347495333934) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 1004413777510744084) (lf 1843297) (lf 1843297)) (node (lf 3408145) (lf 8707601870102859120652) (lf 3408145) (lf 3408145))) (node (node (lf 10537361547) (lf 83565970915344) (lf 10537361547) (lf 10537361547)) (node (lf 16980091067) (lf 1135019264605519924) (lf 16980091067) (lf 16980091067)) (node (lf 16040943819) (lf 105014769516586) (lf 16040943819) (lf 16040943819)) (node (lf 3473729) (lf 8117396136133673811988) (lf 3473729) (lf 3473729))) (node (node (lf 1826967) (lf 1008923970718318608) (lf 1826967) (lf 1826967)) (node (lf 14832738507) (lf 7896134317226884448332) (lf 14832738507) (lf 14832738507)) (node (lf 8121147447) (lf 1004418178241675324) (lf 8121147447) (lf 8121147447)) (node (lf 3457393) (lf 8707709970787567370278) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 90117) (lf 3375481) (lf 8707773021182350671910) (lf 90117)) (node (lf 2214830097) (lf 123152819290128) (lf 2214830097) (lf 2214830097)) (node (lf 130305886871693) (lf 9150548943038434689100) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712130791) (lf 105015977771068) (lf 16712130791) (lf 16712130791))) (node (node (lf 9597722763) (lf 89620667023388) (lf 8707854098070271393852) (lf 9597722763)) (node (lf 1548429) (lf 9298140881439586730008) (lf 1548429) (lf 1548429)) (node (lf 104576584825608357357961242) (lf 129749620613128) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007735) (lf 76970511663112) (lf 1007735) (lf 1007735))) (node (node (lf 29139004465171) (lf 138549404860468) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968320663) (lf 1116992771199516718) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585337444088922144) (lf 81370840555540) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3277077) (lf 765688907030675468) (lf 3277077) (lf 3277077))) (node (node (lf 12550627467) (lf 918817891967762448) (lf 12550627467) (lf 12550627467)) (node (lf 532543) (lf 1008923970718318644) (lf 532543) (lf 532543)) (node (lf 9224444023324234301610) (lf 1004418177033715754) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195205) (lf 8117414150532183326740) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335431) (lf 3506559) (lf 846774591044419634) (lf 1335431)) (node (lf 352291) (lf 927825091356901400) (lf 352291) (lf 352291)) (node (lf 1843407) (lf 9298167932724164952142) (lf 1843407) (lf 1843407)) (node (lf 1693423836756508728) (lf 12818645060) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 9887797105876965343236) (lf 10939170862) (lf 945866979402203210) (lf 9887797105876965343236)) (node (lf 30240126951443) (lf 85766202359836) (lf 30240126951443) (lf 30240126951443)) (node (lf 6510321755) (lf 860290892316508172) (lf 6510321755) (lf 6510321755)) (node (lf 2023663) (lf 990882084149297160) (lf 2023663) (lf 2023663))) (node (node (lf 1677910035) (lf 102265521045562) (lf 1677910035) (lf 1677910035)) (node (lf 66524816023577) (lf 138546787123246) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990887) (lf 90166329376804) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 846753702739410956) (lf 3178789) (lf 3178789))) (node (node (lf 85837127663780156267462668) (lf 4295344144) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 614467) (lf 1116992771199598646) (lf 614467) (lf 614467)) (node (lf 16980484301) (lf 105015306403890) (lf 16980484301) (lf 16980484301)) (node (lf 3457359) (lf 6936723459416915230756) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483200005) (lf 10939170832) (lf 8707709980683172020280) (lf 2483200005)) (node (lf 56628540203047) (lf 819738699360550936) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241804357) (lf 76972189384712) (lf 6241804357) (lf 6241804357)) (node (lf 16980599019) (lf 129755190755398) (lf 16980599019) (lf 16980599019))) (node (node (lf 3154239499) (lf 123156241842222) (lf 3154239499) (lf 3154239499)) (node (lf 8929061901273685835922) (lf 85769423683612) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8389369933) (lf 105012756545548) (lf 8389369933) (lf 8389369933)) (node (lf 8657838145) (lf 909828284765110280) (lf 8657838145) (lf 8657838145))) (node (node (lf 7896026202252887867526) (lf 10939662400) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550665754) (lf 837769590141796404) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876133) (lf 1062954526426628132) (lf 1876133) (lf 1876133)) (node (lf 3326251) (lf 6125057704176870785044) (lf 3326251) (lf 3326251))) (node (node (lf 8117288054694580748428) (lf 138546787024912) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 58829979639883) (lf 7896134307331279798330) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657395039200706664) (lf 105015709040696) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3539291) (lf 8707691955289546227748) (lf 3539291) (lf 3539291)))) (node (node (node (lf 91269532598407) (lf 107212584632344) (lf 990893080071340088) (lf 91269532598407)) (node (lf 10994736881380117200906) (lf 7600977376260437671960) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1843415) (lf 122608163454984) (lf 1843415) (lf 1843415)) (node (lf 14020102025498287898684) (lf 1062964968028889170) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 3422740499) (lf 112155286855732) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 9150593952646429409308) (lf 1499191) (lf 1499191)) (node (lf 1008927827197264028) (lf 860290892853379092) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3178761) (lf 6789068428839538032652) (lf 3178761) (lf 3178761))) (node (node (lf 12416393365) (lf 1008926174237950042) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860085) (lf 113254932676660) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925227) (lf 1004418176765280294) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 6936777493816350752788) (lf 3359035) (lf 3359035))) (node (node (lf 1319067) (lf 123151745286160) (lf 1319067) (lf 1319067)) (node (lf 1679437) (lf 1117005965339246656) (lf 1679437) (lf 1679437)) (node (lf 16980582629) (lf 1062954527768805432) (lf 16980582629) (lf 16980582629)) (node (lf 3211625) (lf 8707773020082839044132) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 155655) (lf 3539321) (lf 828755796904312874) (lf 155655)) (node (lf 4362346521) (lf 702645108243398680) (lf 4362346521) (lf 4362346521)) (node (lf 130306960629901) (lf 9298140910026889052236) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577880247) (lf 1062972120223285308) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476787339) (lf 837759151358033948) (lf 129749620408388) (lf 11476787339)) (node (lf 15906349221) (lf 1116976278525575192) (lf 15906349221) (lf 15906349221)) (node (lf 121510733439131) (lf 1004384090159480844) (lf 121510733439131) (lf 121510733439131)) (node (lf 974943) (lf 846758097832804360) (lf 974943) (lf 974943))) (node (node (lf 3556974613) (lf 100066497396790) (lf 3556974613) (lf 3556974613)) (node (lf 9076653869361651826838) (lf 963872580610506798) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 1062972117538930708) (lf 843877) (lf 843877)) (node (lf 3490073) (lf 8117369110137863028748) (lf 3490073) (lf 3490073))) (node (node (lf 15944730714125) (lf 1008889885857349648) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564859) (lf 1117012562409111604) (lf 1564859) (lf 1564859)) (node (lf 68726792478797) (lf 122606955855914) (lf 68726792478797) (lf 68726792478797)) (node (lf 3342661) (lf 909808493555908628) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597579) (lf 89620667195420) (lf 8707709977384637136946) (lf 1597579)) (node (lf 1400995) (lf 1134990677302951960) (lf 1400995) (lf 1400995)) (node (lf 6107619411) (lf 9298167937122211463254) (lf 6107619411) (lf 6107619411)) (node (lf 2039993) (lf 129749620613188) (lf 2039993) (lf 2039993))) (node (node (lf 10537246859) (lf 107214597963822) (lf 1062960569982451786) (lf 10537246859)) (node (lf 63225878470707) (lf 1116978477548339228) (lf 63225878470707) (lf 63225878470707)) (node (lf 6241869901) (lf 122604942295052) (lf 6241869901) (lf 6241869901)) (node (lf 1958079) (lf 828755793682972680) (lf 1958079) (lf 1958079))) (node (node (lf 3691175955) (lf 112155286855744) (lf 3691175955) (lf 3691175955)) (node (lf 16711622839) (lf 1135019264605519918) (lf 16711622839) (lf 16711622839)) (node (lf 1925283) (lf 122606552924196) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 945832893065232396) (lf 3309861) (lf 3309861))) (node (node (lf 121506572230805) (lf 123151745138704) (lf 121506572230805) (lf 121506572230805)) (node (lf 6778626117) (lf 8265069186607118663734) (lf 6778626117) (lf 6778626117)) (node (lf 7584211023) (lf 1004418177570586674) (lf 7584211023) (lf 7584211023)) (node (lf 3195219) (lf 6789203550022498926628) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11074117765) (lf 102265520603152) (lf 990893079265837112) (lf 11074117765)) (node (lf 12282290311) (lf 9150404799263056248856) (lf 12282290311) (lf 12282290311)) (node (lf 186923151409172) (lf 122605478772744) (lf 186923151409172) (lf 186923151409172)) (node (lf 16846250203) (lf 1004418179181199434) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892706439) (lf 136347495456814) (lf 13892706439) (lf 13892706439)) (node (lf 33538661834789) (lf 8043699236229295472668) (lf 33538661834789) (lf 33538661834789)) (node (lf 105181121531399715726917660) (lf 1062926485121916940) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 3162371) (lf 103358656905224) (lf 3162371) (lf 3162371))) (node (node (lf 31337759301641) (lf 138551552344128) (lf 31337759301641) (lf 31337759301641)) (node (lf 102816351084699) (lf 981884780365135924) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274535) (lf 860285396503117862) (lf 7047274535) (lf 7047274535)) (node (lf 3506479) (lf 738671707312914452) (lf 3506479) (lf 3506479))) (node (node (lf 8117414157133615890572) (lf 981884780365135888) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 99740291179273090748661770) (lf 9298140900131284402234) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255332403) (lf 101161445670968) (lf 8255332403) (lf 8255332403)) (node (lf 3408225) (lf 8117414159328276348964) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9739988966106397196292) (lf 83567178965016) (lf 945859281344299068) (lf 9739988966106397196292)) (node (lf 1400997) (lf 918817894384107544) (lf 1400997) (lf 1400997)) (node (lf 1761433) (lf 12818366472) (lf 1761433) (lf 1761433)) (node (lf 17249050861) (lf 122610311299164) (lf 17249050861) (lf 17249050861))) (node (node (lf 10134659219) (lf 119857706909748) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508503) (lf 4295393326) (lf 65424767508503) (lf 65424767508503)) (node (lf 778331) (lf 81370236354580) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 7453151215494289850380) (lf 3293449) (lf 3293449))) (node (node (lf 1946378259) (lf 123156241973344) (lf 1946378259) (lf 1946378259)) (node (lf 68723839311901) (lf 7516717108) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315742763) (lf 1062972118746890278) (lf 7315742763) (lf 7315742763)) (node (lf 3244349) (lf 8117369114535909539860) (lf 3244349) (lf 3244349))) (node (node (lf 1826977) (lf 963882476215304208) (lf 1826977) (lf 1826977)) (node (lf 59929625469003) (lf 1135024762163740736) (lf 59929625469003) (lf 59929625469003)) (node (lf 16644980964) (lf 122608163520572) (lf 16644980964) (lf 16644980964)) (node (lf 3195245) (lf 6789167522324991524902) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 93463186538538) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 8043483061248158040088) (lf 6510092321) (lf 6510092321)) (node (lf 12322920488879339945998) (lf 1117004865827897420) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2039929) (lf 111063492804676) (lf 2039929) (lf 2039929))) (node (node (lf 13624500363) (lf 918823944650850332) (lf 990907372917112900) (lf 13624500363)) (node (lf 61026049810471) (lf 85766202310684) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410684874907) (lf 1004393985764278284) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105591) (lf 1062930883167813640) (lf 2105591) (lf 2105591))) (node (node (lf 86321931657349) (lf 1008913531129298998) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772813337) (lf 1135009369000722478) (lf 31339772813337) (lf 31339772813337)) (node (lf 942183) (lf 1004396186398179364) (lf 942183) (lf 942183)) (node (lf 3473693) (lf 828739301948194828) (lf 3473693) (lf 3473693))) (node (node (lf 33537050976269) (lf 85765396856848) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806208975238779568160) (lf 1135030259721961524) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 68726792429645) (lf 860288695843356722) (lf 68726792429645) (lf 68726792429645)) (node (lf 3260743) (lf 990873288056553492) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 112161125400643) (lf 97863514751026) (lf 1089541)) (node (lf 1315106070263537698) (lf 918817891967991832) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 63227757748243) (lf 1135030259722092640) (lf 63227757748243) (lf 63227757748243)) (node (lf 8389615723) (lf 122609103093830) (lf 8389615723) (lf 8389615723))) (node (node (lf 13758472325) (lf 4496818222) (lf 13758472325) (lf 13758472325)) (node (lf 92487031319405306755432466) (lf 7527109337371195686940) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398229021) (lf 909832137485139980) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067569) (lf 846774590507466760) (lf 8658067569) (lf 8658067569))) (node (node (lf 10268893319) (lf 117658683621440) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 1008923970718318638) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 945860936114782244) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 8117477196528920117260) (lf 3227943) (lf 3227943))) (node (node (lf 121506840682645) (lf 100059182432272) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027664488512300269574) (lf 918836583665762362) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911055) (lf 105015306682418) (lf 16040911055) (lf 16040911055)) (node (lf 3359063) (lf 8117369123332002562084) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1543577607) (lf 113260637044752) (lf 990893079265853496) (lf 1543577607)) (node (lf 12416508069) (lf 918817891968090136) (lf 12416508069) (lf 12416508069)) (node (lf 65426781003847) (lf 105014500835336) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072701) (lf 122609103339594) (lf 2072701) (lf 2072701))) (node (node (lf 1224988445433233416) (lf 102265520603188) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 33538930286613) (lf 9298077833243826683932) (lf 33538930286613) (lf 33538930286613)) (node (lf 139103053766861) (lf 1004392886789505044) (lf 139103053766861) (lf 139103053766861)) (node (lf 3227907) (lf 990895278289027080) (lf 3227907) (lf 3227907))) (node (node (lf 10330428896601853558792) (lf 981897979403911246) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227824150620029082) (lf 1135007169977434164) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040911015) (lf 860290894061338662) (lf 16040911015) (lf 16040911015)) (node (lf 3277107) (lf 738671709728833556) (lf 3277107) (lf 3277107))) (node (node (lf 778273) (lf 918836583665713168) (lf 778273) (lf 778273)) (node (lf 129207314784459) (lf 981896874993221696) (lf 129207314784459) (lf 129207314784459)) (node (lf 1990867) (lf 945860937456959544) (lf 1990867) (lf 1990867)) (node (lf 3514795) (lf 909817289648930852) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138699) (lf 918817891967852568) (lf 990895278289109052) (lf 1138699)) (node (lf 11476967565) (lf 8265069170114444247064) (lf 11476967565) (lf 11476967565)) (node (lf 16711950489) (lf 115455096930312) (lf 16711950489) (lf 16711950489)) (node (lf 16980484317) (lf 129749620686943) (lf 16980484317) (lf 16980484317))) (node (node (lf 12013723795) (lf 123151745310772) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 119852807651374) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827035) (lf 122605479182356) (lf 1827035) (lf 1827035)) (node (lf 3293453) (lf 738667309266403340) (lf 3293453) (lf 3293453))) (node (node (lf 3959644179) (lf 136350381572208) (lf 3959644179) (lf 3959644179)) (node (lf 11658900734477227950108) (lf 981896874993221684) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16846266603) (lf 828755796300333098) (lf 16846266603) (lf 16846266603)) (node (lf 3375425) (lf 828743699860488212) (lf 3375425) (lf 3375425))) (node (node (lf 1826971) (lf 963883575726948368) (lf 1826971) (lf 1826971)) (node (lf 51132458639373) (lf 1135030259721961536) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121147507) (lf 909832140706365500) (lf 8121147507) (lf 8121147507)) (node (lf 3285391) (lf 6936804525309719674918) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 6936804531906789441586) (lf 1335429)) (node (lf 123156108116120) (lf 83566373748760) (lf 123156108116120) (lf 123156108116120)) (node (lf 16040714383) (lf 9298122896727891165262) (lf 16040714383) (lf 16040714383)) (node (lf 13872528070710259417144) (lf 122609640030276) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 42332338626571) (lf 1008895937198424092) (lf 1062970465587003460) (lf 42332338626571)) (node (lf 11142328850567594819598) (lf 1116978477548290076) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956933029675162) (lf 801717705861644300) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056439) (lf 90164517175304) (lf 2056439) (lf 2056439))) (node (node (lf 83572884127876) (lf 918836589504331834) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524279136281) (lf 119852807749678) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 1004403882979688484) (lf 1990885) (lf 1990885)) (node (lf 3408159) (lf 8707691942095406694412) (lf 3408159) (lf 3408159))) (node (node (lf 85835946946058649289785356) (lf 1008892084880637968) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705568800) (lf 7527109351664846848054) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13429788191944845590604) (lf 1004406082942500914) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3244363) (lf 945837292588253204) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630585349) (lf 83567380201488) (lf 846777889713520696) (lf 4630585349)) (node (lf 1351813) (lf 1008889885857579032) (lf 1351813) (lf 1351813)) (node (lf 981902380672499858) (lf 105015977697340) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255332411) (lf 120952655151174) (lf 8255332411) (lf 8255332411))) (node (node (lf 1140973579) (lf 113260637044782) (lf 1140973579) (lf 1140973579)) (node (lf 837769598262853778) (lf 918820090991345692) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510321693) (lf 1004418175020449804) (lf 6510321693) (lf 6510321693)) (node (lf 8658034785) (lf 1062947375842476040) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429642899) (lf 123151745286179) (lf 14429642899) (lf 14429642899)) (node (lf 32439015923739) (lf 1135030259721961518) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693637) (lf 990882084351082532) (lf 7315693637) (lf 7315693637)) (node (lf 3195179) (lf 8707809035685718540300) (lf 3195179) (lf 3195179))) (node (node (lf 121506572181645) (lf 119852807651344) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663051) (lf 7896125300132025040954) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242088) (lf 1062972119552196658) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3539287) (lf 828752496087728164) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2617434119) (lf 123158389325840) (lf 8117477220718175928376) (lf 2617434119)) (node (lf 1400875) (lf 1008889885857677336) (lf 1400875) (lf 1400875)) (node (lf 16577650899) (lf 122607492284424) (lf 16577650899) (lf 16577650899)) (node (lf 14020102025499227553884) (lf 990907373118521426) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1204243) (lf 10939269172) (lf 1204243) (lf 1204243)) (node (lf 11363464596172608782356) (lf 8265105201110486532124) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 123709890863261) (lf 860285395295158292) (lf 123709890863261) (lf 123709890863261)) (node (lf 3326211) (lf 111057654333448) (lf 3326211) (lf 3326211))) (node (node (lf 10268893333) (lf 981902379597906006) (lf 10268893333) (lf 10268893333)) (node (lf 35738222026805) (lf 102262098051124) (lf 35738222026805) (lf 35738222026805)) (node (lf 66528037642341) (lf 105014501097510) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506487) (lf 747678906567671828) (lf 3506487) (lf 3506487))) (node (node (lf 778267) (lf 112155286831120) (lf 778267) (lf 778267)) (node (lf 8043708269824413548682) (lf 1135019264605519936) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846315731) (lf 1004423675531460664) (lf 16846315731) (lf 16846315731)) (node (lf 3228003) (lf 1062939679261229092) (lf 3228003) (lf 3228003)))) (node (node (node (lf 5033271307) (lf 1008895936929988632) (lf 8707773033276978577468) (lf 5033271307)) (node (lf 15906201741) (lf 8265105198911463276568) (lf 15906201741) (lf 15906201741)) (node (lf 51133398278219) (lf 122610311200776) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513899808129212) (lf 801717702841434120) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14161436819) (lf 13087146036) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 138546787024942) (lf 135802102669491) (lf 135802102669491)) (node (lf 1585337444088922204) (lf 1004418175557320724) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3457297) (lf 6567788564747913576460) (lf 3457297) (lf 3457297))) (node (node (lf 12550643867) (lf 83566373568528) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021021) (lf 1008919572671742004) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040943787) (lf 122606955561002) (lf 16040943787) (lf 16040943787)) (node (lf 3506497) (lf 828743702276407316) (lf 3506497) (lf 3506497))) (node (node (lf 1564815) (lf 1117010363385823248) (lf 1564815) (lf 1564815)) (node (lf 15906480331) (lf 8043708269816829296716) (lf 15906480331) (lf 15906480331)) (node (lf 7986896983) (lf 990896933999181884) (lf 7986896983) (lf 7986896983)) (node (lf 3482023) (lf 91264163282982) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 6936777505910978658346) (lf 286725)) (node (lf 4362346525) (lf 1117015860944044048) (lf 4362346525) (lf 4362346525)) (node (lf 15906611405) (lf 9298122895628379537484) (lf 15906611405) (lf 15906611405)) (node (lf 16712130775) (lf 122608163815484) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403029131) (lf 89620667072540) (lf 1062952873401057340) (lf 10403029131)) (node (lf 1941693) (lf 1008889886931681304) (lf 1941693) (lf 1941693)) (node (lf 104576584825608357357895706) (lf 129757338238984) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007727) (lf 738671705165299720) (lf 1007727) (lf 1007727))) (node (node (lf 1946329107) (lf 138546787147828) (lf 1946329107) (lf 1946329107)) (node (lf 7010591510958326464662) (lf 102258876825646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843421) (lf 122605479460884) (lf 1843421) (lf 1843421)) (node (lf 3293461) (lf 6936777489418304241676) (lf 3293461) (lf 3293461))) (node (node (lf 14698111115) (lf 927825091356721168) (lf 14698111115) (lf 14698111115)) (node (lf 516155) (lf 117655261069364) (lf 516155) (lf 516155)) (node (lf 1941613) (lf 990896932791222314) (lf 1941613) (lf 1941613)) (node (lf 3227973) (lf 846758100785922068) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597575) (lf 3539327) (lf 7748479285549995622450) (lf 1597575)) (node (lf 417827) (lf 1008889885857529880) (lf 417827) (lf 417827)) (node (lf 1843405) (lf 8265123247394833252438) (lf 1843405) (lf 1843405)) (node (lf 2040055) (lf 6980100164) (lf 2040055) (lf 2040055))) (node (node (lf 9887797112474236461066) (lf 4496719918) (lf 8707809069770579001418) (lf 9887797112474236461066)) (node (lf 63225610018867) (lf 918820090991247388) (lf 63225610018867) (lf 63225610018867)) (node (lf 53332555817037) (lf 1004406080392364044) (lf 53332555817037) (lf 53332555817037)) (node (lf 2023647) (lf 90166933094408) (lf 2023647) (lf 2023647))) (node (node (lf 1677910023) (lf 1116994973108994106) (lf 1677910023) (lf 1677910023)) (node (lf 11511056563710617616408) (lf 1008918473160097838) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1892515) (lf 122606552907812) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 8707709956493916209164) (lf 3195173) (lf 3195173))) (node (node (lf 85837127663781805736230924) (lf 112155286683664) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 680003) (lf 7896125297933001785398) (lf 680003) (lf 680003)) (node (lf 1135037413930598604) (lf 122607492448306) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3490127) (lf 6789167521225479897124) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4630683653) (lf 13086654480) (lf 101159767932984) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 7527091320773662916632) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6241804309) (lf 122604941836296) (lf 6241804309) (lf 6241804309)) (node (lf 16980599003) (lf 129749620613190) (lf 16980599003) (lf 16980599003))) (node (node (lf 3154239495) (lf 123151745310766) (lf 3154239495) (lf 3154239495)) (node (lf 33538930286643) (lf 1116978477548437532) (lf 33538930286643) (lf 33538930286643)) (node (lf 6241755165) (lf 76972794044428) (lf 6241755165) (lf 6241755165)) (node (lf 17249050873) (lf 945857082320945160) (lf 17249050873) (lf 17249050873))) (node (node (lf 1253401) (lf 13087146048) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 100059853537332) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892455) (lf 1062939679261450276) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 6567779561946705330196) (lf 3359023) (lf 3359023))) (node (node (lf 8117414157133615939732) (lf 100059853537296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 50033081278475) (lf 8265069188806141919290) (lf 50033081278475) (lf 50033081278475)) (node (lf 1990771) (lf 101161445654584) (lf 1990771) (lf 1990771)) (node (lf 3277149) (lf 846766894463025188) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13745036271623) (lf 89620398637080) (lf 8707854095871248138296) (lf 13745036271623)) (node (lf 12550758539) (lf 7896125281440327368728) (lf 12550758539) (lf 12550758539)) (node (lf 16711950551) (lf 12818350088) (lf 16711950551) (lf 16711950551)) (node (lf 16980599021) (lf 1062972121699680338) (lf 16980599021) (lf 16980599021))) (node (node (lf 3422773267) (lf 113262784528436) (lf 3422773267) (lf 3422773267)) (node (lf 31339772796967) (lf 9298167905236374257692) (lf 31339772796967) (lf 31339772796967)) (node (lf 1135030266232520860) (lf 846758100181942292) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3211529) (lf 6936642381429482881036) (lf 3211529) (lf 3211529))) (node (node (lf 12416458905) (lf 1008926169741606979) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860061) (lf 117653516058676) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449976939) (lf 990896932522786854) (lf 7449976939) (lf 7449976939)) (node (lf 3391803) (lf 801722102096216084) (lf 3391803) (lf 3391803))) (node (node (lf 1319063) (lf 7516717072) (lf 1319063) (lf 1319063)) (node (lf 51132458688581) (lf 981902372551442496) (lf 51132458688581) (lf 51132458688581)) (node (lf 138555110080740) (lf 1062972119954849848) (lf 138555110080740) (lf 138555110080740)) (node (lf 3309929) (lf 8117513238520078680100) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 286727) (lf 3187075) (lf 8707691958588081111082) (lf 286727)) (node (lf 6509830169) (lf 6715317487938654404632) (lf 6509830169) (lf 6509830169)) (node (lf 1062970472097464460) (lf 1008918474234003532) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577781943) (lf 12818366532) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624270987) (lf 89620667170844) (lf 990902974870536260) (lf 13624270987)) (node (lf 15906152589) (lf 1134990677303492632) (lf 15906152589) (lf 15906152589)) (node (lf 138003542139083) (lf 860277698176778252) (lf 138003542139083) (lf 138003542139083)) (node (lf 909407) (lf 81368424022024) (lf 909407) (lf 909407))) (node (node (lf 3557007381) (lf 918834390481076278) (lf 3557007381) (lf 3557007381)) (node (lf 9076653868811560468630) (lf 1008908577555300398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876645) (lf 860278799299035172) (lf 876645) (lf 876645)) (node (lf 3522841) (lf 8707664920497642422284) (lf 3522841) (lf 3522841))) (node (node (lf 33537051025421) (lf 83570400100368) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564855) (lf 1135026961187029044) (lf 1564855) (lf 1564855)) (node (lf 68727060930661) (lf 1062954526829281322) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162439) (lf 990873288056537108) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 10939293742) (lf 97861233049650) (lf 1335443)) (node (lf 1466531) (lf 819738698689445912) (lf 1466531) (lf 1466531)) (node (lf 7718232147) (lf 9150593986731289870426) (lf 7718232147) (lf 7718232147)) (node (lf 17249018041) (lf 129757338239044) (lf 17249018041) (lf 17249018041))) (node (node (lf 112710479093899) (lf 102265520603182) (lf 990907373722501202) (lf 112710479093899)) (node (lf 63225878437907) (lf 1134992876326256668) (lf 63225878437907) (lf 63225878437907)) (node (lf 8389369947) (lf 105012756267020) (lf 8389369947) (lf 8389369947)) (node (lf 9445859000902036996286) (lf 846770192460890120) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838659603) (lf 112163272884288) (lf 5838659603) (lf 5838659603)) (node (lf 136901614297241) (lf 1008919572671741998) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990851) (lf 909832139095752740) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 990868890010025996) (lf 3326245) (lf 3326245))) (node (node (lf 121506572230797) (lf 7516569616) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953940561512599404548) (lf 8265123229802647207990) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584210991) (lf 990896933328093234) (lf 7584210991) (lf 7584210991)) (node (lf 3277139) (lf 6936777502612443775012) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11074183301) (lf 10939269136) (lf 101162049634360) (lf 11074183301)) (node (lf 15503646887) (lf 837753097870065688) (lf 15503646887) (lf 15503646887)) (node (lf 186922480205844) (lf 105014366601224) (lf 186922480205844) (lf 186922480205844)) (node (lf 16846250171) (lf 990902975072010314) (lf 16846250171) (lf 16846250171))) (node (node (lf 113259295359110) (lf 138546786975779) (lf 113259295359110) (lf 113259295359110)) (node (lf 33538661834773) (lf 8265060165114212745244) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709890977997) (lf 1062972117002059788) (lf 123709890977997) (lf 123709890977997)) (node (lf 3187075) (lf 103358791122952) (lf 3187075) (lf 3187075))) (node (node (lf 31337759285257) (lf 981896879892283468) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109995) (lf 1008906378532012084) (lf 138001260109995) (lf 138001260109995)) (node (lf 7986798663) (lf 1004400584578973734) (lf 7986798663) (lf 7986798663)) (node (lf 3522863) (lf 7453223277486374420500) (lf 3522863) (lf 3522863))) (node (node (lf 270363) (lf 1008906378532012048) (lf 270363) (lf 270363)) (node (lf 99740291233316286277107722) (lf 9298167921729048674362) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7718199347) (lf 122607895101496) (lf 7718199347) (lf 7718199347)) (node (lf 3440993) (lf 846766896878944292) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1188959098322862084) (lf 89620398735384) (lf 990895278289092668) (lf 1188959098322862084)) (node (lf 1548459) (lf 9150503878454858579992) (lf 1548459) (lf 1548459)) (node (lf 16711868569) (lf 111063492804616) (lf 16711868569) (lf 16711868569)) (node (lf 17249050845) (lf 1062970471157170268) (lf 17249050845) (lf 17249050845))) (node (node (lf 10403094675) (lf 119859854393396) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 112155286732846) (lf 30239992635415) (lf 30239992635415)) (node (lf 778327) (lf 122605479165972) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 8117234002149041668108) (lf 3326217) (lf 3326217))) (node (node (lf 1946378251) (lf 123158389456992) (lf 1946378251) (lf 1946378251)) (node (lf 68723570810909) (lf 136347495432244) (lf 68723570810909) (lf 68723570810909)) (node (lf 8255266859) (lf 860285396771553322) (lf 8255266859) (lf 8255266859)) (node (lf 3277117) (lf 801722104512135188) (lf 3277117) (lf 3277117))) (node (node (lf 1269911) (lf 981896874993221648) (lf 1269911) (lf 1269911)) (node (lf 51132458688525) (lf 1008926169741606976) (lf 51132458688525) (lf 51132458688525)) (node (lf 16913416420) (lf 105015977492540) (lf 16913416420) (lf 16913416420)) (node (lf 3244397) (lf 6936741474914936373286) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 909820588183814186) (lf 1106053)) (node (lf 10805813401) (lf 8264843990133075312664) (lf 10805813401) (lf 10805813401)) (node (lf 12322920488879339913230) (lf 1135019264605814860) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528440295481) (lf 122609103093828) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7453250302387237781643) (lf 918820090991370268) (lf 115455700910148) (lf 7453250302387237781643)) (node (lf 11142112669538808283150) (lf 918820090991198236) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 138003407855771) (lf 860280996711710732) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105583) (lf 801730896981164040) (lf 2105583) (lf 2105583))) (node (node (lf 702645114753925252) (lf 100066497790006) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524279136309) (lf 112155286831150) (lf 66524279136309) (lf 66524279136309)) (node (lf 106994141370981130044981282) (lf 860285396368900132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 7453313345080875483148) (lf 3490077) (lf 3490077))) (node (node (lf 51129237020685) (lf 85766202163216) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705601592) (lf 136347495825460) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13429788193594314408036) (lf 1004403883919212594) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293511) (lf 8117477200926966628372) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 113260637044803) (lf 1062947375842623538) (lf 872488965)) (node (lf 1315106069256880132) (lf 927825091356950552) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 102158438020456222074355730) (lf 105013293342740) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389615707) (lf 115455096930374) (lf 8389615707) (lf 8389615707))) (node (node (lf 13758603405) (lf 13086752814) (lf 13758603405) (lf 13758603405)) (node (lf 102816619585683) (lf 8264979100320919928860) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725718605853) (lf 909804096918732812) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067553) (lf 97861098684424) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282175639) (lf 117660831105088) (lf 12282175639) (lf 12282175639)) (node (lf 33539064487979) (lf 117655261069358) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 945846088077295652) (lf 7315726437) (lf 7315726437)) (node (lf 3309863) (lf 909804097522712588) (lf 3309863) (lf 3309863))) (node (node (lf 121506840682637) (lf 102258474123280) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736546106338197510) (lf 1008908577555349562) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407344877774) (lf 122607492726834) (lf 131407344877774) (lf 131407344877774)) (node (lf 3408215) (lf 801730900605157412) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2617319431) (lf 119857706909712) (lf 101162049650744) (lf 2617319431)) (node (lf 1515687) (lf 927825091357048856) (lf 1515687) (lf 1515687)) (node (lf 12617996332616565440534) (lf 105014769303560) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727732019293) (lf 1062960575552520266) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1224996691971784716) (lf 102259078152244) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339638464533) (lf 7896134290838605381660) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733389981) (lf 860278798225293332) (lf 121510733389981) (lf 121510733389981)) (node (lf 3285391) (lf 103361072824328) (lf 3285391) (lf 3285391))) (node (node (lf 10330428900450345598984) (lf 1008919572671741987) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9224227824150619963546) (lf 102258876825652) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577781927) (lf 105014501081126) (lf 16577781927) (lf 16577781927)) (node (lf 3424565) (lf 8707601874500905631764) (lf 3424565) (lf 3424565))) (node (node (lf 221207) (lf 981886979388424208) (lf 221207) (lf 221207)) (node (lf 120410282221707) (lf 1008918473160097856) (lf 120410282221707) (lf 120410282221707)) (node (lf 1990835) (lf 1004418177973239864) (lf 1990835) (lf 1990835)) (node (lf 3539297) (lf 945846087204765732) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1006739467) (lf 918823944382414872) (lf 103361072906300) (lf 1006739467)) (node (lf 15906201765) (lf 9150512885654113337368) (lf 15906201765) (lf 15906201765)) (node (lf 2039961) (lf 122609640030216) (lf 2039961) (lf 2039961)) (node (lf 16980484285) (lf 129757338239080) (lf 16980484285) (lf 16980484285))) (node (node (lf 14161207443) (lf 123158389325876) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 123151745187886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827031) (lf 909832138022010900) (lf 1827031) (lf 1827031)) (node (lf 3326221) (lf 7453223273088327909388) (lf 3326221) (lf 3326221))) (node (node (lf 6107389979) (lf 138549404860528) (lf 6107389979) (lf 6107389979)) (node (lf 11658900736126696718364) (lf 1008918473160097844) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15906726091) (lf 860290894329774122) (lf 15906726091) (lf 15906726091)) (node (lf 3408193) (lf 828743699994705940) (lf 3408193) (lf 3408193))) (node (node (lf 1237135) (lf 1008919572671741968) (lf 1237135) (lf 1237135)) (node (lf 59928551661581) (lf 136347495825472) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121147495) (lf 909830485197799484) (lf 8121147495) (lf 8121147495)) (node (lf 3375473) (lf 846767993974652966) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 828760192534904882) (lf 1597573)) (node (lf 1335331) (lf 837753097467314200) (lf 1335331) (lf 1335331)) (node (lf 1071978770998050958) (lf 8265123242996786741326) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1693423836756623416) (lf 120959097602116) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 15944059559941) (lf 89620667564060) (lf 129749620686916) (lf 15944059559941)) (node (lf 91277957943849737030778894) (lf 1134992876326207516) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9224371956933029609626) (lf 1004400582834143244) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056431) (lf 90164651393032) (lf 2056431) (lf 2056431))) (node (node (lf 85771907383428) (lf 927843788759089210) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953542169) (lf 123151745286190) (lf 35737953542169) (lf 35737953542169)) (node (lf 1876163) (lf 860290893927120932) (lf 1876163) (lf 1876163)) (node (lf 3473695) (lf 846753700323491852) (lf 3473695) (lf 3473695))) (node (node (lf 85837127537679366701088780) (lf 1134992876326060048) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1597507) (lf 918834384642506806) (lf 1597507) (lf 1597507)) (node (lf 13429788193594314358860) (lf 105015306387506) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3293515) (lf 8707809040083765051412) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409392645) (lf 107212584452112) (lf 7748479288848530505784) (lf 1409392645)) (node (lf 1876133) (lf 83570400329752) (lf 1876133) (lf 1876133)) (node (lf 1089988771729391762) (lf 12818571332) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255266875) (lf 122610311200838) (lf 8255266875) (lf 8255266875))) (node (node (lf 1140973575) (lf 117658683621422) (lf 1140973575) (lf 1140973575)) (node (lf 1089973376620322978) (lf 927827290380304412) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057741) (lf 990896930777956364) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658034753) (lf 846777889042399240) (lf 8658034753) (lf 8658034753))) (node (node (lf 12282159239) (lf 123156241842240) (lf 12282159239) (lf 12282159239)) (node (lf 67623924949035) (lf 136347495825454) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693605) (lf 1004423674189283364) (lf 7315693605) (lf 7315693605)) (node (lf 3244331) (lf 990868890815528972) (lf 3244331) (lf 3244331))) (node (node (lf 121508719730837) (lf 123151745187856) (lf 121508719730837) (lf 121508719730837)) (node (lf 50033081294923) (lf 8265060181606887161914) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657386792662171752) (lf 860290895269298232) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3359067) (lf 7453313358275015016484) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4765048839) (lf 10939662352) (lf 909828286778523704) (lf 4765048839)) (node (lf 32438747488267) (lf 83570400428056) (lf 32438747488267) (lf 32438747488267)) (node (lf 14430134423) (lf 105015708942344) (lf 14430134423) (lf 14430134423)) (node (lf 14020102025499227553852) (lf 1004423677276291154) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1543675923) (lf 4496818228) (lf 1543675923) (lf 1543675923)) (node (lf 11363446580124630417428) (lf 8265123215508996046876) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 139103322218653) (lf 801722103908155412) (lf 139103322218653) (lf 139103322218653)) (node (lf 3350935) (lf 6051198665889813790732) (lf 3350935) (lf 3350935))) (node (node (lf 12416393367) (lf 1008923975214694486) (lf 12416393367) (lf 12416393367)) (node (lf 35738222026781) (lf 1116994970222805044) (lf 35738222026781) (lf 35738222026781)) (node (lf 1621357445551800420) (lf 122606687141926) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3522871) (lf 6789167512429386874900) (lf 3522871) (lf 3522871))) (node (node (lf 188431) (lf 113254932676624) (lf 188431) (lf 188431)) (node (lf 8634004080183119200394) (lf 963883575726948416) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846315699) (lf 105015709335608) (lf 16846315699) (lf 16846315699)) (node (lf 3309923) (lf 990882084149575716) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2885902347) (lf 1008913529116033048) (lf 8117513251714218213436) (lf 2885902347)) (node (lf 1548453) (lf 963853890657894424) (lf 1548453) (lf 1548453)) (node (lf 67626206978123) (lf 12818645000) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056887) (lf 828739301008310280) (lf 1056887) (lf 1056887))) (node (node (lf 7748434236364146507923) (lf 136347495333923) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 100059853537326) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401457348640) (lf 990873288258060308) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3490065) (lf 6936723446222775697420) (lf 3490065) (lf 3490065))) (node (node (lf 14698127515) (lf 819738698689216528) (lf 14698127515) (lf 14698127515)) (node (lf 16980091037) (lf 1117005965339246644) (lf 16980091037) (lf 16980091037)) (node (lf 16846250187) (lf 105014769532970) (lf 16846250187) (lf 16846250187)) (node (lf 3522881) (lf 8707691946493453205524) (lf 3522881) (lf 3522881))) (node (node (lf 8191210140627507527822) (lf 1008926169741606928) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13758980237) (lf 8265069198701746569292) (lf 13758980237) (lf 13758980237)) (node (lf 7986896951) (lf 990895278490615868) (lf 7986896951) (lf 7986896951)) (node (lf 3506545) (lf 909818389160558630) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 801734196724121642) (lf 548869)) (node (lf 6509830173) (lf 1135030259721961488) (lf 6509830173) (lf 6509830173)) (node (lf 14832738445) (lf 8265123241897275113548) (lf 14832738445) (lf 14832738445)) (node (lf 16712130743) (lf 1062954528037240892) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476770955) (lf 107212853116956) (lf 111055641034820) (lf 11476770955)) (node (lf 1941645) (lf 9150593950447406153752) (lf 1941645) (lf 1941645)) (node (lf 121510733439179) (lf 860268902083624972) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007711) (lf 801722100888010760) (lf 1007711) (lf 1007711))) (node (node (lf 29139004497941) (lf 138551552344116) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 918836583665713198) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304993) (lf 1062954525352886292) (lf 15101304993) (lf 15101304993)) (node (lf 3326229) (lf 801717704049704972) (lf 3326229) (lf 3326229))) (node (node (lf 14698373275) (lf 963853888912556048) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 1008926169741606964) (lf 516151) (lf 516151)) (node (lf 68727060930667) (lf 1004423674591936554) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260741) (lf 8707709960891962720276) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1204363) (lf 10939293712) (lf 8117414167024857743410) (lf 1204363)) (node (lf 1351843) (lf 83570400280600) (lf 1351843) (lf 1351843)) (node (lf 15034073292) (lf 981902374027870294) (lf 15034073292) (lf 15034073292)) (node (lf 16712130745) (lf 14966128708) (lf 16712130745) (lf 16712130745))) (node (node (lf 9887797112474035109892) (lf 13086654510) (lf 990902975675990090) (lf 9887797112474035109892)) (node (lf 63225878454323) (lf 1008892084880834588) (lf 63225878454323) (lf 63225878454323)) (node (lf 68725987057755) (lf 105012756250636) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023615) (lf 1062939679260966920) (lf 2023615) (lf 2023615))) (node (node (lf 3691192343) (lf 112155286831139) (lf 3691192343) (lf 3691192343)) (node (lf 11511308765289750364184) (lf 112157702848558) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1990891) (lf 105014366879780) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 76970512121868) (lf 3227941) (lf 3227941))) (node (node (lf 86322065875085) (lf 113254932529168) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663171) (lf 8265060179407863906358) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 909832140035276850) (lf 1957999) (lf 1957999)) (node (lf 3539279) (lf 6936741473815424745508) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4630814725) (lf 100066497314832) (lf 909828284765208632) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 8264961083723387158552) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5570600981) (lf 105013292728328) (lf 5570600981) (lf 5570600981)) (node (lf 16980598971) (lf 129757338239046) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301985295) (lf 10939662382) (lf 5301985295) (lf 5301985295)) (node (lf 31339638579237) (lf 1134992876326354972) (lf 31339638579237) (lf 31339638579237)) (node (lf 8389369885) (lf 122604942589964) (lf 8389369885) (lf 8389369885)) (node (lf 17249050849) (lf 990893079265738760) (lf 17249050849) (lf 17249050849))) (node (node (lf 13745439023113) (lf 136350381572160) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399648923) (lf 918834384642424884) (lf 103916399648923) (lf 103916399648923)) (node (lf 7986815079) (lf 1062972118612672548) (lf 7986815079) (lf 7986815079)) (node (lf 3440943) (lf 6789140490831622602772) (lf 3440943) (lf 3440943))) (node (node (lf 8117414157133615939724) (lf 918834384642424848) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 99740291233317385855918146) (lf 8265105217603160948794) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7986896979) (lf 122607895085112) (lf 7986896979) (lf 7986896979)) (node (lf 3318163) (lf 846766894597242916) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13745036271621) (lf 107212584681496) (lf 1062950674377801784) (lf 13745036271621)) (node (lf 15772115115) (lf 8043699234030272217112) (lf 15772115115) (lf 15772115115)) (node (lf 15101255833) (lf 6375899144) (lf 15101255833) (lf 15101255833)) (node (lf 16980599005) (lf 120959097700444) (lf 16980599005) (lf 16980599005))) (node (node (lf 5570256915) (lf 117660831105076) (lf 5570256915) (lf 5570256915)) (node (lf 31339772698647) (lf 100059182432302) (lf 31339772698647) (lf 31339772698647)) (node (lf 1135030266232406172) (lf 1004406080929234964) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3227913) (lf 666609715228344332) (lf 3227913) (lf 3227913))) (node (node (lf 828750302635278484) (lf 119857707090010) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35738221977629) (lf 119852807749684) (lf 35738221977629) (lf 35738221977629)) (node (lf 8255283307) (lf 105014501376038) (lf 8255283307) (lf 8255283307)) (node (lf 3506491) (lf 801722102230433812) (lf 3506491) (lf 3506491))) (node (node (lf 1319055) (lf 136347495432208) (lf 1319055) (lf 1319055)) (node (lf 59928551710789) (lf 1008923970718318656) (lf 59928551710789) (lf 59928551710789)) (node (lf 138555110080740) (lf 105015977476156) (lf 138555110080740) (lf 138555110080740)) (node (lf 3342697) (lf 8707854084876131860516) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 846770195413827626) (lf 155659)) (node (lf 4362346513) (lf 702645109048705048) (lf 4362346513) (lf 4362346513)) (node (lf 1695823) (lf 9150593979034708475980) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 6375915588) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476885643) (lf 107212853215260) (lf 111057654333508) (lf 11476885643)) (node (lf 1062952877562298508) (lf 85765397004316) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 121510733373595) (lf 1004392886252634124) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138689183988937637950) (lf 81368558239752) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 83417800140907063963435012) (lf 963877534855512118) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515577) (lf 102262098051118) (lf 1515577) (lf 1515577)) (node (lf 942181) (lf 1004393987374891044) (lf 942181) (lf 942181)) (node (lf 3375389) (lf 6936804511016068513804) (lf 3375389) (lf 3375389))) (node (node (lf 51129237069837) (lf 1116976278524854288) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222010401) (lf 123152819290164) (lf 35738222010401) (lf 35738222010401)) (node (lf 62129722662989) (lf 1062942977796333610) (lf 62129722662989) (lf 62129722662989)) (node (lf 3211591) (lf 81370840334356) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 13086752803) (lf 909824986230325298) (lf 1597587)) (node (lf 1351717) (lf 837753097467363352) (lf 1351717) (lf 1351717)) (node (lf 7718264915) (lf 9298167939321234718810) (lf 7718264915) (lf 7718264915)) (node (lf 2056315) (lf 111063492804678) (lf 2056315) (lf 2056315))) (node (node (lf 10537246853) (lf 4295344163) (lf 1062970465587101788) (lf 10537246853)) (node (lf 92484965266054652776169490) (lf 7527091322972686172188) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6241869853) (lf 76972189859852) (lf 6241869853) (lf 6241869853)) (node (lf 2105473) (lf 909820588183601160) (lf 2105473) (lf 2105473))) (node (node (lf 5838921751) (lf 113260637044800) (lf 5838921751) (lf 5838921751)) (node (lf 16711622809) (lf 1117005965339246638) (lf 16711622809) (lf 16711622809)) (node (lf 1990819) (lf 909817291058266148) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 76972793823244) (lf 3162407) (lf 3162407))) (node (node (lf 88521223348365) (lf 136347495284752) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630687948871) (lf 9150593966940080570422) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449731119) (lf 990889780932476978) (lf 7449731119) (lf 7449731119)) (node (lf 3391829) (lf 801730898189238308) (lf 3391829) (lf 3391829)))) (node (node (node (lf 90169886736517) (lf 13086752784) (lf 1062950674377506872) (lf 90169886736517)) (node (lf 1035927981061849222) (lf 7527109335172172431384) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 186923151294484) (lf 90166329114632) (lf 186923151294484) (lf 186923151294484)) (node (lf 16846119099) (lf 1004423676739420234) (lf 16846119099) (lf 16846119099))) (node (node (lf 9346855575561) (lf 100066497314868) (lf 9346855575561) (lf 9346855575561)) (node (lf 29140480991253) (lf 918820093407363100) (lf 29140480991253) (lf 29140480991253)) (node (lf 139103322218715) (lf 860277698713649172) (lf 139103322218715) (lf 139103322218715)) (node (lf 3195139) (lf 909830483788398600) (lf 3195139) (lf 3195139))) (node (node (lf 10330320810210796666888) (lf 1008918477656555596) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 7010609527555859234970) (lf 100063074762804) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7986798631) (lf 860288695038050342) (lf 7986798631) (lf 7986798631)) (node (lf 3162419) (lf 7748371182666264117268) (lf 3162419) (lf 3162419))) (node (node (lf 270359) (lf 1116992771199516688) (lf 270359) (lf 270359)) (node (lf 99740291233317385788735498) (lf 927853678659469376) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023667) (lf 909832140437930040) (lf 2023667) (lf 2023667)) (node (lf 3473761) (lf 8707709969688055742500) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1188963496369373188) (lf 83567380529176) (lf 103361072889916) (lf 1188963496369373188)) (node (lf 1400973) (lf 9298077831044803428376) (lf 1400973) (lf 1400973)) (node (lf 2040033) (lf 122609103093768) (lf 2040033) (lf 2040033)) (node (lf 17249050813) (lf 1062970465587028060) (lf 17249050813) (lf 17249050813))) (node (node (lf 12013707411) (lf 123151745187875) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258023) (lf 113254932578350) (lf 65424633258023) (lf 65424633258023)) (node (lf 778319) (lf 105013293137940) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 8707529812508821061644) (lf 3178765) (lf 3178765))) (node (node (lf 3959660571) (lf 1117015863829921888) (lf 3959660571) (lf 3959660571)) (node (lf 11658900736126696767540) (lf 138546787123252) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7181262891) (lf 1004400584847409194) (lf 7181262891) (lf 7181262891)) (node (lf 3326269) (lf 8707664924895688933396) (lf 3326269) (lf 3326269))) (node (node (lf 1269903) (lf 1008918473160097808) (lf 1269903) (lf 1269903)) (node (lf 59928551710733) (lf 123152819290176) (lf 59928551710733) (lf 59928551710733)) (node (lf 16913465572) (lf 103360468926524) (lf 16913465572) (lf 16913465572)) (node (lf 3309933) (lf 6936777503711955402790) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 990885382684442666) (lf 1138821)) (node (lf 15100813469) (lf 702645112269930520) (lf 15100813469) (lf 15100813469)) (node (lf 16040714443) (lf 8043744299713359953998) (lf 16040714443) (lf 16040714443)) (node (lf 70926621024313) (lf 115461539381316) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1155085) (lf 927831143905607708) (lf 1062964968028782660) (lf 1155085)) (node (lf 11142328850567594852390) (lf 1008892084880785436) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9224371956933029675210) (lf 1004396184787566604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105567) (lf 828752495148040200) (lf 2105567) (lf 2105567))) (node (node (lf 702645114753925252) (lf 102265520652346) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35737953558553) (lf 113254932676654) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892581) (lf 1004400584444756004) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 8117396131735627300876) (lf 3522845) (lf 3522845))) (node (node (lf 51131384569877) (lf 918820090991050768) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 138546787516468) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13429734148749317144652) (lf 860290894866645042) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3342663) (lf 909808495569223700) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 83565232717840) (lf 8707854092572713254962) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 963853888912785432) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 133605361344659) (lf 105014367084580) (lf 133605361344659) (lf 133605361344659)) (node (lf 8389615675) (lf 122609640030278) (lf 8389615675) (lf 8389615675))) (node (node (lf 918820095354028164) (lf 112161125400622) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 133603213631667) (lf 837755300114546716) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510321741) (lf 1004413776973873164) (lf 6510321741) (lf 6510321741)) (node (lf 8658067521) (lf 945853783786012680) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429659287) (lf 119857706909760) (lf 14429659287) (lf 14429659287)) (node (lf 33539064422427) (lf 123152819290158) (lf 33539064422427) (lf 33539064422427)) (node (lf 7047258181) (lf 1004418176631062564) (lf 7047258181) (lf 7047258181)) (node (lf 3326247) (lf 8707773006888699510796) (lf 3326247) (lf 3326247))) (node (node (lf 121508719763613) (lf 4295393296) (lf 121508719763613) (lf 121508719763613)) (node (lf 12027736550504384708614) (lf 102262098100282) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129856946281) (lf 1062954527366152242) (lf 62129856946281) (lf 62129856946281)) (node (lf 3424599) (lf 6936804524210208047140) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764803079) (lf 119859854393360) (lf 1062950674377523256) (lf 4764803079)) (node (lf 1515685) (lf 963853888912883736) (lf 1515685) (lf 1515685)) (node (lf 12618104422856248672278) (lf 122606955347976) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727732019261) (lf 1062960569982378058) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1224996691971784712) (lf 107214866432052) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 33538661720085) (lf 8265069172313467502620) (lf 33538661720085) (lf 33538661720085)) (node (lf 139103053766813) (lf 860280997248581652) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293443) (lf 1062952873400696840) (lf 3293443) (lf 3293443))) (node (node (lf 10330428900450345582600) (lf 113260637323342) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9224227823600260169882) (lf 918836583665713204) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135255904018598) (lf 91265841004582) (lf 135255904018598) (lf 135255904018598)) (node (lf 3359031) (lf 6567788569145960087572) (lf 3359031) (lf 3359031))) (node (node (lf 221199) (lf 1008908577555300368) (lf 221199) (lf 221199)) (node (lf 129207314800843) (lf 112157702848576) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880275) (lf 990896933730746424) (lf 16577880275) (lf 16577880275)) (node (lf 3162467) (lf 990882084149559332) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1812045835) (lf 918817891968114712) (lf 8117477222917199183932) (lf 1812045835)) (node (lf 12684976269) (lf 9298086838244058185752) (lf 12684976269) (lf 12684976269)) (node (lf 136354475983000) (lf 120959097602056) (lf 136354475983000) (lf 136354475983000)) (node (lf 16980353213) (lf 666609712007053320) (lf 16980353213) (lf 16980353213))) (node (node (lf 12013756563) (lf 10939662388) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 7516618798) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827023) (lf 909808494965243924) (lf 1827023) (lf 1827023)) (node (lf 3375377) (lf 8117306059743079727116) (lf 3375377) (lf 3375377))) (node (node (lf 10537361555) (lf 702645106632753168) (lf 10537361555) (lf 10537361555)) (node (lf 12685107357) (lf 1117004865827602484) (lf 12685107357) (lf 12685107357)) (node (lf 15906726059) (lf 1004406082405629994) (lf 15906726059) (lf 15906726059)) (node (lf 3440961) (lf 7453313349478921994260) (lf 3440961) (lf 3440961))) (node (node (lf 1564823) (lf 981902372551442448) (lf 1564823) (lf 1564823)) (node (lf 59929625468941) (lf 138546787516480) (lf 59929625468941) (lf 59929625468941)) (node (lf 8121147479) (lf 945860937725395004) (lf 8121147479) (lf 8121147479)) (node (lf 3408241) (lf 846767996390572070) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 828760192669122610) (lf 1138823)) (node (lf 303139) (lf 83567179055128) (lf 303139) (lf 303139)) (node (lf 1695949) (lf 1008919573745631310) (lf 1695949) (lf 1695949)) (node (lf 1693419988264484920) (lf 120952655151172) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 42332338626565) (lf 1134996726765027356) (lf 111057654333510) (lf 42332338626565)) (node (lf 1466419) (lf 819740897712701468) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 860288693293219852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056415) (lf 909817289648668680) (lf 2056415) (lf 2056415))) (node (node (lf 85772108734596) (lf 981886984287633466) (lf 85772108734596) (lf 85772108734596)) (node (lf 66524816023605) (lf 7516717102) (lf 66524816023605) (lf 66524816023605)) (node (lf 1876131) (lf 1004406082002976804) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 7453331359479384997900) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663781805736280084) (lf 3490037776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 1008906378532094006) (lf 565315) (lf 565315)) (node (lf 16980484331) (lf 97862910771250) (lf 16980484331) (lf 16980484331)) (node (lf 3359055) (lf 990873288862040084) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2483134469) (lf 89620666875920) (lf 8117414170323392626744) (lf 2483134469)) (node (lf 1368103) (lf 1116976278525083672) (lf 1368103) (lf 1368103)) (node (lf 1089990970752647314) (lf 12818645087) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255135803) (lf 12818645062) (lf 8255135803) (lf 8255135803))) (node (node (lf 3154255887) (lf 119857706909742) (lf 3154255887) (lf 3154255887)) (node (lf 1089971177395601554) (lf 963856087936139292) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555702301) (lf 990868890211549196) (lf 53332555702301) (lf 53332555702301)) (node (lf 8657969249) (lf 101159633616904) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429642887) (lf 123151745310784) (lf 14429642887) (lf 14429642887)) (node (lf 67623924883483) (lf 138546787516462) (lf 67623924883483) (lf 67623924883483)) (node (lf 6778560549) (lf 105014367158308) (lf 6778560549) (lf 6778560549)) (node (lf 3260715) (lf 8707854071681992327180) (lf 3260715) (lf 3260715))) (node (node (lf 121508719730829) (lf 7516618768) (lf 121508719730829) (lf 121508719730829)) (node (lf 58829174317131) (lf 9150503897146556252218) (lf 58829174317131) (lf 58829174317131)) (node (lf 1657395039200723052) (lf 846777891391242296) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3391835) (lf 8117396144929766834212) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208351879) (lf 138549404860432) (lf 8707773031077955321912) (lf 11208351879)) (node (lf 58827831894059) (lf 1116976278525181976) (lf 58827831894059) (lf 58827831894059)) (node (lf 16577650839) (lf 122607894986760) (lf 16577650839) (lf 16577650839)) (node (lf 14020102025499227422780) (lf 122609640210514) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 3422724115) (lf 13086752820) (lf 3422724115) (lf 3422724115)) (node (lf 11363464594523139899412) (lf 9298140883638609985564) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 139103053652125) (lf 1004400583371014164) (lf 139103053652125) (lf 139103053652125)) (node (lf 3482023) (lf 6124985642184786214924) (lf 3482023) (lf 3482023))) (node (node (lf 101715631349909) (lf 1008923977362178134) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723839311931) (lf 1135009369000722484) (lf 68723839311931) (lf 68723839311931)) (node (lf 1621361843598311524) (lf 909832139229970470) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3178809) (lf 6936741465019331723284) (lf 3178809) (lf 3178809))) (node (node (lf 778263) (lf 117653516058640) (lf 778263) (lf 778263)) (node (lf 8634058123378647646346) (lf 1008919572671742016) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16309182643) (lf 101162049855544) (lf 16309182643) (lf 16309182643)) (node (lf 3342691) (lf 8117477209723059650596) (lf 3342691) (lf 3342691)))) (node (node (node (lf 5033385995) (lf 89620399128600) (lf 945859282820808764) (lf 5033385995)) (node (lf 1351821) (lf 8265123213309972791320) (lf 1351821) (lf 1351821)) (node (lf 51133398212635) (lf 6980100104) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056879) (lf 846753699786227720) (lf 1056879) (lf 1056879))) (node (node (lf 1220629) (lf 136347495456820) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 963870381587218478) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695200) (lf 1004423673115541524) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522833) (lf 747674508521160716) (lf 3522833) (lf 3522833))) (node (node (lf 12550627475) (lf 837753097467133968) (lf 12550627475) (lf 12550627475)) (node (lf 138551150198940) (lf 1135020364117164084) (lf 138551150198940) (lf 138551150198940)) (node (lf 16846250155) (lf 909832139498405930) (lf 16846250155) (lf 16846250155)) (node (lf 3547567) (lf 846758098370002964) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 119854284357648) (lf 1318945) (lf 1318945)) (node (lf 130306960629963) (lf 8043744298613848326220) (lf 130306960629963) (lf 130306960629963)) (node (lf 7986798647) (lf 1004423675799896124) (lf 7986798647) (lf 7986798647)) (node (lf 3539313) (lf 1062940778772856870) (lf 3539313) (lf 3539313)))))))
set_option maxRecDepth 524288 in
private def p29911 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7e1d383de887f0ea421f449f89e6127a24dc4f3093512662798498893b13cc24e50c3874e430a8cdc32d233545ae1d4916aa21f08b488750e1871a43828d4c1bd0231469e0a891a58f9a1c264038708a347075c0cd471b8e3607828d0c1a903f91ee63e987b88eb3201c3ac519f82f607028cec27f0381466e1c68607026a0c228ccc4e90d8613fa8cbc6c3097604248bd912d232146561ae9192887b0ea421e5193897646128c8c20506ba463e0b7819ea31b1aec8c5c4bb231345ec8c3c2070faa067c38bc77f0e2d46161099176a30705d431f842b09053f5632383509e9f3d3c7ea8f4b088a3f5a281c4e90a0546061c68135060945fe27486bb09fe18648bec7cd100b201c402517b89d2081c25d84fe887b177c21e517982f202ac0e0443d81f610f2790cf211dca111c78e517789d21b0c27f911707310d4e1c58352a2eb078c0f681668e871dc43a1517383d607e40b35171a2d208540f681c4a2df03c421f516d89ea13c423b516b89e613d421c45558aaa154c35642b1844a0ac28b4c21502cd459e1d480f108794596223907c9fcb191c1a94f4f9fca3d3c2218f509fcb11242238fe4a2c70ea421e51618a92015c2af874580de1f94375c7c70dd51cc63988744a2bf02fc14d454f8a9e1724177851504921b743ef435587160d528aec38b0c8e0d528adc17b038d4566358865e9e7f14dc2af4f31844601e41314f299e523cc479683e71e7d3cc6794915907ca3cc28acc3eb1e51455e20b83e09e533cdc79983f11e5128fe87b86ee945b292c5168a3f168a0c8c5a84a3f862e0c6c5b64a2d949628fc5168319146145560268114a2a71acc32f509b87da0fa484d5151871617442ea8350a29f088c04082628f131f1c3c447058f8e1c128a6c6770bd11c1e3b887068ca3146428d86508e7b04340cf46fb84221afc27485ad071202fc19987c90f9e20743fd87190e8a206c37d87f922960a6c06a80d70b7e170412d854b00aa01e401a856b0a6a098c3a0873d0f8e200436b87db0e66004c28a8249025617f40f0868f02d218bc1aa514b8b5a0e2405f8298a2931acc31a8591096219848a3c5bf228b204c40a87f6a2871adc1cb450189d21afc2804eff816a02ac77f805f0061450629e856b044601e411c826121ee1c8a89fd1290d8a1ab289ec08104c11d3e406874ea27703ec22042f5870e0bd289cc6e50f0544561c19114a26f00ec1d6513581120f6a899c773226320743a2512f89d214040ce912d8f961c4640a8710a2571cc43cf51298c86190429851278af216d2892c08907b9448e0eb80d4a243191426b867aa23f05c4242511d8b5a170288dc08907bd44662748213222a140488bc77b0fa31f4c3e8511584260e6a889c63f02ea0d0a888c4f30716193c356510f8bbe03ec15f41cb8b9e14c430185ea839307240f181caa1fb145487e859a846f14e411b510d8aa201741db510ba17601b4407c7250dcb203c372510981de441e02481b90239441602b9103828a01ba880c7ed0e4d43fe0028780a1fb1fa440687d68467087c1194239843e00fc11c45978ad6165a87cc3ad0b361e143f6c8010fd91b663c486d921eb1cac85d50e9809202da870c60f02820c2286fc21f04711e663cc880d0f0108d602082230a7e08d2864c5dd0c9e0b0285bc20703c213fc38c881d0f91405639487038fe61c0a7e8c0a71f531e6440686ee8f1f1c2c3e98808823f191424d4119823e006408c459d874e1e3a2ccc59d0a1a1662781c56907d6166a3c7c58101260f72397c5310b6a1744356400781da03ac0fe40018002001c13f803b007243d2368c55f21f21cba003c03b007200d4779803b006a437a000c0bf0182000413f8f03007600e47d490150e761b443c780071fa13bfe0d381af015607f40758efe9e0700e401d827f1fb13bfe11480b70062069c0d790b68e6f08b486446dd8dba1cda3cac7350f1b1f1c3ca4001a1d202fc00047398b36438439c4731903a1fd2366c80d0f310016366878c800300ec01a8f03202a1cec36887311e5e3bfc00280010a96091a87dc78d21f320343f050f7901a1ce287ac2871fb543ce013811ca1db15ac8765015800a000c2b582608f5b15ac2b490148dab1b543d64007800e0004878c54907691f8e36887e29dff094477f47538daa1d4a877c6d10f1d3c0e1358f029f5309bc7d450ed8fd2166a875c79d0e8143a601d803921cf00d477950e58b36438e3cc90e1901a1fa286fc2811e6143764078730a1b703bc08e479d8db21e7286cc731101e1cea86bc80d0e5d1d7e397880d0ebd1d463a890d590021cf2869c0f10239434606c90cf8f9e04fe3fd86fa827704ec09f8030a19b04f409c8030a19704cc0988030974719140be849a8dc302fc06b439987060e6236fc5ad0d7e13ac05f82110a021f243e786e10dbe1ef437d87f9090a03541f785be94bf022c13445ef81de0afa2f4c5ef0a3617a2525ca4b14be0c8418a8a4294bf292c5d1831314bd292e18f8311063a292a864c0ef0baa0afa863c1e503da071a862d0c520960fa482d50c587da0fcc82350c382f205f41ef50c1a182417c1fa9046a1830fbc1f4904ea17f0fd483450bd83ce07bc0e350bb843e08d285cc05f216f01840fe50b580920472859d0b3216a00d401c8edca16b42cc742803f1ced42ce01b803d008639e2858c213072d) (ReplayFast.packedGroup 6 0x1ab291bc5af053148d62af92338fc61c92918c79d0e3d48be02080a6a45b44c48a552298c9a0d52913c35f16b9487632284cf0cf52aae555921d16ee1314913921d245a2e643638b9513822aac5bb80a10406469457c80bf01aa1be43888b6d0d8248a49158b5d0b0a191c282867aa45b2e544e08aab16ee028410186b30b222be4915c0bf0b5a43c2914c16f06ba06828f1c36b23c5455e8ab80d4a44f2704555921d16ee2e445ca84bf0142080c8d687cf027e035405f8af8a44b02fc06a521da43a2aaa911c4c124431ad48d7521d884a27045c88b6d0406469447f88fd172a47fc5cc921d06ba48845ae51ff86d647fa910caf9017e1bec8d68199095203545c586f7030e44c48ae921f84b6452a90ec9c11722080c25d9176a4371adc330c3990cc248463f98774a3bb1e7c20983bb077a2e2c32291e0a34b2704908837d234a2ddc5ca835917321acc2c88b6d041e477290cc04d04b1469621291a4a42f083c5b651a5a34a0df490852158c8a474e0be91d8a36b46d42df51a597322e441ac89c10422474c5b641558a0646940aa5211972a48444e052138b5a47b2908caab04060d645b691cb0ef61bf438a921116ee02842629122a42348442128b90a4232e5455586bf040e0d645b691cb241f1dec3e88502a3db1b048f6520d83ae47ba905c72d0f1548268678502a40f44c437b520583ea059a242c63f077a1212901d0cd061548060638414a3ff08142609176a3fb193c24f51fb82d6067a8fcc7cb23ef1fcc32f4b5186162d428fac135061147ce1dd91bf8b5646fa8f8c0bf23df0e648e380d4a3db472c8f5d1b70b7d476e2c886b3099205c431a83bd0cc2476c242471b8e221c6a8f4c6610e2f1c5c40c51438342450c06a51e782ea12128f2c1350615448e89181a0a3c71adc1cc51e182fa12728efc5ab082547761cc87750ef21fcc3fc85bf0d0a130c33051db8ee2205a8ecc3d10939475e29e91d5847244042cd51c3840e470a8e9c4b922ed47468988298a39f1ff42e051cd87a2170e0c3864f093916f62e1867f0b79472e10291c98d820e628e3c6fd0ef547163618398a38746b489681a0a3831f443a551bf8182104a8dec13f01ad46ee3fc85c0a373068489691aea36f1df43ff51b5a2be140a385c70b0ef546ce0b88635236310ac2415183a35e457e3e887fca2af1e7c37b5143827e1c4a89ec635090544de3f987caa25f46b488fd0cf01ad1d0e3a18720a23304a40a8510b8dae1c7a868d0d1235943e60f087dca1e303542df86ff0ffd42de06080d6a16303ec2ef82c0a1370054010811c8df70e2c37d4eff80923bfa412c3a722ad208e27490b690430e7c87c46df894a1b7a2a7c2210a9d207e103912e903b00e488544ff8d7613fa40ac3832231204e2759182901b0fbc84d48078712457a400c38322851fee1cf91368fa715bc89e47c789d6447a3e0c3a121e108de10f8236855f08941574231843e08c21cdc38307350a661c4829884c7088c1314261844609821e7c3a3079d1b8610786e087630e841d843b787420eda17bc38705ed09261108248848f088412342458442091214dc38905350a561c4829487970e8c1e5429d87120a7214bc389052d0ace11282b28eff0e0c858439787060e5a1cac38307290e4e1c18392875b0e7c1d643b387420eca1dac3a107690ee61d083b8886b0e9421a448589d61212209c4ef0825120627584808e331dfc38c477d8efe1df23b4c77f0ed11d763bf875c8e9b1dfc3a6470d8efe1c3237fc77f0dfd07863e981e08e2b1f4c38a47a58fa61e923b8c7d30f811bf63e986fc8e171f4c38540138ee2004a3b7c7710edd1cb63b8872c8deb1dc437a46ed8ee21bb236bc7c70dad1bce3e386f28ff31fec3fc47a38ff61e8a3a4c7fb0e911ec640387b08eab201c3aa47b7900e1eda3f9c81510251efe40a87be8f5f20543d74765902a1d923edc81d0fb51b6e40e86da8f7b20743de47b3903a1eca3cfc81d0f3d1d8e40e87628eaf20743ab47c58fe61f123b6c7f30ed91d863f987608f3720043cd476b90021daa378c8010de11f5e40687d68d97203436547a9901a1ea2347c8210d1d206e412868e8fbf207c34747dd90461a3a3edc81b0d1d14563ed85148fb31f6428a47d78fae1452390c7df0a291c7e3ee851483c31c7c0f0471d8e3a078238cc72103c11b6e38c81e080271b6c00946d78dae004a369c6d300251b3e36780128d971b2c0094341870a0d021a1c38506850d161c28344890713ac241445789da115a22ac4ed08a911662768458882b13bc20a43c987460f221e6c3a307990f1e1d183c6a35f13a427f44fb89d213ea27ec4e909f9466610991989fab0e2c7ea411f89e6047a7f2c38b1fc945be1d4916ea35b084428051ab8d8644528a7c56f229d44d61d39134a277177c89d511b874e446a11cc53d0471432611690c8a2270e148895125874e4492886c3a122192e8e26b8ba2883b13dc20e449789e6125a1f0c3a707c10f6e1d383da87b30e9c1ec45ef845a17ba183c38d060d0c2e1c6830a861b0e341864439875210e21abc38b06ad0d461c58350869f0e2c1a7424f8452093a52fc22b14bd0aee11682ba857f08b415f44418752110221dc3a90875118627a8460860b0e341824309871a0c22161c22d05850af611682bc858308b41604269845609a21eec3a707b9)) (q (ReplayFast.packedGroup 6 0x341c47e8e60a5eb00e42a48057071a1b8c39187e100de08dc2af81450642184c1988de2a5e70e2c978c581012609a2977c54900ae08942b590bb0e461cac39280050fae1bac976c7e30f820edc2e685cb0b9201bc2ae855f0b564a9c35c87b90fb94b96928855ea5c715ac3eb52e18a7248d411b52c7901e42ea8cec4ef018e07826b4d0ef0d9d359636b872a9abf0e341ec83db0a42007c1274d5b8aea446a6aac53d21be44047814d53803e02da5b6cb6d033d353e03d872b1a971bcc05343b18a920ec26a4c48722353436040856f0799335603d80a69923006401380b698a7174c2f242c387160e3407d85df05852d7e2ba85a484e709cc6ad8d0d18a600d4976427384e633549718d5316be356c68681f7071607a40f8825718a6059c6a7814d146228bc1ae919d14152d7e1c5838d059a4b246a5473986ba2d7a139c38d071649a46a58d5b1a1a4b1c9728d691aaa1ce40c492e11aca35241398c91014e01cc03d8d5e9acb354c0c48d690d420e2c34c83351ace32440dd80b51aca19ec32c8bc09acf01e40534739823211d46ad8d0d009a047401392e51ad235542a1838d071649a46a585e90bd6149c1348d491ad215ac3298d5b1a1a09fc648827d1ace354c29a873925d135566ad8d0d1aaa0fd497652e59ab60a0468652c79ab6343496392e30dde43dc6ad8d0d25ca4bb613f8c90a5cb354c1c6838b24d2352c97492e51a914bae32985eca5d30cd4973c56b1e614b966ad826b1a194b8e6ad827d1a194b861c58189037a06e46b28c9125c2029c039807900f635246afcd5f0b0209a2970c3f31aa9356e9658d4b1ab60b3c66a82c71a9e4b761c6816325ad4b3633a85e89ab74b346b38d55008e08dc39587250dd61f8c6aa838d25ba0cc40a28c5300de015c6ad52df8ce617a296ecd670c264b446ad52db8ba619cc2f64aa195462a841af8aaca5b3184c19852d78c560cc296ac54925a7015c1db52d18a923cfa967c0f102354b361178258a5970e2c1c692c98baa0af2963c2811ad14b162e9916ea58716b42df52c186d2200295fc3850c6e1f6a95ec6c123df083c8f750a18efa206a49ac3a9125a24c449a893908560ef425590a08bb317742ec52bb808608c295cc0a10406068291cc0c72471488e25386350d6a081c911836d23f149c610880c124e2140a95bc06f101e437a95ac20d02a21c243e68502a567061c327849aa4cf1ad493351c7a38e0e6a958c16f0c6e0d0a957c37922b94ab635a84a7235d4aae1088b5ca553084428152a7825217dc22b52a58e5a1c82951d1370cc547a61b291e8a54316ac2df47138ff21c4a94fc31b024e17e417b529d8bee42a440487d10f72140c0e78456a537050423050a98bee18720bbc177038103e6794880d211a0fd485440f581f203d40fe41558d7608340aa51538c6a12b48a9529984160da435b831d072d4a5e1c5817b03f94a560bd835487a705f41e9849ca52712e48c2525f825e497a3b2c3450eca1dd247fc37b11fd471610991c4a52318fc8f3521589a64852947c17b1fc94a3618889cea51717542f5528989ba085c8ad5287841e452c36091310ee60e6a942c171095e1cf2941c2030d6602845a8512384061bf438a9122a5030304101922324ff433c06a4aab9556035293ec21124f7482406b527980aa092293bc1070402067a93ac2072445432634d90c9061149ce09c8304a4e3104c937c7a30f9d49b605a837722b549960979264a4d71ff42df526981de0aea933d1f9235d499627683850c020a8417a875d1035498e06080bf165d49861d483a70931497e30082f487ab0f540c2849ca4bb1c643d3525b825e180487c52598e2a1d9a92bc5ad047e201a8f4c16f0c6e47a40d0525582c60462885c0550a96442a929c171090549463f187d8a4631054209854924620f32927c1730685492e37a878aa42f098c02a91fb8dae1d028eec10323f547663f18782a34b1a8433d464d8c9a099c1aa51578e121ddc1cd512b8c8a47625ccc5190a4e17aa57cc26515f12e568ab8412971704240ce4b7d8f7e1f2a5bbc39903422db638a877a96bb030406a4b518b2248aa3d9c7b30f92140a57cc2b5006127060bb817900611fde4e09217172a2db43fb48fd8ba6459a3fbcaf90fee23f2555c13f0e3923f647e89c11556085c5ca8b5116ee2d742118b7c96bb16b405f8b8b012e2d741fb83ed0b7e44ac2094b8ba1e203542c886f723ba2e625aed1a522b6071c5ae816902fa2e2c91d8485244f1efc3d047f7972a16b45a88b7711fa2aac25084d109ba2e2c5cc85910c6a16fc3fb8b918fe6196a5b6c6c116d92d4621288fc91ff05ec8ae48fda44e2e645c88b95138208445558af9017e2db49258b7711fa025c06a813f0f9e12dc8d648fda49e469486384b70b5a0e2435f821109d2469447f88fd235a20548bb87c90df60c3c8988b5d2296201c19c823f0fb617c41748b50a49f469447f88fd0942135c8d68b8b0df62d7436fc1750c7e1b7a925c6bf042206241f1924b0a054936349869b0cf5492e2d687c90f9e44c409f87f92296489437085bf0b8201e42b580350a6a492605392478b36491637a87f0a48709a4147522797222e544e08af916da12e410891a511fe23f48d691770df6489a920c6c70c8e19ea91fc6b706be47ba91ec3bd0f3e104a91dc3bd247316bc20945d98bb2) (ReplayFast.packedGroup 6 0x4a9a2b0d2fd1a4e4bec29c90bb25fa349c97d853900a20f8c3958789075a319203fd2fd0ac2319497d8e0d0a9230f404b8d270a7201441f1838100ae42ec391872b000a1b3437583b7076a09ec03682090252030420483fd080e38a47098e1d155615a423f807f0799158697e8d2725f614e485d8d2725f614e402883e30ac14bf66938039008e319297dd2fb1a4e08bc67752fb9a4e31f401c90bb0e561e2497b8e22a5f301ec1e552f79a4e00e402883e307594bb629e80392175375e2b585691b124bcc7284d27a5da349c6eb8d20a5df15242ae4f03814e491478152ed84a209ca693c27304a2349a96ccc6500ae3832693cd271a414ade9748e398e821bcc6b34d2784e6349c1288d3e9a4f14dc02883e304e60eb43c187e30f161bb43c0800504a2349c62680570a924b4413d83b70c260514228842508ed38be2e991629bbb0cd46bc4dd7808e00ec6264dd3837602da6e4c07900f635e49798e1280a309cc12880508e8715bc3a1914e9afb00ec3c587830dda1f8c037831b1e7d01460288cef99de14e429b8d2099df388c29f8d3e80a301441394c6b8a42169261bc54125b12e6e09490a90f1f1e3c0a846a1a5861cc440345e58a8219cc2f241f7890e10e2028c1f700a21a84309846f1a4e348469f8549189a015c96887e1000a0ed43e0c40f084d1a8613c85411a42357c68a838b071a1f0466792dd1a3217ac2f485230a4e19d41278d1d003e1a841348d108f83111c2f585d31a650efe02387c121bd09ee02b806e80a307dc13c92ef077e010c0fb8279186e014486f872b0f120eb413d84491afa38e46e48b9a80a331ac0288c7c98d7015c6778c6b1bba11247338dc98c564b7a635c043029a4ada1dfc1f704f24bbc61b83bf18d633bc68092dd1bba37241388d889b931a841428e0299df015c0238541071a4bb486f86730e561c9437587e300de4b440a28613066217ac51685d31bae110c6e94c6b986e011c13c8cef21be1cac3c483ad04f635f496e8b9b9b921a841428dec8d430e2c1c6833516aa2d0c18c83170fee11d4517427b84f64bcc65683e91c5d0efe63e8c6b25de01465cd8047073e150410f86a103e20e3486f87230e561c9400287890fc60eb496886130bd217ac33985230b8a149c2e9824f0fae126c028801f076a0f7c1df8c6ca5df38347118c650a920e3401c805721be1cac39286eb0fc601bc2af81450c2628b41988dc2a5db15242a090df0e4a1f8c2af861325b31694925c5270bcd09e66af82791a42367416582cf058e379c6748dc30a8219d49764da9828a4b6213ccda91abe345413c8d1925ba333c16682851a3909e61c582c9058a333c68e867506fe06240de81b904f234e46468d1107e601041d6924b1acd36a661b82cb059e0b1c1428da8a5db0e342f685e90a46093c1978dad802a008408d4da99b7a4b746714c379abe30dc6d980472176150439287e325a2184c2f585e90ba619cc6d484431b591f0639287e325a107de0fb8e430f8139b602b814d00dd390e61b8c711abe34546db804721762e5462c4e3f972a42ea6afc38b071a0af415d852318ef00841274c7187160e349648d9c986f0e2c1c692c91b451f061c5838d259236ca0fbc1f71c4634fc738804718fa1f0466183f50db21fea3e0c0470f8239441f387fb0f161cb412a90df058e3772043c08704d11f0671f8057008e0e343e090bb002a1c8c127800505491f060448e3f00ae011c12a90bb1bba1cac375878900de1fec0a683f1016e34040dd8e66854b14842a29125081e0ed20fdc079014507de0fb81fb18ca32041528c6d25e61f042b58c548f830a9463687c10b8a1734023838d18e242ec3958789075a0fc41fa8c771abe31023e0c047073e2e6c1128c36854b011c1cf8b9b044a0f9c2b487c1054a30de97a87209737152463547c187ce011c2cad0df0ac31cac1b7c78907590a961c5838d054e0a945cd41fb989a07de0fd8e0d1a4e390c02381f71c5e0f9c157c6d9075907de02392f31afa15ac85d87230e561ca4393872521ee1d3c37587890eda1fb43f187fb07e20fd471c8cad03ee164412a82831b9237b4163833506de098c004800f00de0c5c15741f7a5e635f42b581f7071a1a9c2ae85610b2a15143098653049e014403781450a0a11dc270848708c107ee1c081fb1a4230dc6a18e6d0f8234b2736c03b0a92015c1d0822507ce15a41d687810f161e0c00287d70dda4bb23e0c03b186e152402b83a1044a0e049798d110ad61f043f2871f0aba157c2e285cd0b96172435c85b71a661f743dc8e6d075a1e043c580050dda0edc953806e9cdb0e341f883f51a7232346afc487011210fc1ef80210a42093a3e0d2f31a2215ac01d854900ae0e84112878d0dd61e243e083b700de1fec2078451028a0fc46af8d39090e141469984770b9a184c3eb87e125a12e5601d872b0f121fec1fa83e7172907ee2a480570742089435086ab03f60e040f880391cda30f471490bb25de1c8c6bc800525e60edc20e8e1308a215a43eb84270b8a17342828e17093a10e2736d2f71cda1fea97bc0390db14bd639690ba9cdb00e473683f507ce42ec5cac54900ae1c8c3958725000a1bac3f187c100de01b42ae8209018216dc5ca4e6d8072152402b92f5000a0edc22890bb0e561c9437587e300de157c0a2861308ee141473684490886))) (q (q (ReplayFast.packedGroup 6 0x13d427991ab09462f928ddd1bb0ef10a2e14592fb19150a2e66392ff25e632ec14592eb0dda1f9c90684430c264b7c660428b851614dc27884f503d607cc279811908ee071c3098673241a13843f283e306dd4bce27a84f325e545560779154a5ff011c1408c8ea5f7111c65d92f78ba645aa979c0f108754b361d4913a996f06f4272428b996e0a2c29b83ad0f061f8c906861325994bae0a28c4504f632c2145c0470516323a65bc3e325b632dc33c8cc0a5b713cc27b857507b119e627884f30cf21382906d2d1196132de1f283f3196d2dde26480a104061acc1b5920d16ed4b66327818706a9198635b86350cc14a2627484b909fe49f68be861ca4d70ca4185524ba3b2157291fc0f522c545be02e8246a1eb01ec1f692fea1e30acc3a892e6a1cb1bcc87a4e8186ee0b02730c645092d390e3918e0d8a7242ea6fdc58107bd37de0a284769be705940ae81fc9bdb13840be84e69b4713842738d9782fa127a6c9c54b00aa091a69cc07b0ad234e26c2c54900ae0ed21e5c569079536062a592789aff15242af4d75a1ba1b3a69cc3ef079534ce1fa83ac9a33183c94d4d1180f615a41f790e50795341e1bd928899c700fc01c8e8099b709940c1834e8ea7010c19a80df04c61cfc87b87530e460acc28790de995b326465682c719b532b629f804700a24b7464f8cad05ca154402e90df049243743924cdba5ba327a66bc5d3090e45ba65ec53f008e437a643c6bd072e30e6405861c80ff01fc61c8283194d30e603f8d1125960144023853f0506326464382cf01be32f461c8c9e997b112461d8cbc99930f9c6644c41a3c61b6c3b94c3b8c56453261cc2e521be1c8c86b874f0562144c1248055188130d61028b768e530b946f141498a7e011c85d40878cee0dfa03fcd11259601fc6f38ca3010e09bc6ba408799c6111c6fb85d3089237ec61a8e07008e14fc6cb82cf21be1c9c3f68723000a05243298086829301440c88df3090e10e4228910d1bd9021e2b584471bee174c023853f059e437c39387ed0e521d8439186cd21ee1cb41cf8c3b00a208841c0838d0bda17a428c86130c56021c7018dbd1be6152c17280810fa6453c1f381910e422d14193829306760cf41e586b70b92082c0a4919d0fb930d66718447089237dc67a8dfa8dbb15042f64087888e11246fb8d491bf501fe68892cb03d207c403f8ca71932321c0e080470a7e0b2c86f87230e561cb4382808683230f9c2b4859a810f037c1cf8051153e0b941778c9f010e064419a86dd192906461c58b550212064451746dd80a208841c582ab06ba2bac12182410e421b2c2b1839180e609a2043c0df071a043c0a292d680ff3444965807f19d24b2c6ce80df00860b2c61e805104420e2c1c0838d04de35e419a88d515d22d545a1829105da090495d87230d9626d403e86dc80ff14fc0238051071a01fc66d82d7010e364c315833121be05143958c590dd609e2043c30f04e501fe29f804700a20e2c0f481f1071a0b2c61a8c3901be111c224807f05ca2b9c5a18b45153e437c1ae835f072207143958b530e0a137408789b3169a053405f927c80ff01fc29f80471a0e021c86f87270fda335a03fc07f1b02361467ac54125b5021e6f18e611b1a174c3158cf5010d335e2b483e719ad341e68392f3010e373c28c85271a2b18ac2f54d079b0235c46c28d7f0ba635243158cf58a3217aa66bc59b0ca609bc6b88c3f8c5617a261cc53f008e335c979807f010e33d468385630a32149c1f390df0e4e1fb4975859a986b0b2c29f804700a20e2c1c0838d066a437c5748b5516861c8c39587290e4a0a4417690f70e0a1db43f18c39186a0a1c4da8d07041e15ac131807d155530e619a838b071a2d0c0288ae905de0bb4172829104822d541cf82210702037c365807d187e30e436e89b4987f0e2c1c68b4300a22ba41218b55070206441988a2f0c26082c08483730d6e0e6c3bd855f187e07820c8c145065e043c3fb81911ad9202e3be880a9a234b2c6908c8d1a2a34646d18ccf008a111c2248d331a72174c31585eb0bd214cc28c85410ca6021c6a48d431a2234b42b583e71041369e309855e9b474b2c68a92dd1a312f2e5e58bcd09522ae26a4c4011a9135b635e861d1abf202c3be839a9ab71af41cd4d15991a34541418d1d058a0144172838b071a2d0c19a826f1a21349e28c924a953f0e2c1c68b43168a0d7454f46dd841e2aaa2bbc20f247d158636e878a8823435c123440387c602da043c38b010d0b0e2c890f084f30154037427380a208d611f8258825b100c6ad407f871615dc043405184e6357c096807f1a4e4bec29c822f00a209cc64c84091c8504b62b0807f1a4e4bec29c8051025a09e497983fb2602368c6db8d9d1ada2e5411a427980fe09cc6af8da6825b349c2b0803900fe4bec29c812d2602368c6db8e3f1b3904b603d83a31a4e158401c807f25f614e4117821f04e60e042c28279046e1c8c3958725000a1bac3c487e325ee36747068c3d25b20b0c2a483b7076a09ec365806d0aba157c70b812d0b56104410480e70d72078493553019abe09ca97fc47b07994bf697a87f080ff01fc97e8d2725f614e410f83810ac242ec391872b0e4a001437587890fc64bdc61e8e0d194e4b641d0854904f637241db806d0abe082409486cb019e039407487190f76) (ReplayFast.packedGroup 6 0x4bdc66383a300f611ec72e8e210a6e01041f48c0b081a32dc1d687810f161b343968275079a10bc3eb8db58a9238f213ac56f1b0e09d485d8d3c996f087c1118d3d04ea361a605c4f109ee109a23dccc7196e11ec020853707da01ec27884f3075a1e2c37a8db5014e12ec603447b87da4bdc04b84f103d607cc2798e1b08f6301c25c84bb18164c245654cb7998e0fb403d8097081a36d46f08443196e31a401a83ed00f6029c22186ef0de61b3439590f50a1a15bc6bd8275217634926f0d2f71c3614dc0208cb71a8136d61f6807b25ee11ec2578e1b0a6e362e0208d41814e1bd43c583ac9a0b457c2df4cc7a5ee392c72784431c2932de27884f30976131c2d18c2e97bb00fc85d4a778baa299e07782c0942714e436c459589e613dc50942899c4e4bdc72f84f109e62f742218d051cd60a247028677196d0a265338d410a7e011c27884f50512051423b862b1bc20b442ca90df0e561e241d683e314ed16565338d410a7e011c97b8e5f088639ac27884f30ce613841f1859494cf4bdc72f8289028a110c7358bdd1a0a013408d811901de06240dd81bd1b6a331c7028a67050239d2533c0410a760fd41d692b70f16362c37a8e8114cd45ae02e85510769394e026811a984f062408c4a6799aa394a2ded1a7235d0a2671382891cd645ac1448e6b1c4e4bcc2248d0485134c341448e531c4e0f9c2b485bd09e213cc6138407198e01ec0208a6709ca06245ee8d0525e6397c2158fd19fa20f32533cc27080e331c3298e270512394c03d930d0a760f9c2b485bd25ee166c72f8a670fd1309e71384f109e6138c91b8cc70376309a91bc4f309e2138c270930d1c4e14ec1448e530ad2161403d8041246d102e27884f30ce6102c270530d9cea29c47358e2725ee45ae2218e5e94e319cc27884f3080a138233cc4e50312029a220c4e30cf2070221dc4f509e613dc1ed83d9004e149c220428989ea13cc1448e5f09ee29c41f08027087529c61448e5f0a4e45aa144c4f309ee0a246638a1387fa44d2144c1eb03e6025c509828914e209f40e34a719d0229c46828a7b1cea284c1448e6b261a01342de869f03e613cc9898e05023a03bc1ab837ea62719640cc842b15bd4c3653d828914264bae34f8697259b09f433d4289851229c46828a7b259a4b6e0de867709e213cc27252cd9cea3a0434f81f31c0a0d549668e811b1613c427984e109ca0f8c0c481111c4e010495b8a831b694b3673a8e811b1615ac3298e270082492629d83f51041284e7408a7b012e3504509828ea46f194c73a818909be29dc9244a1394e2341453d8e7509e213cc50983e307ee39ac0de84e2942700fc53d8e750a7a3a046c580791426062487280a69d0313cc27b8be9812616041f04a139c4e13c42798443142639aa541c5d5058129ee1fd92da94e3111c7134a138cee139240ac65309c90a261448a131ca50a2640a83f90511284e2de92f71cbe389c5098cc7102a0f8c1448a71080a39d2538c07b008214ec2b483ad0f02299e366842b0799284e40a84070511205640a8653051213c427984e0902b29c450985bd09e629dc533842b102929de73a8e2717d20f9c7294a7194e234145ee8e2694e316f427992f31cbe29c42158a8294e30a2426f8118942713cc27b8a1325b6394c5388a8314ee0ef45374a718ce60a22509c40505130a2473584b91cd613c427984ad14fd0a2673584f109e60a2454184a315110a2614492eb142634147358a71059e36d453d84451cbd29ee27a84f32599284e08c837d0d3e1a5c0f581f31c0a19ec5388a1314f6071c024828d1a820b2c6da8ba581de046a53dc11914271a7c34b867b1c0a39ac27881eb03e613cc68281c5032e285450984a50b462842144c28914e339ac27884f31476128c51c42899bc229ec1448d4105a20b541638e051a0a36d42ea80ef1d010a261448a7b1bc207e4352854314e22e9418491558baa17b25d2cde10e6e36d4162827d1c0929ee6f08ba51c0a29ec13e8d4094f745546f042899bc239ac53d82891a82455616a81191a090a266f08ba51c0a13c42798289198e04646828195142a128c5094ba585a60b141688d051b6a45546a04a7b9bc21a7c34b81eb03e60df470281c70cf60b441468d4094e307ac0f98d05038607141448a7094f3031c91b4a7185aa35022dec5bd14e239ac53c917325e6397c2218e2694f313c427a84f314f2128c53d4a7189422e9427a84f114f613dc5388a7d0b564c044c34ba5974a389c1f183f9080e10147298e750a76331c98687ef03224c46329930f88ea17a2986c04106dd2e962de8e27184e13cc27884e309c237840fc84f50d4a06ec0de8cc71c0a19cc73a83f516e22f4416883111a822e94985c25106154c261be81c6a60f081c88ad2ff235d309e5ee8d0497d313cc27b913525b6331c1fa8e7497bb111c40ad2f71cbd1ffe37886e68b7b13d42de830f17d213d42798c2709e230a436184a3102916f618784f509ee4c1c35f87ff17ba084c88a877b0ef21f443fc89f309e613dc27a8c170d3e1a5c8d692ad0b7a12842548c1b0b0a2b545f2c37d0cf51ffe35f830f09ea16ac2e087ff0efa46ac4ef8be526014c1e18784f109ea13dc60c8be713f24c1636085ab041e4c0e8dd839aa6031afc8d692ffa2be170297dc0a30de21b4a975c2571a814836360839497cb)) (q (ReplayFast.packedGroup 6 0x11ea096c54901fe0a346958275196204b46d08c8b008e11ea645c50b21be1cac3c4847b0a1613cc27b83ad07c60f9c89a8de098f74b1c0374c5b81de284e024811a88774bcc36c8dd5058e0b446d591091bf1102613a840908751b663158e0485170a2c16382d11b350a2e6e082cb1b2904b613a8a130db2184c13a828909e60a2c09680470a72437c39587250f121f8c1d6855f07c6378472783e51b691b6636c82751427102465546d9851214e428a92f304ea13cc023828b21be04b439586eb0f120eb41f18e4f0db2110c71e916d028a09ec63d46d99cba0f9472544098812302a28acbcb04ea0a246458cd30a2a342c29c8ced008e1b64279812d19f20eb41f2840b19fd145662d82891796334c29c82751916145428c8ced008e325c67c83e714260eb264bc4f309ee02241f04c5b8ad215ac67c8e8119b1145628a8bcb19a609d4645828919da316c2ca8cf898b7087c29c8cf3074a011c1f383ad0f021f5c2e287830fc63cfc30985ea979709fc5e5428d851a2f2c0dd84f109e6138c146840717970a3413a8c8b04ae07e43528ca104a20c2c64992f3197613d427992db0e6e329464e82c505ca2d2c2158b488d2f08448684679844614d4971428d8d3e1a5c14692cd051a09d433c827f1982333432c827d194919e633c82750d3e07e427881eb03e61a94279827f04d609f46608355192e071c6528bcb066a32749348257261529ee18e896582a21c2c1cb467984ea09fc645428d84ea0a3421dc28b195509d613a8a7b04ea0a244b2843b18b63a0466c853519da01041fa867898b710ec67f8ced25ee110c67d4515a5ee33ea21dc965087609d4144851518b634f469292f3088634da62dce811a26316c692451592ca09d46b7851498b70fd402085350cf30eb42b5807907ea010433c4c57a3b23cfa28ace811b06088c62b82890a6a4bcc6a085151c360e9462d87e10abd14561448d410ad614d41cf804107ea337c28a85c50a864bac2f64d418512152c2a482511ab914561fa8041073e15ac111851521fa1bc42638d6699bf088c026828909e613dc6da854325d617b42e285270a2a0f84378802719bd315e30992eb0bd1259614489650a6e38b24b2c28904ea342c9798e65074a3a046c880791b4213cc27b8c5707b2158c716804112ca397c64249658446259262bce6b07c60a2413a843b18ae361a66fcd670312047262bc7830fc61e2c37a83e31a16351c0268da11d02364427984f70abe184c2a185eb0a4e359c1f0818921e510ee13a828918ae350421d8d0b1b42337c9798e649b4315247234cdf89e613dc10f853919be25942b183d907c600fc85d872b0f12361e1d68e2c99bf00fc7214965874a43dc3eb8f310b9a0ccc53b8dba887709d44b2843b19be35be1fc8c0a99bf33ec67f844319d910ee4b28d4104ea0a241d384f509e644ec21d8cdf07c633b4679803f0a720e7c1d6856b043e1e043c590f70fae1cb497382a7047125964b28c0a98b715ac87b87d725ce17341998a771b4125961f18d41007e0a2429c896521ca359a4b2c2751a820f8c2b5803f051214e410f84f109e60fe46b7859b18b61c8c39590f70f124b9c19983ad1c4211ec25a84c112ca29dc3eb8b87054e36826b7c03f0a724bf26a0c2751d02315c66c8e811b220a246a08d6f1b07361c6bd844325e6360a6b7c3f909e213cc2714d41807e14e47408d41037a361c1fb90bb0e561e241d68d7a9a83062401f8e81012e1a7c0f581f3038e0d546bb8d410e5608e41658a771add350637983f91d0213cc27b83db00e6029c1fa8d7a98b700fc87a4c5794f609d2538c5410cea455208ac0ef022919e627884f3261109d613a8d4114e2315c72c82890a6a39d462d807b0ad20fbc92e915f1a4a19e4628525d89e213cc39587270de649728afc2891cb239d487ac5352175316e73a82891cb214d469890bb051231bc39587890a6a38541fa87fa98af09d46a08a711cb243d4979869f03e64b6c135825706aa315c62f8c7518c629dc8af8c5aa6131e2c3c286f524bb1fb4053859b246f062440a50f584ea35045388e751cb24bcc144869f03e643d433c8e1b25b637ac135825706aa35ec6e38a771b42457e07485cd058a0cd48784679851209d46a08a711cb20fbc2b4807b1cea14d427884f30ff620843c586530dea19e287ac5351bc238541fa87fb0f161e0c37687e31e7e184c8b68251028a09e46b04e75806a01046344e599cb239ae01a8c849cb332147358e5900f60e8c1448e750f021e2c376872d1c1a351c02690f501b603bc36582251b7539d66428e59051239ac03d83a30d3e07e40f986a51cbe435c73a8d47009a095c1288de5061635ac1108d810d960b9406d8dbb023a49a40de910384d60d5273ac5391c5a0fa41d64e5f8e4639d4735804d04ae09446f28d6b0442440c06d80ef0dae36ec39a8e5ea2071b8c87ace6b2206046a73ace0d1a8d39ae02b8e469cbf0b946c04a7194e209d2727c4f109e619cc2704d2b8a9234aa613cc27014d38ce10986c30736445c8cc4d4184ea33e46768041051214dc1f483ad18161014685807b0f0a1fb427884f31a8206242728653032135066768041051214dc6a0444189e207ac0f984f30881389e33b85ec99e715246794e0582c645b26f0c5491c65331e92e8412996f1e94209447b8a92384213ac0970512) (ReplayFast.packedGroup 6 0x118298bc10b02122a3a98ac20d024e469a38bc65f0e2e067a971c8050fe64b8a73ac3231ce94c4e2148d18a4fb49f427d46638d62198a928d25125dd478626b91e08f1f1e3c30e512d820e44b2986c6bb0a054c2e3e693098f62112a97ec027004203328d3d1a709f94bce0a0830ca25b0db489652a38d764a8a097c12f08ad4a8e260927506da4a8a975c10902162aa28c3d187235d4b8e32e86830c394b1e0838150a5631ad4944c4b9235d49ae2158456a4d3049c6ae46cf8dca1b3a92ec49d092e06048b1524b8e1633fa91fc5f708b148ee35f8502a44b12ac5f651f18d7e13ea8f1c4cf093947661a581fc8cc7130c33150c1a1823c6c78883e71e2939b61b38e6ca2df061c0bf843e9c7f0ff471f515f82820c2a208c4110e45439634e86951d770dec33d42af808e0aba749c55122dd07ee07b915e839f1efc3ba41cd807e43940fd41a5807e439405241a39d260b3c75d4157834607340d2415382ae073c0a951d382de04348c651b382de46328cec1d5033d44b62609275225a06928ccc9c5062a26da8bbca5d06422fd27f1cfdb1df20fa47f15139830e0d5a054c0a91fc63f6c1f28fe680e344e4038517387e23bca8afc347058144ee10685f922571aec93e8502a213201430e50f582160b8286cc6b10c3943462fc812721f141de35d9069841a140a792d0d9048d3c7e39a878d22193a7e1f38e9e9e3b0fbc2094e6b842639aa77fc0371d3539d61058e6a9cdb466488b877e9cd71b0c907877e815302a47eb83eb1fa502a61f383f11fbd029605480030149399601d806d1cbf44e43fd4e59a2fa140a725cf1f07ce3c72723ce471fa60fbc7794e4787ea0f9c77a4e4387d23c9271fc417224938f692583ac9c6f200c30e4e1184523bfa689c0391a2537fe97b923e8ea70b343a9474387461d0a412c5791049208629d88209a57083c6954cada59632b22cac4a30b2937de3589288972b14ec5ca46a18b5a1a826f8c20f23e1343e07b8d0e99270844649443b808610ea0c8c53b032137861c4919c9bb7031c91d448582ea12126e6c20f244936d610891769b6312bc8d944ff89d213fa6c1c53f1b0534c609e8d309b5704d49354ce3808e338a6d2c36525610f4e26a83d29b4308148f14d9189a644aa6c3c4d523a51f4e11187d28eff1b0c3bf428d81fe0a325d1c4f31745360e02383ac9adf14dc3fd4d6b80f215ac1304d63800e04726b0c4a3233135762fc82f49ab346bc93784149aa31afc2c892a324e935362038027003206d405b4d4782fa126a6a0c57907c134c6125830a9a570e4c89988069a274b1c0344cad995a329a687c1f303e2342e2ec82c099ff082c0a84cf9840a083c105897699bf337c1f883e720ed337e83683eb20d1336666c810d021228c266cca0f02162a8a666c35b06ba2a9a658c2a105b532962c0809309be135c1ef4c978b6214c2649c0bf24fe46b2637c0c10b5610525c0c3f911d3024424783de8f6712948d645e78b564c022cac81316fa13f2205c2070341102635d90a884a71aec10687b3254d0036006840b1c5a094c20445638baa179a205c00d0ac6349464582530a72087c97b8e1b04ea32ac2ca8e1518d200e470680570ad20e840968723000a1f5c21683b6877f11d42f5400d801a158c1df8c8b0a6e00ec12982750812323c71f8ccc877f102c622400d9916003412983be88770b5486f43bf8a6e2f2c28a840925e6399469b80470876437c5ca8c74801b322c006856304a6145420486d91a8e37941df82c705a236ec8848e0a877f14dc27884f50812351c02390df077e1cac30986eb08ee051413d8c848ac7094c5e5400d801a095464941b98372345c16b8d9a83730b3c1668d1e801b324c1288c8b04a6110c28a80490ac600344748b811bb60b1c1688db1037237fa5c0c04925b606ec86d828a91d3012468d8d3d25b606ec68f811d058a03bc68b45638076011c628400d888614dc1d0812d09e6158c637800517021f5c00683b7085623a25c0c4f509e610b42178b8098df13c427987230f02437c1d68d3d07c632722b1c5370ac615a464b8d3121be2e546374c9399160e8409681f90d4a094c13a8bcb0a2a324c68792f3043e14e46b18ca50db20c2c39b8d4d0b9a356466c840921be35ac3918cb10fad32960fc86a50db2354418582c71949336602280471796343a205c27504a7322c129840b05ae0b540858cd925ee11242238e5d1bf230ec6ea4cd9a5ee010c29c8e1b18d237ac22291611c42184c8a6440ba5ee094c0218539191613c427a8cd91c3631a422290df1c421cac20586eb0c5637dc13d4cd9a5ee010c29c84f109ea111c63a8cd921be18ac39584770dd64412129ccdf19164bdc70d8d371ac614dc022825319b3375407f8c7522e6336266fcc8b088e11146928d591c42094c205c0ff19be14d4716840508161102679c5431a29337e634803701fe45cc6e38cd9a2da05343099160998300dc7364cbb804e0f82658c5630ad2325c6b04c8b991632c20dcc1b921b532c613a8cb10a2a13c427992f31c6e38442218e3d0376101c2714c8ba5ee38dc2238e1088f700e4706412d8a9204b436c847b19e504b62a48dcd191604b2652c7371a9904b6096854904ea2f2c28a8cb11a560b1c1688da5221237c2650c6d90a2932760dd84e2825b04b46798c8b8a9211ee97b8e37088e)))) (q (q (q (ReplayFast.packedGroup 6 0x37ea85cd0b9049d4eae2ec82bca7533e847c883e51f31175e2ed85d70d594e9e1f98d6e9e530a8479453a58402080c4c153a38ba2173c35653a1841e48fa9cfc5430bd94e6e3238356a3f31ad425c863723f213ea907c6c3241d4d8e2d688068b43167c2d051c7841e471a196c32d23c9471e8e380d685470a8c17a523f8bee35b280ac129247d1c2e38593889ceb1afc9544d5f8d760c7c6af84088c331ae495487cd0f9e20143fc86190d121702735c02907bd36fe12a81669b33083c9c84a01841e0e62398c5ad0b7e1cc414d49ff8b5e48e49b1829a93ab471c06a49cb826a059a4d4c04321be40540874999a132111484a48578ba610e23aec5ab27211a4606092bc8c8315f41ec44ff8c8a278432289bb0c8a4e6c4cc837d1cd628044ff86c10c8e2754320869d0d2218bc34d835b063e0e543bd87730fa213fc9cf80af01561d746878a67038a085c10a89fd1cea26223aec9a913fe16b41c2885713960a846cc875c90af26a44ff85ad10aa215c6df90cd273913fe27f84dd042627f29cfc64513fe1b047358a01063e191c4ea835b072a1ddc3aa8773273626641be89a90b5a0e14320862f0d36431c0e480ff14ce32c44e5939d1b7d13fe27f84dd13f94e6e3228e6b140227fc360864713aa18bc34d835d239605bc3b9876306860a7c4dd831f0542272c9cd898912ca27dc0a090e1273b0954186539b865247d26dfcdbf21c21f6c2fb89f69cd719144ff86c110aa215c34d8e6b0bc644a44dd8311063a272c4c4824d1b5539ae322864713aa26ec1ad83950eee1c24322864713aa0d6c73589fd08ca11cc4fb89890252042c67f520f8426483a27fc4a109fd4e6653c923926c71e943a551eb801a0a226b2c6c123d60e52118c21f00aa359411853078d7e4c1a79cc449088e3ce2848d09126c54e5e2bd93929fd314fc7f4537d84124df29adc6b926b5478e32291e2a4d30c6c93452018b5e480211bc039046d4e5629e8bdca3c319148f0515f8c1e457a71fc5791c7d0f4e32583d2a51f0dec9474cc789de331a49ac3a7126947c62bc83d89a0b1afc68291f0a3071afc8c185bea36f46dc9c453938aa616d21cbc109072d469e1038109234d4e468e491b7a36e444a905ccbd2416360a7f4c53b0a6e3fa29c6c5390a7a14fc84e537186ba4e3288ac6bf222901c63fd803b00e1177e2ef9370a48f010c74640a38ad601e492380a2a71f0c8c53451bb8d8246ec8e5538d82de30d2999c31b26654e2e1058323271121ee109820b10f54e26360839a855f14fc157520fa41e46aa8dac6bf23692e2e1008b8aa50b084c92cc6c30a06445c8e251b9a36e4722889c6c10b7d4246848835f06d62ad2848cbcd06ba2b92794c361222649649424e5986fa44826aec6bb1cb210223b4c579082e0f623aec3850bf20c54150881b0eba1da4406cd5d03aa0d0a242c211237103e679480f9101a0fdc1f99090839f073c242538786c62eca30fc61f253144de89b9158996f32dc3bd51b9814212fc8dc461f9016187a9c2c9e906da26da9c1d0b11a314e0602e8248a6eb0da49ba532d86424cb2563c36106c62b1a9bfc0c1017e2cb29a9d19d26a617aa9bec20b0402265280dcf7120360b3c7db537b8426140a9bcc4bb1cd94dde0bd837706a54dd61b18bb68b43168429853738216112a9b8c0fb087d4db69b6936fa6de279c1908980a6df0c7418f898ea6db1fdc4db832312f54a3618f831915cd2c0e1888b02a3334a348cc89e6a51b4a3418f831913654a3694687f6933b26741b4836b132526764ce836713854dae00d8029016d354e00a8d52a6d315ac41053198d3a1a8c98c429d818e0a725f2c69d0d2a13745f2536784ca02529b2c12712294d8e5608bb506ca2fca9b0c3e91f214d7e2ea82bea6bb2a745b58bb706c22b0a9adc6bb0d7a2fba9accb9508f545de8bb8b6aa6a7145c9a953578046007c00a824b219a018a55cc35b06ce0da455c4965825225929aad25f05422ed29a9c5190b692f260b8816f17914d2e29d8e64956f2a3c1b58afa953b2a74554835d16b52a761b3835b156d1aae1b3836915391aa6355869d0d521a549a54085810a020c0fe5351802a005c066534f81ee0d1c15d534d8542497a9a5c555049d4d2650a810d14754d1e115822d126e44e448b533586464cd28d3c4bb234d4d16090830ca68705c40f05341825217dc7a6c3211e9944262fc9108a64f12ec993533f9aba1d5c71b533d86ce4a122dec6b50b794cee3d2877aa6734b642714e6d863e39b299bc80b21b1467629185270b6930e610586bd2582130c1b48c390eea1a0c3f99158872f08048ce8396a66b0424105836b098e20048cec7770ef61c2438a919ca667049c2fc878ea6630c743fb532f833e066c1f69238a65b1ad408384c1264d30e61918c3925311c5e26387168e7b05bc1b0873c8b7b083408584b90b7937de1068df6a65708a41168306a65345f430f5327840246bc3e687cb0e121c448ced19d02a1325e95f863706ca204432f47df89da36c431a87bf0fbd16ce2d98c969c8741ec7219070a64b0c744b2c20b12c93d36085878e92cb041c1b38964822f012408b467d8c7e05d424146239e963d341f38f548c3f188c33e861ea64705f40e15321819a07f298fc207132949f635d84b724f91276269849ca63b0434225531ba2c6127a98cc49f03da) (ReplayFast.packedGroup 6 0x47f449c50ada15a111c7cf526182fa4982991d2ab240e29e2990ca83216203dc08f530d8bb610e294bc59123053f8e10a92969c8f391c7f14ab986d62a8239ccaa115721ce297fc21526454bce2638acc8d9318a436452eb8d5a124470952e387ea36da95dc377233d48ae0c19366a30f081c25491869cab39c41fa8cc28ae70fd41f48e548ae315c42b986aca3b3021499051d586da4cb2674c54119d1468617f91d8a1c74bac50b810d1479292652490e3062e0c4c5b551578ba610fa7f4d38d1fd23f6c29a8fd8a28b17842f18530a28329841b18a4ca1c728f41888a5c97730db45dc4a49969e292418e8ba0a14319dc9cf4fb59ea60b347da4e3d808a0eb25afc5370a9638f21ffc3ff16bd40be33993c68f7f18e43df4d2182e23482803d26f1ce938e610384a9235d38a625f91828cb7084498645bb8cb645142dd4e238c1e4bca62bcc571add026e71c92e680db0fd404d806d0e5a4e547d7804d1eca1bb475a902d198238a204dc3f51d6a0fdc81883e30f2e1414819902d0f823612036c3f5205a0fd439693951f5e1bb475a80350742015c13d806d028a388c12b809b044240740098cc101b6046c7b2443380ae0e9400286cb08664b52711c3f51fe209448198faf27624ecc6c290f71c4538a612b901c9c470fbc1fa902f07c6103c4ff859d1ad6401a70ec57d091a0f7a70bd2f104da0d4a709c5d7087d379e046841907b5377624781ab09c5374e9d88d849b93174c243843e9b870304102838309de4e24982877b2686370a196c6070659370e3bc87f90ef61e9437e86c1041e4a842d580c10a6a104c06a85690132166c87193b49b3b080c050922a9af30d748e54d75862e46da6a5d38321c1348610384a90a022df42414ab18a32149c2f643c98b360f243f84aa195422ae45638ab099d3174c2f64cad811202da653c0490112374a646d1eb27450b0e35982c298e3146c2d2434182de0d0206cc007023604740ad91a081a7034c0e880d898cb0e1c09387188f5f46bc22787af0f9530d635b8171096a30d23b2c35d239605bc3b24c3d8a2e148c2f64b53880a1692406c36310192a7e0be84d722420a1c0e349a98b5a23e635f92ff1ce923567be8447209d23462ef8d1890f324b4494803090eb21e443a80308b9317249988a6c8b930c7c1918a328adb082c8ab452994a62e741898b60870332b464642b18456089c14742478a5214742d24233863e0da416d40698c0e0c2202dc50501f101666ba8246802336746908051044230f41c58381071a31c400880591bce0b2c5748b4316aa235417282ef05da09046778c65136a2d6c1198039041e02fc9c485ad250e1b04391877b0ee607843ed856d00f901660088d9d1a4209b414182851af2329c71492e721ee1c8c9ca401198e23674690838b00b2329c01f8011059e0b2c6748de704da0a146bc8e290a7a4e5439587270de61fb4034837f0ca619dc02d8e2080d30a14714826d1af23674690803f031206f46b3805b87ee387202cc26f05063772008cc711b3a34841c58011066a35e4978827104de384c7148ca70ad20fbc29e82391b92475439583651a950046008838100a230f46ce8d2118e208846f3826d05060a146bc8ca71c520cf46e4823922821c8c39582930dd6016417782410d9623747118c6511f216e4850806880b336746908283194e3724028838d11a24b8a008c38d00a236746908c7100b2088400882a9055a2b9c02d8de704da0a0c1428d79194e38a412f853d04721c8c3eb854b1c45016e63880e91c2e0e341548b4507160cd41af8a9f1af22d4c97891e1258901666388d9d1a4201441108c3d07020e34674807f01be37244d48dc305ca4aec5738b4511a21c8c365874f00b601644d98b4f0562083c2d686c10c7617243ed868f10361dcc3a4871914020cdc14c49a9a7aa18ac6388ce901be367403f8d2119de26a40c981951bce453470e53d59b3a3484028838d028a0cc43098e230a964b82971c23118c936769658d9d00a2095c6e182e507160e3413e92e31bce0b145a152e384fa09ac6eecddd1bcd3c9601e8193014d3976105820f131538862b5859a9a7b3c9469e8bcb1c42111c72e5253844601e43654e5da5ee3972792ce21100313c427b82af0a1b0f8c213450b8d6e0c7c400877725c61dd2208c4110a1a142c7928260882342ec20887230a2243dc13052338a7211ec9198d7e8823104485d480d862a0a842fc8637101a200c86c480d8eae1d8c40651179cea445c9c44c5ba51e05ec8ad8c5b03891efe25792528f6b1efc3da53c5899e047a1eac4d307a906160c293c49bfb37f46f4844919c94f4e276842115914f360c391fd087a4f329e8c37f23fa4acc1e884e6a79f061c9e6c64f06a54f2e3be8398a793398c2238e2aa78f15042d253c5830200c2735ce6b0a614f0e0fa8460a78307bc24f51fd830e47f2324c6490c9614c2001c4ef09d6000a9dfc04127724ef63cc83ac87931cb49ca40038f2200143cd87810792000c1d653b989de13ac9dc53bb800a0eca1e3c4ef09d615a41e343b189de13b41d853b980f60f229dbc00525a905ce02b83b280fb43dc03e826302e61b2a034ca010732082c03453b58ad20f329d9c72308f54ec63cb872d08f535f62a580550f0235f486b927893ff031c4ff53af8bc2178c2d953ad871a181c3564dfb8126)) (q (ReplayFast.packedGroup 6 0x4a3c456837d105a089c10e8229045622dc44382b1012e4af406980bb017a0004208858f0b12229c39190bb1f463e9c7d682610e821cec36b90dd0489229e116821d045208ac87b90d70d9609847f69005048b0aa41224411844e08a41158ff91f9e10448084887908222c444086c114021de43fc820f06fa14ac2c28673050e1d742df81c7217a22ec2d390c308392206458822d04560d647ea88871159127646388b1045a08ac0f1939b115a2204461849d110f0d6c451449d914607fc458849d110608544308841063a445a24ec22d0456078c9cd88ad11621b040b788411b6a12142548d79116e22fc3bd86451b2212743d291f311752206116822b03c64e6c45688b1118e1b041148219042e2184441835d1af21ddc3aa810911460c7465888a91c46259445e4357830e0d5a43ec10902162a92434c5ab0739219e31286290d59218e04490e890b71124223906090930da456948458ad600ec410483d895e131c25d8c2e90530d945b7471d840e081410189e286af08b4115864f06ad1c2e10282031099147624f84990c8a139a1d4ccf907250e763609302803b20a428e846f003a23d20a8c20b0e1633fa00ec51d08de20a438e839d0a3a0ea423a895f10fa04a4085885b04120544384877727120072414c01d073a483a399c4b71c651c7600e839d108a483c4b644a58c022db21d3c4bb0e790e7628e8475074e20f400e83a7108a21f44408e75042220a41ce925906b2218c37d886906b6219a1d4c4690a390e9e00e851d08de11a41d4831d11ae0e9c47a9197110d0e9e473820b11ea49642ca835f120e0e9c8f088ec8903030493d44558dc2481c40343a9803a0c5c252871d109222ac422891307520e9c8fe8911066614746b084a30f9a1f243db91310f7a11a448781290856115c22a86830d1212044038299004a1ccc86a914e908b11bc28e471d803a0c7442288e5094a007418e830f114e23ec28e838304160ea41d391fd1a3225042d788e70252397c47681450e3a05c44438f8914f21d2c89887d10ee64aa450088f506b2085c6d884dd18b53e2612d88ff1b611c762d7820b07061b6c38e87730e92280414c835904b645746d84e5f82d207b438e8df70e9208fc14d48e5894a007418e830f07520e9c8fe8d191282082c1c188a711ce239409488fb1f1205a436d87c91cbd3e2647d851d20e207d46fb823f1f1123ee36088fa9f1341ec7c4874aa0f70a6c2d688faa0e30e9c20e88fb0b4e1a7436090710e961dec14c8a0104b60d641aa507191f61b047c4c7d11cbf4dec21188f498830e0c0b88c40894b007418e84a49bef181c1854d7f8d7617e4093933e805700ec01546338c6618c43ec4d5f8bf2357a5c8c5f9172135f68628f169abf0c6c6fb46cf99be41ec83883e5210514b6367806e8a3b14b428e85ea9a23082c9c443978d7a0c8c1cb47c38d7a204c9e587c297230c6430e4b6d885604ba55cc7c909f5256e87d8d7e9233030448c494b8426357a3bfc369063e1dfa4a2c211223d250627684eb12b524e61b2918e926b2e443e547518b9a1d42496c6c10b8124661de91de91bf05c48c348b596da2802447c0a11925213e16a8f88905f07cc35647c78c0e0c1a3a8c0e9066a0acc3a8914e8f7f05ec1a7473985a232f221ac4ed09d610d2192c38707060c92252c4a5114d1be655c87388dbf0a0c20644a5817e2112123c54918ad06766be8d6e805f0c7c9d0402b9cbe01ba012c5512701007600e8941084a00741238940803b49844a5819d126a24e436f8097128a22d4427802f004a00ac00e8c93094a12a443c80b5111d067636f8097128a213c45a84a1033a324c4a046df909e49844a586df12821efc37c84d909ba4e3237cc6df0df225023dfc6df1282067437cd1e924c2252c2d182478846091a0ced2611296489c49c88b5109e02fc25084dd111e080c0b880d50df21c440ce810d11bd1b7e4a2884f116a49dc2508c93109e49844a583a90dbe24e45d184d327191b7e4278945042222d42d684a123061efc8d69261260214d468887c92262201c2a5914b0ad61ef44a5882f073a1b7c1f184df21fa223c31c87c68dbf11e445a8945109e12848d687c92262452c12d84f924c2252c49684e30dbe23fc48c538d925a02844475277928a49844a5893523d224e42c284a324ed1efe4278211128a1afc45a85ad017e49844a5882f005e0094015839d003a12848c191ad260235643e487cf0a6a1524898879f0f7a04fc8a591df01ae01e42b783ef006a43f443c859b09be134c3f4888f127210cc3df5383817e4d9e10880d4a687025c06a532da73e0a3a93fc21124fe46ba93bc8b50b5a3cdc42752618ca636c6296851d0bd92df626082070d6a36c45be91aea44f133c49a51e9874e103407c892c9e6f08448c1471b824e0e1c38d92769e671ae48544935874e0ea473049318b5646d2438d1df244e1f1a3d0c62f093d13260868716848f24b44278931005600741d383a910e2091c264888f016e1e8449c8645099e125a3d0c84f01420e9c1de84b30a0a3cca264d26109ba118c49a4247925a24c44a2894b048e1acc2c887a1125a213c015801d074e0ea444780b7099202848f48f3712320ef499647a1928a1644359884f1262030493089390c6a0ef425891df17221e82438c20908e221c2930c4d124c11a5e0508696a65b) (ReplayFast.packedGroup 6 0x8a41138fa3048a194c7fc853d0526166c3f8872d197a3fd2149c22704560a3c014801b08050976116822904823fbc15482ab068a0cf419d823104ba097c31e84e90712089c014822b00361b0c8e282430ef61dcc05f80c50e2a1f6c2ff8293051e3fe42018229044e3e8c29e863d116e0d141228653043a43f4415870f10650a4e11482271f46091410e85850b460a1c3ec8efd007e0ac441992fa84874714899829a84830d14118825d04be18f445b84e9048a194c1c4822d044e08741498291048622ec7d684850d8647143b98241081605bc19f83e30b4620ac3ed902b0bfa14f487e4241a38a1dec11682271f5a08c412088b709d209141c4821d03c2049c09588bd0b0a168c1438f05007e40a4759853908f6344c391887b10661b2a45ec22d044e3eb4815853d04560a3c04b86c31d6647bc6894485845a089c11582451faa2234456884d12861afc24289290b460a3c04b84bb238522ee1188291052613a41c4833b11620bba45bc213040e2232458c6c30d7e250a31ec89b0c7a08c449e885912d6226605f92bc8c7b0914113822b012e0a3c2d1894f014221620e8c1d110b2074449e889b0c7a253c116822b048a3f544908345046208a4050936b1dfa0a4c4b588a31af118f611682291c4625742768205045609147ea892102de08c411385a3051e025c42c80bf03421dec50083930d7a0c3c3e3896e834309141188389045a08a438a81e10342048431e41d1845a08ac1228fd5044e07440b488ad0816168c1478097238a1dec37e88b1111620fc0ba92ab1132364444b48b182d208b411582451faa05bc0b8884b123e4aac6c8891c881708b411582451faa102c48d816f1125102e116822b048a3f5445686c303ae102c8f7918501420fdc3ec48ad922e05bc446487b8d8647bc05087d88817102c0b7883e881708b411582451faa222c158891683a308c420580bf109a08c420580bf107e08c41a2840b238a1dec38a82910186031405f81d10e1e0ac411880bf10a11c3e11482271f4608b47f782450ca6087411583e30b460a3c7fc80970ad614f40cd88270b36037c02187ed0da5102e122840b0b461c3c8c2888d128624a435f848510991f66109887b04611c3e122840b0b461614118870f04261f6443dc86111391f6611884bf24262542387c88d097e24a2205c88309d208b41148e23048a08c41c4822704560a3c04b840b0942493418683071b560484187887b0db61dcc40191c5126610244a3440b88161c3c4468db5107d1c3e274822d0452388c1188389040e068436d871102421dd418291c5065224cc094886c88171c3c3b9840b0fb121862d693908fb34714446463d861a128492642ed846202fc1c4822d04523bf478282ed15550d164568345127a226c118885912d6452c8998d78868b22b4118822704560d14426888d128602fc10186bf22961d2c89886fd0fea035443092c2868b08c4113822b04260d1441f889d017e16b48a5874b22621bf43fa80d510c2444a1a2c23106ba05bc8e2877322621d8c1a286850c7a18ec14c80bf018a030c41387d8915b08b411582451faa08c44458921122e081c42580bf124616b48a5874b11461f4437e91c5235a066406a47d98456089c7d3822d200a08a47f6821d201e3ab42a5853900721c7c3ec86d721ba0aa493c48ab915a130445548ad9132129c44d48ab896a258a454c5ad1145229e48488831249228e3bc87f90ef61bf411882270456444c4308dcc913f0db426448878c5e18d431b93468a9f1adc5008da1107d0d0e1a1854f0689220e116822906561f1a43dc87b127a083443648818082359a430c585012e0a3a2a7c25f0a9d210608d81c88b1f089c114858e85df0cf417682ef21f120b6426884b06ba20fa33fc20f271112c626880f8877b18dc25883bd23cd12ce113822b051e0d64295802907ba12cc42e895712862274060820f014203548f786f70cfe1adc3cf8975082620b41de89668967089c115828f06b214ac01483dd039e20b4259885310be20fc42685ab0b2247b2259c4b3112e227c44685910ebb083c3ae44b38142080c25985ab01821a441618948896725645bb892e839f0d640e7837909662104050820310c225644a98c35125d12ce429885f10aa476c41f41cf9102214c42a883f109a212c259870b039e4722440c8410142080c4308953125e247425986c126e121862d580c10d22035449b923d0ded210644b8899111a16ac06083bd041e32dc8e4482d899e03e2409c35f14011ed63da8812903308b411583791fa91cee25c8db4846308c4122449d90321df46d042458a5e147c2f642319162231c1228883040a08c41bc88ad114612744618d790ef61c541d3458f865e096224ec8a311621b042088861264a04a423188bc882314bc28f84730bd50ac625f9184846309144638841110608b41158fd5115a05bc45888810d8228043bd8715046222dc26292b8846322c444086c114021dec37e8715045a08ac7ea88ad02de0814329882d04520f8c2d182b1012e4dc40cd84a1021249344308dab11524af406980bb017a00042088037045a089c114822b017602f424e8fed200a3e9c16780df046112761168227043a15ac13088a70e821fa436b8e21055214f47d64245918e12741be82450b13168c05a82b0848b22c442088810d8228043bd86fd045a))) (q (q (ReplayFast.packedGroup 6 0x1c5437e87a522624774370914b0536015479887410dae0e8463788348a9f245c1ab8819126e2524911852a877b0d5c40c896887530ea41de889d128625ac258897503420d6494944b186fa06821dec3a912d606841ac919312850ea61de83a912ea22740d0835906fe250c1ab86b70a9e12c44b343a992ae0ef444e885d03420de449188f7128605bc1d4847312e6119c18f93a112c10ea642e889d040608c42d781a106b221fc18e83a91a561dec3d28de1240204a409388b68a57221448181a106b20dfc46d83570d6e368447584b18eea18d425a91f6877b14ac01481a106fa10941ee83770462147c42e895712a2248c2d28975128602fc3a185770ef6025c3b884b1077a259a472c0a12245235e359831f0cba484490648d3830e193c959843d06a5233e10a91750381231e81f903d088640e22aac23f23d61552065c0cb0061230e8b78fe4917f0844897429d8b5e0a721c9c10b063a04a492583928fff035c06a8057006a01ec03787ff014d22f625e929691770df40e448b79e3e00921c8c3910d951ed63da84a491630c7c99b92c0803b00748a245a1803a1682324c01d0c91061600e8184915b00744e048a9803a480a453c01d275d228e00e8af8911700749ab45b3803a16ca444c01d1c2121ee00e913e839700740e54865803a44a2397c01d0e5d210600e90cc90670074865413b803a04ea018c01d006114c600e8530905f21b4084888c905b0fbc1fa8ffc905712e432f481383e220ba3ecc6b316a11f0e107839a8e871adc40943a7840e0e9a38dc5ad12591c3e0288c8c8c7b0fa49df42a38426445a095c12b0545136635e84d88bff1b0c9bd443b8a7210ea2c4c2131cb90e1e1c390d08a4b0c5488444d986462592242c32118711046100912c88170c8487a4403897a35421a2c5d31bfd0cfe111874285db1aec94e42ab86b62b1a150c0cb00c50a4e102933c84bf0c8489d41a185260cfc12f884d10a206841a2885883430074118825f10ba16b419f8851109a0a4c0d082450a5e147c2958525042e1b1c26e8a9f1cd6104441c820b19be4e4212fc33f05da0a4c0d082450542083c12f89510806085c3638a9f12ce13ac0ba82ab08ce11cc4b0897309561f0a155c1a1048a097c19f8951080613741078231017e0e2443f840b0392025c14382ab26ca2aaa205c02d0036046a201c29312d60d1625b918484bf083c149825e867f06842c48244867b40d40368f0685e344c440342ab846202fc0d08245071208b411484dd249a4d145554293848a0a84116822b1faa08c41558293054208c4116822906b6210c47b820f0b5a228c9c4830f05e2233c44191810fee4e2c43242f1862e0c6443284730fed0a4e15082ed06b623c4421829311ed0bb6150822d045609147ea82310557212c49188d3041e16b44519389063e0c4445342a192862134149893d08e20a82149c21105250a86426822d045609147ea8917034200b41138229003621b41048259052624f410b86c709ba2a7c49b84eb02ea0a841438840854308c405f8245071208b4113822904560a3c92680970c562aac9a28330852708c42d680bf044e08ac73a91b50f9e161409f9343051d0746191920e8343068441f81d1046222742d6888d041e0a4a0e8c22d045609147ea81a1111622141ad888c83430684116822b048a3f54425885d109a35e43b982310d8220b42d6816f104e210c08681d1048300b400d811c83a31d8c1188389045a089c114822b1ebe33947b18f591e923e14745833d0a7201541a187da834308c40d08241040602fc122822d04563f541c4822903a2388c176892312c205bc27682a10db61dcc15542a1845a08a471182a112c10aae50083930d7a0c3c3e38972854304840948305065221fa149c8a3239107460d08241048a08b41158fd5005a006c0e885850526248c48a811d11ee0a840868f628527484c11841d18342074412282a905260aac4b3429385260682176c20304bd0aae15582030526245479488f685570914116822b1faa0a4c49142a98d8e4872149c2030482097e8e488a9046106861208203046202fc12281d10d8e08b41158fd5115a250c12f8097050e4dac26c867b249a18bc322893709d606844858293128e11cc43688db095e1c6a149c93709d608c42d683890d72434492d886d08ce24ca0d0c22d0452388c0d08883060e24cc4048947061e3cca12fc203048a08c4113822b051e16142d189291b3a028434086b905da251c441890a848308b411582451faa097c120891684bf0d7412f425d85963d5a0e8c25d111a0744116822b048a3f5448b825f86c2236a12ec1d1045a08ac1228fd504ba222c1ad888484bb08b411582451faa07441ae824186ce234a0e8c1d10c7a0904444890b0d860914118822704560ac448685a3051e025c6f88846848318f445b8345045a08ac1228fd50482222c12e89170462097c14886c3045a08ac1228fd5044e0ac448d85a3051e025c8f7884a84bf08b411582451faa08c48e282b104861dec48d81d7017e031406187150e1d0976116822b048a3f5411885ad12450906118822d045209047f782a104ba16b447b425d845a08a41208fef05420d1419e833b0462097c31e88b709d20e2412e8293053622c43a5874903c20bc434742938c7a22dc1228231017e0a4c2c285a3125220fc714885c8527) (ReplayFast.packedGroup 6 0x184c79f87e50dd601bc0a684471ba912a629185ea85174bd43cb41b98516147c0dc439187ea0aba13cc80f04f10a2e0dc828b19424bdc16b8df9088e37aa145c28b25ee06e469b84b3194109e601c82788517095c0dcc28b037236542408d3d03f21a9427984f70baa47ac11f830b0e6e0afc01383910952346c33b91550a3215041f08dc71bca37441f382ae87230a2c0dc8d950baa1a940fc91eb047e0c2c15e827d0d3e07cc88141b9851606e416682cb19422f2c68d41b9853e0894145869f03e6132406f852b1b8206e41a992f71bf2318c2e68037051247ac6318055025a120469e92f71bf20e94315916d19e64b7c0a285271c1601bc3718679072235da295c4c90a3e0a2c167852a8a3f120461d8d3c8993132428f85148a5709f468d451f89024b6c69e44c98516370436c8ce6897b25f41888980851747ac1458bcb05920b4c11f830f096a09f46cd44b5890234f435281f906161a7c0f985d5273e0af433b9102851747ac14592f70a2a0b5469b84b3888e3492145c30f0d4a07e411f830b061e120469e873725b60a2c68b82c51a3d12c625880450076312a258cced006e31a2254c4a9096233841688ce689630b5416b8dc08953346c66982d31a3d129e1898b9e89031204221844519da1b648f58bcb0469120697b8c0b07c6386c2248cfb0db2375463a847f851206748f5447d80a614b2219c2510aad0f162e48bd914a60c845b043c38976128c56543bd80ae322a1d4c4c70cbd0d0e190861e825f18040974293a51603bc39b832d023509164ad92d4848312f48c24231a54a4e5210ec6b30b224b0a02ec6ef1acd00b623d80390e461cac1de87248053388c19840238a3e14bc2f5852f0a3e17b402e82310b1e220c0d0837d1032008c0d08359096e08748c2882f12164c544364023805a008c014801b112621d443c91971235017620f805c846311bc02e8231083e253a118c46f12d621640d0835904620914120893d01422262122c2310b5a06841ac89710b22366449e421d844e08a41878258839f02fc45f40a38b2246da02ec1a106b20ea40518245200e4a141d4805d048a24bc0518211046216b48df8c6f039e376c8da823105260f0c1e283a3017e08741a191ad117e324c2f387c9006a015c29a85490f7a166c87e87e90c7201f42198482868708c41498211095211f423f8343255604fc3e7923a86870e8c1088231017e1afc27485ad03420d641c489a92476120429a87c9006a015c89887630fb6026c1a1829a85270f1410880bf0d7e16b48a593230e9644c43e886fd0fea46bc71c80d72586170401a85351e05073e12283a900ba24bc8df80a304621afc2d682930e961ff48a592c30b8214d40e783eb07de324a19fc4bf111d0a4e3e88e74848b213402e885f10a6028c11883a90b5a06841ac9185238a084c9c8877b0ee61de43d291310ff248e453c871b07d614d4258883f0952073e68686cd21d9017605181a106b20174949884c80bb0ea405182310b5a08440e791b5125e08c405f805d098222fc2d692750f9244c414d80550ec6084435f87d10312163427481a106b20e246ac83a1110e1f742a7816f0685017611885ad042222f405f86bf125e09148e78231017e16b410888bd048a1d2c14d914b0b0e163435f84e900ba1e9c37f80d701aa0154418829280bb08c405f85ad042222f4122874b0536452c2c3858d0d7e13a41c4821d237e31bc1d1808100ba0cfc14992ab19261bdc25386550fb648c42fe85fb116d0cfe10886bf09010a4e3b381a106b208c41c4821d006a026c6b386370dde1f7403e8342848b161c10887d10dfa1e9495680d701aa00d48df807b1fa1073e05181a106b24a12051c2450146068412081cf06fa225a120c1a106fa226a0e7c231039e02fc1d480a30b5a06841ac84b1111a1b046cc92bd14021dec3d291bf07de109444941cf81460ea40d0883f10a621640e7837d10bd073e42686b3046216b442181cf0ef61de43d287f92472444c1dd85850b22214426d80b50819073e0d08359045a08a41ca9299061e0c4441c9181108d028e11883a90b5a073c14988531096028c42f86b304810bce2fb832121b109060b78231018e13bc0d08359045a08a4385884d07321dec3b98de122624afc090829b0be20bcc1868846814705bc4138189046216b40d08359045a089c10e86530e162134421824123761b049098399021a14d43bd87730e2a1e94898819b265e48e49008a790ade152405190fd007e0a9c7a24293846202fc1d485ad03420d6411382290526194c19f91bb0d82366495e8a010a6a028404e877b0ee61bf489886e122960a6c02a8e210a9609643f487ef0fd60ef686b86eb06af1f8c12482e30abe36a4037433f83420a0c1428189005a008c014801b127a109425988788527073c0c4837f0341073e0c483a903420d640e7833f103214ac1de89490d8228043bd871505250cfe0d0837910bd073e0e78653031214aa0e7c3a90d660d5c1998189046216b40d0835907121c2c0e784c910a6215442684ef018e05c431a84b50cc20e64438858d0ef61dcc3b887a522621f6c89e920114f2153419f44c986ae062426488ab096a10944a644c98d660d5c19981a106b215dc49b888702e2132219fc5c7067d15de11880bf0d6616b40d08359043a366495e8a010b0e026404e877b0ee6)) (q (ReplayFast.packedGroup 6 0x24341f28f148dd33dec7e082cf2041141e28386e907de0fd47c548758a7248d485d43d98afa0f6224ac49510e9214607b80f310a20af248ec57d07bd246e2f68917a33a0a322bec5790af915462a88d4104e9054e0838152922b2ac49e3491386464cc22bfc5e303d515ee2bf857b0c4d244628b8c6a921f327c1fa8de2921b4314788490b8d0a486a3f2c38d0fc9122e245843e921305ec43d41a58a720692483c52718e11f4e3e982d705963db23e9d029059e3e121f6c7d321d634320f2c1e5120e3f5c1f68ef2920f0f941f48ef683cb3bd47e983f31fbd07060f281c09207131c98e482b8d6a20aa47dc31b1afd23ae10288ea8447082c11148f7841648fa36cc3210db123d629e8e208b631af45c8452b8b6214aa478c6bb22f510062008ca691db008c0184555847e155245ac203116916ee35985ba80b3088402c48eb89d63102111c5ad1ae901f6111807c91cf082c53d48db86f6316a220c38d088122fe1b191f8914708b445148ab89862b9215cc17f057122a67ad82cf1fe1227644e88a906d20dac553484197e6130c5ea483986124cac4204305907208a418248a996d20db4560489d95ca2fcc1b38b929137459c24f4899a65622a244bcb6324722baa449c31f062a2e72446cc0f16ea0c7c5ea44a7894e223451d8311148d223618b831d16990d561f3905a8573068415c8354911303dc09648879bc600441fa8c9e910b1b3c16880a891073afc1fa8ec886a70d4c4418b6906c22ed2441cccd06ce2d621a9cac1199a2ad215cc26705720d4a414c82916a90aae1558bb890f321e4769487f89722f6a43dc08f04d121c625b887090f342047e5923320e521d607a848090e312e425d8ad290db1ad449a91ae8a170da428543db81220f6a433c2050735217e35d932922f521763dc84a490b31a7433d43958d7a0e522aac0510aa9215624684e08727082c1c9409583da02544204381870201fa186c38d108200c409680f70619214e1e18c07095e2b321e1c4b7078510de21b811e90a30e2c096484d809207f2425c4a315bd050e17e8142908f392c1f790be9087410c78783f5207120fe07c83c49073183418448358c1a47d2310c6b90c4120c698b8a09021a286a417c28d0bd5209e34d85830c19208e32791388ee31dc413a4819864a458a409c0270199184614685eb0a2e1842407cc77057d200602690d30cf11ff692e84388fcb18340b647718d360d2418440fd81fa00c2253cb69094e296a2c7c58f17e11d9e2fc831522551d864db897b062e26ca3a0c20d13011cbe2a492508e1737ec07c4703864a37fa374d3611f31141e7738eef07ce3baa0dbc1b70a0e086a306c60d0c1614c22bec57d02d91b6608581528c5b3ee47df84491e8d189e313862d02d91ab610a81c08d4b056c0b0812c8d3f117433cc51d09c51986222906a8cab07bc0f381c48c3f06d40d6812c85730ae42984617906611fa2ecc66b0519175e14685308b9322b409645c781de00c22d2c5a512f604344bb45a58212042c4c9458f862a2e7a2bbc3190fed15c6048812c8adf061424d434b96ca28dc18b8b48868f0d1c1a5828e83f307e415f45518afa0f8224ac4951025060e0c1854f82fe00c22a6c1e7240914be1c68135025914ae1eb864b2782107228fc10b063a1b0c1b393268a2b131c8ac406180c2017c09644f7804e046a27ac1fd034e04b2279c8fd0ba611a42f544f1811e04b2006c00d10cd132600693aa896b00348ec44b3801a15c2258c00d25d512060068e1288ff00347f14441801a468206cc00d01b10ef60068df2874b00346854085801a0212192c00d0bad0a3600693a28513003485c4275801a4eb20fec00d1ac507e600685d881eb003407a41f3801a22220f5c00d10f506e6006872e800f0034003416d801a1ab2096c00d03f9003e2a887d6801b003c00681b9090234f40b68c4518d2482c1c883e3025905b600784b0825b393c642400f82da00360068325001a334c0068c51001e03fc13a8c8f074a34941f1847e801f00340078d2503f218ac006800f03f238141468cd2801f20040fc8ca1051203fc1de800f090234f42028440801f07ac6558e2d07c600e40dc84f109ea08e439587050de607cc0c480a7001e043c0a284770c2604b20f9c3e3090234f427884f3102a06e411c87270fda14f471091d71af615a47408e1483d703fc2408d3d09e207ac0f984f309c2138c1be81c0877b31a41de828904ea3112144c2890963120469e8c69080e0e9462583bd888e4bdc63a428983f20a2427884f50c5611da1d2c4811a7a13c42798c9c85130a241de81f9001a06e40a281630962145419282370e561bac03743259a4a0a3622392f71a6d09e639287e325dd07e60068d1b18be05b627884f502da11dc0a281b9051247ac13c823682db184c01c81b9025b0a2409692e0801b0a2412b8bcb051a12cc6e381eb03f2095c1468167179612cc26492f71c3600345e5814d077a00dc03786e321ae360417286e90e0608fc0dc84811a7a13c427980e1021e05b40c4853509ca19cc25a8dba82db03841d2814d001a0ef401b8221025a06e424084f100de1b8c37486ed21ae1b2c38187610fce36046c980c3021e0c942af82e7063205b430b882314b5132612b8bcb051a31a4259d2f70966111c63a44b3808a07ac0fc8167025a13c427a83bd08ee) (ReplayFast.packedGroup 6 0xc1423084230b4e1da43da864b07fe0792325c90d0b1f3efc157904a87ff0c542c7831f1a0a2e820f2c87913a6243416881e4837308fc02886290c4a12cc0dc86650aaa00720dcc4b30a8230f448a841f037107a6143802325be11a423786290c4a1014339854107fe40bc27384e1122237b4483864b09664c6c44d81e902ed23de2ce896c886f0c8c47b4181830210da1a6c5810699171e11685c685df0e14177489b8c92226a308c6930c211a7e0f6869e947f080c8a144f5809213d246bc36911ad212e4258ae4832f337c0cc81971dc5098603c8d67147e0982672c8ad038d3386101893099bf3dc481f81951e1d334e8708476816702cc0274ccd812a0c2207bc2bf057a03dc8ae4cb784aa388a655c329139517be53385ef026a11fa0f9c23f00a207ca650cca10fed316e5bc8b6106be2d5a5b6cb6d15d6316c5b447b58fee32dc56991990f6a084418c8caa996f1ed47198b6d041e26f2658c211136d1a5e25f8696827b092c09e82a0990b084498f438f871e3212655cae7129e2d3a653cc9121690ae615f82b9057907f602681fc99432be41918a1a993b2a8c1918a0a991f1a146b24c8da52a4ce232ac655016d322e35f8bf4990b4d748c183528f6b2d545b38b450f6a2d9224ac45d08b6125263bc38b0575222e7c782cf20650c36445830c98eb0abc16e4c718d0a460a501c9ab13fa27344fc8a0313ae281431f86b90b5a499230ec6bb0c39204e84d81fd10260472635c21709b649b2634c21718c7071c8ad887a98bf00ec0228e8498b7253c5b54c51809e228a625c0ab015e00c2620c66b10a7245c2f543c38786214a601d16520d92a860b18ba4805300a423b4a51883a109a414d14106b60da452842ab90522a8437c82aa90531be44148aa0977f16b43ee49eb977e483c8db8c0c819727ac0b640c98192032a5e0cb6115760d845d9417f9faa4abc0bf935e977f2f5c58a894f17a92db69078b8f17822bd25a8cf2d1dce111479545238c56148a556d3a71dc1148e2a085eb0ba60a14138928b0bd23f542d1825525be0a04143830f0a4611c40b184272166103c142828703920a047a78aad0fa62db47068723000a2efc5a882cf204e40942219022977f0d4c16b82cb096e3daa556c285050e07242c28aad18821f9683e8f83088e41b2291c5410bd6173c29185e90cd6167c14281a106621f941c6842303711f962a0928b050a068419887e508ed16862aa85a08fcb15047118d190ba6314c2d0859f0aa61f924cec8e9133906ae0d981ab025913de00b84f69753388c5c88d1893d715542da49d3977e300c60487b51751271e4e389d313da1ed44f54c458b66155a605cc0b096e128c5e94c41a6ba0d4c682920f0b5a2baa61cc645261930be15d84c9057a222420d919c8ea340c480b90930ea242325c6c4a309722e325d7cbaf16e6128c5ba4bcd985e0d8e1b1836906b62f325cec215173930d65178a4106be28c2617c94116d1176e96c85df0bb52ab661784b7097612e455285a3155930be55384c7098a2e4c2d18b748bb70d441a785db22dd302e9128bd49797275c4e689fd0f6a27e25e0c5ad236d214e42984ab098a2b7243fc4b710fd2ee60be849895cb2b942568adc975f12dc2558b8697232e442ef4b9d8392456c5334b91a5b242c23cac0a101a50b0e2d582c2804b1e540124b6d96da2e745c84b6d85ae2db25cec2cf055e408a5c8cf49055e3dfa5b6c2cb055e3d92428c851057d2d467ac916b1f010d36049834d04d12d261f483f5215506b611f8051036a06b403084b4946b1fdc51a832316c52be65758b210642287a25ac1b5035a12d2543ca87119d0e3e38e838f042226522aec0550a96157256fc87125e63042569c58f0fee2da418c8b4c959726f4563c9e3063e281255ac3f909cd2aae04586a487af0f5c2714a9f8432272a2c7c58f06220c7c5d7460d8c1a4792543c0af015629ee4199168948f12ec71944f1811613c251bc0b1015a20ca4e0c0ef074912f625e87608963116c25849b380420334444499d883204b24becdfb218125d61fe857d223525ce1f38ec292e326749c289949107220c73e482f8a8620ba04ac1f5012925a64b4896392e2258c52d497186420c745f8495f92be25be4b783f307ea41924b7cf1b07e23c5a4b6d29525b219024b5cbd5271e303a4b4c7f716d20c8c51d4963863e2a1a1aac96912c60fc41aa4969a09e41941f2905e92cf298c9008a2092cb07bc031455d8e8a157208bcc91022d226605780ab1131258e82583eb208d258604280b692bf413c82583f71e210c96192843892bb099c298495b8cd218440b649598cee139a4abc5ab198d125624a812c860f183418349538a6e14ec833495180760114744494f8b5a46d24a6c8890581122e09680f5091525269c4839b128f4d6c618484b907a12e44254943a70e2f6a4a0cb5906be2e4a49ec35b06d22f02411c82304da4f3a1b1cbb506c62fca49bd37f238d24d6915803092672e7c5f68be70f6a2ed2497c10d02162842424c84916c22a941b58b78909321245ed836d157521261b38848925b1f4c7e6492992523cb40cb8ee6925306640c98f8c8fcb19ac33287e4838307b40e04185830a127a492c2d71979209e351882691a3234423b4923858246741d2488981e62222490c0070235247e8608e4705aa141a486d0c51afa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x69c1be8ced004228b42f185e10c86148415c86c50cf6137c0d08e5909424a3c1a584b50af200340088583058a328c1fa8e068b074b8c64c44b5834212d442382d1084e391c2d9826b0b0512d60d0826f0b0610ce2d984268697129c3a08a490a021f243de913108660eec1a5443388662d549488b66886710cc9488b43062e28ba219cb4b062e28e21a5c7611492129c3a08a2d084e11a42d9834b0b06096c8a58ae90b2a2bca1b8c52910b24614519835b149d0a761b886670c8e1a741be8ced004228b42f181a103961784298829d016a10cc2ec429d834e00842538741145a17841b886470cce1a741be8ced0bc606840e5853114921afc3628e59084e0a74281846904a21f3c2ec813f012e446c20e80b910f613fc3b084a3110a271a1b8c021145a0df467685e30342072c2f085310d8a069c33d855509be0a7662284268527328457c831f063a28a2010c1a7004211dc870829309ae2342149c021034e11dc8af824d047e183c69890e1053e05044b48ced06fa06845cc85d50a6214cc14983330c8e23fc13288a311b619ec01980af03fe1abc9b681c901fe0a742308429083e140c1e282df8f9a12dc984429d99da12d41be81c901fe096c0d389690ca606241f0859d17460f8c21485030f9a1f243aa87b12262113415783ad0f161dbc14e82df06e20c7c18e9263052a28a214ecca1053a28d225ac40d107d0a4e01081a71a9611da010c37d0342178c010866710ca09343038899218e37da010c6c50c0e17842f18ced1cb20e341be81a10cf605b426f85b323e20a4c9cb88ff199a01a45418021096a09441474ccd85fe333405780ab107133360d08ccd051e01340e042938c0e22646fb87c7038248641494c63a382452a618c5d50bde2e925f2c98b14b628949438a8490f703549b3887e90f330c45f88a05250e2ce23a8cb6916aa13cc5b3859516c9186e35e861a8d333ef41f38fc28bb307241478c6304d2085427b45d78c8e3aea26ec4a90a86175a0d3c423034d0c964db810b13010c3633d84a90a8621920d3c46f08c61b1c21284710d32069c28484dd11b60c3411f80511cb20df445d8be5015e02ac1ed8325038a21ec68788530a8609542ec462da75221e47c683eb1f15176634c84dd249a069c3298839145a231c1aa862d0bb218b442d804305ae1d448238d55209d0c3634c84dd061a0df4926430d834e137418688bb04fe096267dcf6907ce3d9267cc4ed09d62ffa186c02308de11c40d3850909ba0cc41be88bb015e02ac0e281ef06191a660d384dd06fa0a1c0e4428988ba04b20f8cdfb08422fa20d3ccf9050e33e405581a7009211bc0f8837d0342142436384dd17ca1a6433d924d09520a34323886514ce150c41c828904b133e6237837d0342142436384dd1a0e071c0bc8ced0cf612a45cc88650a86490a676c37d037107c6315816306fa142426e81f1038e0124291924d02362e940758ce683e30df436381f102f2069c0bd852317ca2e641468cf32485339e9ce833099b700fc6a78bdc9993359c9228e2087b744d41ed81c2988316ac6204cb382e246c22bfc23f00a208a42bf4cb18f3e46fa64ec25b047e0a5263dc7cf03ba46f24adc95b0bd131de35985912541028e2d580a2988303041048323271630de8db877b0dfa1e9478e80d4977715ac1314b47a3721c6a555cbd514d20c745ba45738ae633246594859862e0c745a346958d2a2162069d0cf01a513260b682fb099122b601c8c7a8457044c088822b006222b45554bb189be07225d7c46108ed2e361f48ffe96f30e4c6144b4f9e76425c1f490a488bb11746ff4b498a960922572cbdb117e2eca55ad18516c10f2629e83c89407015475e4621a2fa188243dc1f10bd2214c33d85190c8e21ea4f5c07b27691986224866093a7412c42d8f78812302441ee496d87ea1eba254c5170951259632792b3156a127a07bc5d501ed1a6634c91a492870c4418f8bb08aef15dc5a7493d9d3e3a9a496c7d31f6a24b2247c48f07b524465a483ef211d211e4238e42921b24347978f4107e23cf2486c90d213a0fcc857490d87ee0fd484c490783e207bc444935e91373f9c7d082cf206d1d062c4874090ff162443f820913c5061624f89650309224e49e894290ff16243a08a5a90f30fc41f38f94908321fc420474184221d020fccc7703f11f9604180cc8f6b33e4507470f888a41222ecc2af1ee5173e27484ed09de30622d0c2850371167e33586650b3e150441a860d0baa16822a7c555049d03f645680fc89e732c45b444ad869e336c2a743ff993a1fda1c7c11103e509c61388b9309862dd2138c4b709722de20dcc523037100b629c802c83d30d945dd41e5986e4f1c3148625096506e61388287050207a40f281b904b208fc02885410b0a17a42f585a30cca31042e985cf0baa45442ec84230b4e105c24b83c30c960ffc3f2838f06a50ffe08c909b23ea1aa20dcc259004606e2182cb8d172612b45c341e583ca0a1c0f481c9218e150414082710b0a008c12c823f00a213cc0dc928b0bd217ac3df85a30b3e19ac6208ba30b9e1c3c18284610846302c5d785a70ed20ffc3da8893241e27ac1078a028f6b303c2518c0887ff243425b8ad283cb150414381e9039213cc863828104e216140118259047e01440dc928b0bd217ac7ea85a30b3e2e8c62085cf0bb2) (ReplayFast.packedGroup 6 0x1a7c7f0892505ae1cac382810f088e036c22e469fa11e221c7cb854308d611d422390a310ae4784629460fa11e0fc485381ad07c6221c7cb8c91088e117685185d308d6458a0d6c3e3211e0fc485388871f2e06b42828edb08ba256483c827f1fc2249439586eb008a042413d909e88bb22144438f971db609fc7f08505124a0b5c391800504361174315905d09170534505445d8a0a394476d847708a21a7c84f896108ba015c3079350835b423c1f890a7037e41e40da818907c6221c7cb80450a0a3b6c223845d2146174c245827f1fc22494391872b000a1c140d6847722c618ac06d905d029a043a0d6d0a71db607d4228909f00ae06b2245c2d705a63f84679905c835b0ecc886840f035a400222ece51088e428c2e9845d0915221e0dd8ca6910b0a0c83c46118d46184227ac57109e9060e0d0818290ff12bc659420d89720832010c30f004121160f18906907f21fc3a0c4f90e810cee1098c8485df0cec1774833a3562522258c4b110311a9e1fc899c8c231a9c308469f88c61a7a417c45b03ed209e4498c5a804b00948b5481d9de20abc78847f189a20ddc469420d841a48820aacc7b02a91e0e0d0821519c91dbe05f80a102de28fa3b6c201040608144c04197832e337c78b81931ef11cfe89882948de30844904887a8da31b4436086b718291b465eb86b317b51a6e03b8d8a81eb352424385271bce10fc6a680f48d33015401d853b1ade152c3c08b5f1cca00ac62b90d70b7208249998d808ac33a4c2b087fa8c7715ac03e460f881e0eca13cc057007222b485d881d246609e410487230d722e6c9db460d80ae35a496a45d9a632365c20e869b278516664148c3488bb174c22e4595863a26422c7c56b0cb220821abc7810f161e0c86b86ed06ad07ae926869503d515c613f85708b07375c7384571a5ba09ca2b2c0750bd112d63688d80855b18ec156924e890309343064433809a150c5d2847525150ed629a9160870f2ad45ba4373842a008c1bb92bb22f202bc419422994063fca018c229111200c449a894c806308a444482ff0ae200c20c1c18322b90d765e0835d15660d6c552435d86ba0d9c5ab4239812e096c147403f84721cac37987230d9a00fc2b4807b079a475c0538479246d0c2e0b0815b12c1025604a882706150dc61fa934a84f314e413c847a86df14e402b88ac85731e140e5c07921aa1bc43f692e7014e0d9471041c78e7e1db41b940a5923a009c240407599da0df40d0802100ea0f8c052895f2182135c333866d194a1da41478543110e06960b6800d1732072a052c0a500ea0f8c01081a7034a109c207827f038e0fc48318ec71f7e4d6482941c7a09a3afc8228dd31f7106960d3837d00ea0f8c01080ab015e0684333866d034a00448268ebf038e11dc5cc84510276411430f854900ae0edc3cb872d084e11ec20d84dd1f7106960d3807507c633b4010837d09ae199c0dd81a50cda02ac05780a503420f9c6e7905d1d86071c23b8b9908a204ec828861f0a92015c1db87970e5a109c23d841b09ba1a620e3c5e30bc210cc00641a5812e38fc88d85951731029603a802119da02946f1904f07c60df44b790c109ae199c3368ca50ed20a3c006882e814b33b40108ec920ce01d41f181a704fe3f0c23d8723000a109c2078d8520ad01d60108ced00ea413c05281c70e5a09fc0d241c78f16360c13f8fc2814b33b40108075209e3c6c0208189014a1e2c37a872d1102403413581a582923f0a052c02119da01d48278953075901d60108075014a3c44826853506fa194c0c481c70b3638842cc85110ad240242dc9047194a09ac0e48fb91d7e411407f81a508f6034491980570e4622b40028b9b076d071e78881890fde1fc4379872d038e40246b380351d7d071e1358bdd1f7102960108075209a194c29a827f04de3ee48048ebf1c42440423d4075804201d413f8653055e09bc7d288451d2d01d60108ced12a6194c0c480751e32010415c905d1992402c65281c70f021e2c3c38785000a1bd43e287ed014e02942cd80090a2215941b8906306fa194c0c484792242132c3579271076a41520e3c041075901d60108ced12a60df432981c7051e01d473e88451e0101d632980411042194c0c485110ad615942b38eab1ade362c3c58785001201d403b86f50fda02942cc80d10b7235bc3c090d71ae6094462b802b1fd60e1c6c041c7804233b44a986530312071c2cd87ef0f1235bc1b782b91cf90dbe0e3836f00420df40e48583258a12d41b8844320b1160e3298ba3259e00cc41041c78aca15a4288802119da254c1be865303120dbc0e484b50886160c1b88479174605f489088fd259e071c3578451006601340ff83ad0f021e2c3c38785000a1bd439687c50fda132c2cc923b0f9e04fc2c78f1325aa39f22c7cd8b014a002405d80d724e20ee423d8fba8b074784962905886df00846768953194a3c541b7872b04d62f747de436f80820084676895306dd12d6010837d0392416c1b88ba3259e01342c743719bf60d2e20f8be8857301ec0c89245245d0a7688d828e8043008451686c5034e129c676837d0bc6178414e85210c8619ec15c84a109be4a3c1b8802106fa28b42f085e3053a148432182b9251e1b14676867b09be128472c81a703420d2c25a85790b06025c0dd859584fe01fc0064583853a)) (q (ReplayFast.packedGroup 6 0x19cc2028914926b24d470744cb89d613a40cc8659099524d671283b1000a1f843cb872d0dda152407f84ef03a61a0463380350b4238ac29a847b1a46094413d855f1aae4ccc012479b876205cc63f4245848a32a23c8c6530bd109166578c43007605cc3cb86ed220a331449a83e30b42332c1f88cbf195e310c0b987930daa141429d879b19121e4465c824508ee346439b8c9b0b9b17340748434848b13b43098244926b33142d08ccb0a7632bc1d880050f021fec621479b8f3632fc2248ca88f3732a422380451972331429b879107c610141fc8ccb196a4ef41e347918a0a174c65783b10f221e6c0f28ccb078e32d46e4848703ee009c270845b0cda1daa491c0b702b2057c042492198f20fc464140039892342467b817307ce000a48ec4eb09da13a46008c2b09a6309248dc2571a45245e4838911a1fe0ec2487c041120f14ec699417389de13b40b943c787ce0f1a47bc4ef179e13a42118bd491b73ee41fa8fc291a33afc1578e969133110c7ce488984ae0a3a239c47310b1221633f933b18dd219e10789d490b3069c2f4403f932a00fc4db48538a822d4a1ecc16d0c8a0f62321c6430cd2490a0ddd24d0aae06ea426c47b1f490296083819c8023004405241bb802206ea07ac01101e900c6008803083d700440f5430b80220c2a278c01109e1137600884dc909700444ad41a580220692264c011099108ae008822a907b00444294819802221320fec01103f9125600884948197004406541ab802206aa409c01110251ed60088c2e8963004425846a780221a9a3b8c01112e9187e008861e8edb004440c476b802224723a9c011111115ee008857a8afb00442be43d980220f623a7c011122d1a9600886a48c4f0044313406180220182006c0110019036600880d8877b00441de43a580220e92042c01101090a36008828c868b00441a240078022001a0b6c01102d904b6008812c8e070044381428980220a22394c83d10951c4e02b802a8e0b0b1c16a8f6c8e030b547c74181804e2e642f5818107c11bae0088923004e26ca369c01109e209a234fc01721e5183e00887711381177e10785ab018230dc33f45c9802236b406689208b2f080c10289da8b0728cc1888a448ae721642944571802208542e4456d831204244978a328a7b006415a8838896b004448d44b3956e2baa1e4c163259d0e3686d8b9d174906767bf8e8b1f0a16847c383c91dca0fd41c6819d1e910f261c6827f1e910e367c285a11f0e11ec5ca8f80833b095c1288f71033a3d621c5c2d1058a0b4c7a2438194820dac505433587122efa172c54b09690796008867303c909ce2b68cfe839b026436540a780f2183203fc76d26fa1ed2028c5f90c3900fe1b089d08023014401f8011050a3202008c051014e313403f8391002101fe03f80a784fa00fa028c03f04fa01fc0088cef007e029c13980510a9601541c68285039a350c1fa8c571b5200aa0e6c051005b152c02a802c814f025c028805500760e7c69f81cd01a209b41428bdd1b12395473887230e561c9c03c90f724a61bcc3f680a7020a12ca0e6c09704da0a146c48e55039900fe2d08011073e014411082e51c0639c463e853b0076015401f827f04d64b2c6618e551b1236cc03c92b7039606240c986d31a02036c026811c807f0044738853b0b06380c1c5807f1a7e025c1fa828f07924bc432c8e511cce336c282836d007d0b960088051047e0b9412c801105ca01fc04b838b051e4bc42b992dd0a6e0cd46b782af0f1634746678d2d0dea01ec7924335989a3184623857118d90b96965825704d609fc028838b071a0cd46518c99192a0b9464f433584d609fc29b83810b2e0cd429e8c5c866b01441c5838d033a31546308c5905cb0b1419a82e51685165e0288c81033a378a1c0c38b071a243c1fa8e071b1a36dc1c082c5066a2d0a2b8c19319b50e0602887291b6d01fe1c0857100fd14f61fa804100a235bc0ce878504ae36f40e58d708a63037c08744b387ea165c6b592e71102388426386b312721c4c88e43eb8d82219a1e7c76b0e010f0604c806500250d2e35f927e85670d2c20640a5890e0fe43b480a4801f0e84007427783aa1f2c3888b8a837f16b414d41bd880e14140df8958837714c443284b30cf506b62ea8e26820303bc86d811b14ce06f447b80c90bdd021e0d683e707de3cbc039c1ad07ce177c1f58073003200cc0248f8f03763b6429e821f0ad2437c391872b21ee1d3c38283c12066037c13b8101021e0624137901901021d4c043906e820314140804277a0660ccc159914f0b9a406484a915704ee4f3a1e0c0730066177c29e81ad07ce00640248f8f0376437c39190f715060ccc8a7826f203101ce0d683e707d6177c1f18073110e3e3c0ddc2d70c1d01ce0dd85df0a7a06b41f38ed90072437c39183e3035a0fac3668505016e01cc1e741bb8bbe14f40d683e71db200e486f872b0e0a1c8c87b83eb043e15a40c481bb037e3e3c837826f203202043a98bbb20660ccc2828101021e036c5414101800a0e8c0a2814d02024134315847708a2422402b86cb07820eca1e7c56909c611e43e083ce8c1f0a0c83743eb835a0f9c1f590988bbf06b41f783e71fb209fc797445d89ae177a0d6c1ad1e6a161448841ad835a051484783e307e2429c4438f97008a183c0c481bf20f2) (ReplayFast.packedGroup 6 0x91448d8041071a25342238e4883b706540cf84d307c604dc053891b0d0e13bc0ed81d30d0213a420f89491846227c90581e88753029c48d824519ee342429d863c83d313a427785cf08d611a45398c530212150c668419f8d16074c0ef868109da13a40cf8c0108d611a45348c0f1e9a2dd20cfc24512360fd40ca80a708c21684243819e832b04dc05382451236010434684e903d216844ba8acd181a23dc1d489070f0e1f140ca8cfd19e2132c1d94195848a1a340ca81931c760ece48b91ba8753029c20e824483d304dc053824509de13a40f483d107f62b5c60f89f517be0ea41d9841d9a12065473743b389de13a4611813715ae0f8c053824512360104343890710421e2c2b5872d0eca2f1495983790bb62cb46fe826b250e064c0cc87391ea10ea627784e9026e2b5c34386811b420dac3ba87f3075107a609b86870d0213a420685c30b0a168c84881e9076630cc5f7849d0cb90ece34691ed0d1a1a1c34084e917e6451c32e41e98d1a13a44cd8ae11b322b0209bc137083e07a21c6c0a7048a246c020894d19ed07a6053868b09d6074c27684e903d207241ac838d12ea301c60092ff11ee11a4607896b190d0e3605381e9050a07220f4c5a1026e029c48d824509d613b427481e9184a301c1fa84611a12105c27086670cda05b422d93c883d312840c4891b048a1a3434384e909ae07a42308c0d18220e3472b85bb0a6e18f21c6c2451236010427784ed0a76241c31e87811b16258471841e98312029c122891b008213bc276848703d214ec1fa89070f0200146c58009076633c42238e3483d3029c0cfd3c91a1104de21384e909de13ac60e80a7026e0fe45ef92ff14e607241ac81df0d02067c4738b7a833f13a427784eb183a029c97f8a7302162dea09bc4eb09d213bc60e817d23c204dc26a819f093104de27484ef123609145fe83e907ea12340f28e56814f029c2308136833f33a42064137826e07a4053819f23c2174c8b3846b0231067e09b85d322ce11a42f4413783d204dc05380ff09de13a41c6819f17fa123c2e88667093e07bc98c841c8ba303fc053813703d2067c274848f09de2ff41c685d909cd123e8fe84e9177a1a1c0ed81d30d0239845dc8c1112b22b320cfc0a703d2067c7308497081a174436e419f83d2029c8fe84d5129207a426984a1026e03fc34381db03a61a04274848f033e1c4438a8775102e197c61991cb17e5123e0f484d509a604dc2749090871b47f434381db03a61a0427684e918022f1c247891d09aa0e32247d1fd09d213b45e3868703b6074c3408e61177230ac1c6c95915b507a627584e9026e13bc60e80a7083e1184603413789de13ac276838d03d204dc2338c16826f0e3409b85d308ce459a09bc0a7071a07a407f813708ce123a09bd1fd08e63984233813683d31814210838d08e6029c3c7850508ce23f473080ff0d0e076c0e9868109da23f49e98c0523fa07a438b478f814e1414246460588420e34239824508ce24d2246c91b048a0fa41f98e4c871b109405384ef09d613b4211846117f20e345fd4461923609141f483f50b42395a1c6c11923c211942f441378d0e13bc0ed81d30d0213b456a8c1b12b22f0a053c0a7026e0dee2388118826f029c0d3810188de17a2074c4ef03a61a04274846b08d229cc9998c20814f040405385a112ea26cc0744101814e16844ba80e9020213ac2748417083204dc1bd92c51a322eb21bdc0e901fe1a2c0e981df0d0213a41e88ba71a3243842488493001a1a941878c0f0f1e29a209bc419082e029c2d08975026e4b14248849307a203fc0e9868109d200343528c0f266629a209bc0a70b4225d407480ff03a61a04274837b07a204dc2308605181e4ccc2358a68826f029c2d0897509d203fc07481d30d0204dc534933308d2303a1bdc0a70b4225d427584e9083e301a074c4eb09da13a42e78c0107a23092053c50507f237740538419082e0e3407f86a506f60794074437b89d6074c34084e9180e29a45d3848d2666003460740e999ae040448d837b0489029e66b83f90202091448d8041073e13bc27684e90b3a14144aa8bfd07ea16847228e631b72363c7398c8301d2029a2bac6730aea214a4acc3650e2d0e3666b838d1a32123e12284ef09d613b460b85cf09a225621c6ccd71a320fe4080891b048a13b42748423180216841bdc3f51c8a398c6dc81ad8b9a1eac877879a8203091427584ed09d208b439b85d514ee0dec1fc8cd70202005c70e81ad082e108c68c8c01184a27e40508adb09ae00342f441ad891e0f742ce8519035a48a21bdc73714ee0dec00b838d0baa459c4ce89b38d1613bc0e981df0d0213a4234846b08c630845398f4d16f5267639b85d514ee0dec00b838d22ce03fc0ef868109d2107c211846b08d216844b4897514d209cc47b4975923609141fa83f31cdd0e3627584ed09d24acc4ba842313390dee53b85d521b60e345d2837b261d267668c8c2492eb13bc27584ed09d20f8460e8c1708ca2e624b7cc3121b5258600493ba922f091448d8041122d256e05089fc926b13ac2768ad919f202844fb491b926a33ac7078c670f3638943cb86ed0e5a330423d891b1b89256627784ed084a108c56a8bf9014227ca4a9c4d102fa085c0e1494da7723ea466a494989de13a4212841f15ad24d649a82449273))) (q (q (ReplayFast.packedGroup 6 0x12c27b42df99f63dba08bc0491246045a01cc039248d0456057804e81df012407781f302290b7607a8017003e009c2788183150508b608383670339069601382b504d106067c68f9107ee3b9a07ac27d0cea17541bc82c100be0604337866901ea0a243a981a5027613241808258834b106c37540f58cea17541bc82c101ea009c33b932114ee0a0c02f81810cde19a41ac822d065211d416e8a9f034a0f0c07c8387111a4a1455d8bb323a62f6216ec181065219d433b837901ea4c848588a7700be060454f83c313a50a26284821a83d31a9402741a587be1da428c81a481eb03d40c0c379259103d620f82830cee10341bc86770cde1754160932101e904e650c8a0f063e282a07ac02707c2154428c818080bf0df407a807501ea017c0f085d5057a0bec16090b1034e04e45d740f58baa017c15e8a77065207a202fc8ff02f6017c07a83290e6e0bba07ac35703c2017c19882b50baa10fc8f083bb01ea0bec88886af0c8e117421481a7061e23fc12d829f04de22ec07f828907c6361c41f82dd241e140c3e687c90eaa1ec43cf889718ea113216ec83f17ca21e416e9399066a2f7a16ecb37165a2c744d585ab0182104c99d883285131abc214883f04b60a2416f8be510f20b7459b8b1d135605444198d6d03ba1ddc34488670f6246dc1fb844a85bb20fc19a8bef16d2278c8a580bf0e8e1d2c89887550f621bf43fa82dd089a21ec1c892c2866b20cc1398d6d0ee6077434491d085bf0b7c28142898512276c5ea8bd712562c54493833486af017c0f0833105f60be40d38bae866b2f6437d865a8513483c59289ef250e303202fc17b11fe0a242a180750baa0bbc2f781130116171c02f825885df09bc356428ba19e39d2144c1e12515091605f86f0846f17ac0f0cced06fa038636280e10bae137c32381a1034e078411b40e181c208de23a807483d30684543807481c3095412b832f0342069c070828f0af609a427b81c9176207a2070c1a1034e02d407081e98cce078631388a7084d03862f085e301c1000e001833483bf000c17741db800643e20e9c00318c9070e0018c96837b000c95f41b5800607820d6c0030db5067e0018718832b000c34741738006206a0afc0030fb9056600187da827719bc334816c81eb117487290b081d309fc85e40a9815218b416b86ce81c31b141be80230d2a06ea05bc5c71071029e10a91750385022602a854b06ad012e0ac815f09e9000e0018e0f0006029c05b804b19e2012409b8e3b07920382025c003088e38d402584491c75012e00185d3016e18ac0448d29014e101c2f280f51c8a012c71840b78112000c6948e41014e372c0748e3b026e101c6788447087638d439181e501ea1b3405b40e9800603a42248cf081d3000c0748dcb011234a4078813b24160fc42d08e44827702240018d29014e0b448838dee81d3000c070c4431c6902de71883c71c89022613f80a680970f9c1e387991b05000e001804b18e6000c0258e19014e09fc69a80470a7e0a2c0b9404b814e012c63381730f2e1cb40448e2b04fe4bb46914089850e029a025c0890096174c05385eb0c56377c3cd8c7f0f2e00ec376827b198205146818049259d022602585d30a6e15241d880050fc2369c2f5407387fa03d2025c5330a86012c3cd80050f02360c3fd8c4e8097012c1f18541014e39cc03983f101ea39a2025c3e30a86150428c85d3014e0ec43cb872d016e35140708e570112446c892804b0926106422482891a1206bc87440e1814e0f9473781bd026e38244928d08816f0ec43cb872d0a86029c1f383f10096393469781bd026e37d44928cf680970ec400287e10f2e1cb4376854907c6150c2a080a70d16074c0ef868101ea34ec0238921046e3cfc7a6827a8007000c05384e9009633ac07084451c3e14140de8de9035a367c2ea80e9027602dc63387970f2600dc39686d5086a143c86f8d2319e637140a68a3a8277000c0258ceb014e111470f81bd1bd206b46cf85d501d2141407084ef09da04ec69181950086437c39180050f5210d42898c6700ae0ee20cac5391c4904ee2ea84ed09d2150c2f5846d170503a616b82d31a4633cc6e2404b800610a40538137009617343d590ef016f05cc633404b814e012407f84eb09da13a46cf873701de29dc86d8d1900964acc2398c248097029c5098cea8007110c2238429035a029c0ca81730f2e00143968781033e35bc1f181db19ba33f41168003009611ec66840038a0a05cc00287811ade14dc05384ef09d202dc68c8003036a04ec0748baa836b13ac0e9868109d22eb4235846914fe4ccc61640038a0a05cc00287811ade0f8c29b80a709ce19cc6568002827714ac0da85d90d4e022409d40b78a0a0f8c05384eb09da13a461281e5185234240018591011230ac5d180b683b7029c27784eb09da01244438daf045a1cdc0778a7712de346495980c9182d067e0538d03026e39a20cac0a7189231e409bc407110d029e09b85051236029c22484471cb6174c71d8e69032a25d41d885410f2e1bb463c8cc11a2a3762053c0a71236091467e83f319e2340c0cac91b0a6e09140208911075904de27584e9026e065456e84ef183a091420f895b180d06560ca819f080a0fe41d481db032a067c26984ed09d2042408685e9170611b451d41db83b606540cf83f907c6) (ReplayFast.packedGroup 6 0x113427786c1017e136c37081f502960d646e6820f070606241f180ff0b420ec47f482590e8e1d2c11f87b1036a1cc403b86591b16113a0fac3590b3207d45448369147513be05f86c1140208343b9444d889a119e2128a24889b0c742128af481cf035c00c811301ce10944c540e780320c7421289bc81af006406b842513c5035e11d80490032044c133805b03120f8c18780ff0b4210947f4883f163a296c49d893f04b20e2405f823f09b606fc43d80d70e8e1d2c0a580650f6206d403b8d8b08ce039c22644db8dee08368988235037d016e010830f00b6297458f8b6b17ee08342378bee841b279405f88bf041a2edc3e4837709b5016e010830f00b60c745cb8af7137e02fc2378b8f252608341ac87c909b744c41d8c2fb193a096202dc98d151a28f402d86b706d228043bd87d108de4a2454242b1a2ee244c51e831f1515099e0898205804217a20fac21709b6456a02dc20f0412297200dc01b00b5055e0ab928d16061fda0abcafd15d60c54590405b97422dac18a8bf48037250c2bb4019803211c41584019803607d41e2801b040a0ec4187823b04b207d40248019022604d402d90c909e2139c339828f02ae099c41183010cda13bc06544f180b6006c10281f50a1e055e089835d02ad016e0fa801b00b62234102830f02260f0c271833b0476096411f80490b420bec12d8dfb0bd21a5427e8a510f9202e439f405b96522c5418f8aec803708141588113003613c4271805a89e30c3c0fa83b1040a0ac400d85e9047609642d0850d09e213bc287c46b11a513c6024823b002e2e6492144ef90460c0423593cd0cda105c888405b809208ec2d0870b05f5006e1d882b1040a0c3c0fa85e9009208ec00d859f051e0aa46fd805a85630ac40108118879337ec1474205840a0ac60fa85e8840b0d640fa837906fa0464238815781fe0f241588157098a143c560415781fe13bc10284f10ef61c542878157232202844eb450f95c60c7c55344f1873247244a344ef976a2b0458e876f13c50ac61e4833b096e0ac48c28ac515262b0c4ca935b129e25b464942b1856212dc277816f231a322c8c444ef93a22c144478bb68793090c44683c90976461444643c997b246cc5d943b1861e08ec12c8015049e12a40fac30f03ea0ec400a823b04b2093c30185210d52012400b86c5079204ec2a7864724850ec600a81f5061e08ec12c8c3d049d07d623781f4871b09b4634424d8b221acc35041f58c0e0c3c314823b04b2093411f80490036006400b801508ea16842348e2f076215fc13a862f093e07d41c6911109c21dac07c438d809208ec00b924306b20e34276928515ea0c7451244ed960a2c8c57588bf16390e3641f838d0e9644c43e887730fea13b442084fd17e608745f744eda50a4724276438d907e0e3494284ed037e16b405f93910b22281a276ca8516f22e3a1c6c841071a499c4f1936317dd0e364f4936317ed07d63688475107e181c1878aab09da140c3e4913103ea29443b59111104e4a14420838c83eb02e40fa829500d2183c12d82fa876311d441f84270b4e1a744538417076203e455586d10a061f2489884ed100e276c4c1831d137113b65768b15063a2882102c2050426083c2c48113133513ae26288aa89d314a42b985828997286418e8ac489934d44409403b8076338c8738e9a893f04640f08ab0893b174c3fe449b848604642b6819c892704a40a8443f887e1f5a247c59d0b021a9a246c6290cda314a243c19d20360b541648fac8903175407a85ec88cf00d429686cb028a1bbc613423781e2174c11b43c98cca0f22230cfbf058a3eca22ec11919b20ae2222c33b0e3a2b0221fc5f30c621ac40ac8e368877274c42d870e886b294c53589830d22298a20ec04718bd010e02280431dfd104e4af913506a90fee08c819c87cb26dc5b58aeb13522da20e6c03d020a07321a4c16d06920e92041c0830ca90f863dc815e8757088488542b99ee625441d582b91e8d0eae1f28ee307563ddc1f482ae87570eac7be857507c10f961d582871ef90eae4a883ab0f161cb41f28f7b1c1a3d1a1f2c3e504fe3b8a1f2c3e507223d1a1f2c04105710f861f08ee31ee6010415c8f7907c23b8c7b983f31ee60abc7a343e19ee63de41438f7d07e209fc141826f1e8e3dc47ae80470b1d0f26335816c878f008c28b852109010ae6140827d04fe09ac7be8f711dc63d7429d83ab07ea0ae21d5c53b075a3dcc1d583f51dc63dd47448f7b04fe09e47a3403b808200ec0238e78832f065c12143b986422f8a1d8c5051b450e365558387230a2b921abc12924d50cd62528b668623199c336816c8403080419092c684872aec1888ac9066a090c9d08996866b2aec1ab8242865b096c14a43118486118c5668abb066a07445084243848628441d88abb071a483a121cacf07622b444488895132e0c441968abb047e2a542d680bf04860d641ae83b38df639d2188cabb155e0ecc1888aa487672b3c1d882a3132d0ec6566846f15a10ea62c6858725c90e3618e8aa4866b0cd455d83570d7a265c107839b0ef61f4423392a915990d5e18f8aa4866b11b456841e9809e07a408c42fb8b420a3a11bc04d0a864e7c11b811c85df0fd429d872b0e4e1bcc3f68881098e388208fc49b023e30f432440d381a6196a13ac2750c4e153c12c404b8106)) (q (ReplayFast.packedGroup 6 0x16b435c85c0800f04640b08006871f0de49204375914e04ea0fac1f5100d029608c80a486c712fc93f433d816a22ea16fc11921c60ae2113c06322d1071e0d3925482db12c42488cba814b0db4052410f80c6233a070c1190b4a0ae206dc591038e2eea005c72d197a0114383810f01b6002c22384490dda0384022806f1d4a3a8c75085371b9238bc2288e9d0a920edc00287811c7a0f8c0f2893c81c31bb438380450a621124087800b01b6111c113854300de05b416f85d5090217ac1df80e1141505b675b8eb90ba638bc8ab848d091211a422d846302da314c2d984d3084d0b7e2a19154856f02fc26d8dcc84eb0dac2774239a26208e414c415f88e6057a134c5ab0d7e49c20e2c527056e09a20d7c46b087905e613a83be82ef12ec2638b9281bf21c42758ade8163018c10a81c4815b083c46b8685236d02ae40392170531027e33384e48107018c5434033813e09bc01981ef010623fc239809f00c6085405a8377038a4b64270408388e6018c0198b69042a32ac5cf847517e2027c5da880d17e602d4057837d0106128426b846b126500ce239821500c632ac5cf8475013e008c2358be715a602ac05680b1146e185c096803302fa1d6c42e8bec8157018c235821508e632ac04f8023015e02ac30b8a7b077a05f46058932813f11cc04f931106fa2fca053c063014d027e2398b6900c61ab40be821502ee072423989e3031205140bc81af0ca6137c5ea809f0ce6455c21a81e1173223a406f82df067a01b42238b4e835f018c356817d0392128410a8177233e11cc2f4846d12662a0c8cd417980c61ab410a847302fa05dc8cf817906c6455c790417982f205f40bb81c909be2f548ab81c909be19cc21a81e1035e2e641ef41af9e42141c1668f0d067a0f9c7844111a6ea0442025c375035e018c024862b08ee012c03184230b910dd60248aa108d2118c0318255005108ae8378ff5005a3b2a089c523051d037e283884701be0b3408783cf06e9018e0b1806282232dac1af8b5a80c711d403140e9863e483a064c3f50d31018e2f4806304b20e3c10a837d05f608ac0308b991211018e0ad811304a209fc064837d047a20f433680e900c61e0a064c1110226008c06482a10ae109d628d827488c3127c5cc444d87f2123a007c221001d038667680e0886b33b402f4039808e00e21f5c0270a790f1e19483c68763198460143a1a52a05ec2ee834e806300c4428430d844e0c321b0c3a10c190d3611384dc8693061c4b2430b834212b216dc4950e050ace024830a83f307e4180834884ef09dc7cf8f8f08863e6a13bc999089242b213ac5270baa20d2133c21d0fb21fd404b9131243e0a3a106c5910986242c9c841f58a6a0b920a7c4bb234e09dc27e407780ee29bc529814f03ea260c03b8a6f14a61cec53441f580ee29bc0af824314a636843ba87f30ef61e9437e836b274a260c0fa8a6b0d6621cc43b842314c610d42d5875d216e31bc8dd809d0b1a09ec2a486e50c66197a0fac07714de057c263824282bf294c4c1818914d601dc53786b3041e288405f8a3306d228043bd86fd0f4a108c53189670ffe46fa0a7c3691465016e121811900b501de529807700ea260c535824314660d9c8e58773226228842d68807047e096413e849a80ef01dc198898300ee29b45298a6b061e053c0d3824307d61dcc89887770eaa28cc1b3856d005e0b6c532829f1c46495c510414f94a60c3c9078a6880ef07841218a33023215b403b819d06ce294a03bc07706f2293a03bc46f03c229ac53486bf048605bc519856d06c2462a02dc56d057100ce9aa8b68802b044c01080770066057c0a7801500b60c744cf414f95f60c74591405b81fe0064089802104760124133805b00ee00cc0af86bf20d21f343d887cb0fe61f543be814f0e8212e40fa886d0476099c0198113004201dc0af8015063a012400c805b0d7e41a43ea877d0e862ba407f87cd0f621f2c3f9814f06b212e42c2828f089610a4024820d25660aca106c4d515e610ac2348af0802b08ec02480190226099c02d80770e8200cc010815f01fe1afc83487cd0f621f2c3f987d50efa053c0fa84b906b213e418784ed15d60b44189937315fa21b42c2828f0c0e10a45758017002a012410684d5163610ac94d8b18841b4acc2068461104a0d34314827483eb1a1432b91b4829f471459184b922a620ac2258b1b0c5e053a0afca1f143628ac073c369252500ce11d80490032044c133805b00ee1afc010830f01fe039c01980d70e82057c949898082bf4a4c83484b90f9a499c3d8862f0c6a112c4f0814f885213546a340e7861e039c0a785951385053e18780d681cf27a406bc0bf01cd00ce11d80490032044c133805b0b5a01dc35f87410c260f8c07f803303ba02fc06280d706d2260483484b90f9a34143d787092696053a06bc5ad07121afc4bd906909721f343e891151a0a1c2432b814f02be1ebc2a38c56806708ec18780490226099c02d80770d7e0d6401980d701cf39d410687c881af039c4c0403384760c3c02480190226099c02d80770d7e136c1ac874103120f8c019836901ae25ec073c3b1238241a206bc35f270639d44a787c9013648b203bc23b00920064089826700b6008418780d701ce113427781f5063a10945c980d704760c3c02480190226099c02d80e70042) (ReplayFast.packedGroup 6 0x152462b83e3122a1da4316407b88ea046423786130a86178c0e681bb08ea04642f1846f0c5215040e682ab0a32189439480df239a193c065807a839b16942448cd9106217fc3e79285241e04fc16986e1029a0e020ddcf931d223e7c9198f5080f718ac03d809f8a86096203dc6250c5218ac20f874f096a00dc09d81ba806f1a7425a92cd04b1004631281e108ea04642f1862b0ca610941f1861309421014188840707f2169c128807f04d6004411d8095094e292488a91b50a6a00dc2cd8e210a2215a43d68c571d5d00de3f787eb0f121f8c2af8549090e00dc1d6400d88ea0784212821b023218ac23486c5083e00e403d800d013e10142038259272e0a3a04fc5a10cf501ee2f181e10c26191404f8c3900f6151413b82cd039909de32386c50dd507367a792e104ed067e1c480bf033d0606270911b039a138a036c89b057e00f403683f5059e060215fcf0b1dda0b3c77b4239841e266a021c5ad047100e620e80390085017e12a828300be0d4421a8c910baa0afc137828317510d46323826f06a1017e02f8c91150632dc23592d680bf078402f846b0661017e2d0805f196d07360f08b988047008c0e6437180460dd20e2c023038903f601180fc860f008c1ef4179804605e208fc023023d0bd60118c4a8377008c0dd40838046020a0f5c0230ae1079601181ea812b008c04a4185804606120d0c023060d0646011856e803b008c00e411b8046229a03dc02310c9011e51a831d0771004622e8e330a25001e765800703ca095c74c40078236068428281e51d32002c29b80471cfe001c0ce84471da2150c2468cf50ba6004476b88471c7a3b3c03d8190800f14140f28e99008e39fc02690d3023a03b400382f51d9e19e403d84051dae243c1f4819085eb0fe420c84268343079474c8ed30892110c0ce82371da1046e0f28e9905ea067402681a1039a020c2f4939f046e13dc6d6811b0c520a3476880eb08863b4c0d5841b01990bd60d081cd03ca3a642238ed10ba64e7a143c07b19aa06240c84011905e00420c8c5690f021e1436687ed079a064423c8814844b436c0318ba483cb07941f182ae83cb011c73f81e507e63b4a0f2c0471cfe07941c88ed6808f0a1c76b826f1d5a15ac13f8e9906e23b2c1cf819d044a3b4c02383e71d9e01cc17a4047808e1e444104225844a0e7e76582871dae09fc74c81371da60fc4157437186e209fc74c43718c26002c765804710ea152476642f5888e3b42112c19d08923b2a110c3e306220f6407c41cd810601d20aac15520ed045e14f937681a344dc9104087886a4a3a035c1270bfa05642e582f48097161c21f404590aa0032007c06322e1002e005800f012e0112005c00b09bd01162d08526801f3c8c0059041001e0ff4022819d009601cc1d1906e809742040059041001e0ff429480458096218a007d06f04de002c82082571f9a16848428087001e01140ce844720fe482c5c887d2808b002c82080138096045a007c40704fe16842959084801741bc007819d01a2003c0ce906f00d63c8c00583f920f201ec2188371008a073437a8cd5020a14cc007819d20de01141cf82511fee3b541108055002507363c5890e80d7002c20385312101002e299827f0a6610c41b8858520de003c0ce8447001641fc164810d0a86174c2f6902900be090a005cf2320ea41bc1b8890f0f161bb43c0800f033a111c83f8431008a0e7c76a814d00ae01ac03b800b035e073411290288a6710c4007819d1f9a0b54905906e8a63003c294c19d089241ba218c37120de003c0ce83f507e2021c791908100e60e8e223907e86e3168484240d188924202007c531210a034404390790a5209447fb827f1e4641bc29d856900f60e8c76a8055044200d483a890f0f02001436686cb001e44349da84310b8a11448b3907e81a33b542948531210a09447fb805504fe3c8c01a8e0107760dc406780d120de0e7c29d83f5121e00ac3c0814b000a41d42b0916b0b5e4e6431d8cc686e341bc76a85290a6242141288ff700aa09fc1b88f228a630a04294cfcd0a523c8c2938939210241bc1f9c3f3055d14a614390850a5241bc295d08107e20abc7e64529826e149e7918fcd210a0e4483744df84ae410219ec4df0679148e54182cc869b2e641a642e781422d720edc6370a2905ce05f817303b61d341738806890f15242a58ffa8717028409c42cd890e0e2c15c82d7059a3eaa290c8270f7e2122092c123024a1b5a28dcc7110d90dfe5b3867d16a90aae1bf82ab0339145e5758a1f020e2a4a259c6ab0965144e08c84890571143e46b8369191d13c643e807689db30349078bd689d7243c3fd8e7c807b3f9c77b83f51fad00de01b8e8f006a3ba201bc037007a3a0a26eca89250a2982265c94f12622c5a263cfe71df20fcc7ed44c381422a9a0e2c1c512ba0b021cac39501b71ddc40285b0813701e406d809a897f1cd493c44b180f247ec6b544ada37e49bc8d6449f92d20ac409c8293067e4db224ac31f14e90ee61dc8a3487ff0674283835c864316844af413987fe04e419084ca8923236c778448f836a1d2c0df43df8ac6349c1ef43d58c8a0f5211cc0bf0f86219c11c877289134d24084810b154d120630d880b1ab5116e33685e8887710ec15c43df860e28b2021c0431e950f3e74682cf1d69065e4af8196877f)))) (q (q (q (ReplayFast.packedGroup 6 0x3044ab416780ee11c403e4133815617a2081c46300f902ae237807d80fa2c52053c103033501f65ea80ab00ee276c495892717ae16b405f8389042248ec06f894f135207943e487d500ca019c898914b100e15ac03c813300bb01f4053805c8267074c0d681319b02049439a40a7817e029a055cbd70b5a276c05f8bd50422249c49581452476037c4a789a903ca1f2429a91310ec6452c403854b00aa00da053c16f02d602aa01bc56b00f200d4037852d0dc61b9c87b87d703960ab45dd4025804a26dc5b58037154604c45b484bb095a06f42b4816707c604cc5b783bb0b56080c06086bf1ab2168446c88dd014e025c20685e709a6152429a8b6721fa18e42178d20814f00944db8b6b006e2a8c09880a6837b00dc551813116d226dc5b58ce10049059e09887c1004904ce01289b716d600dc551813116d212ec25683bb04061afc8d787c90b5603046ac816716ca2df45b381db037a04ca0edc03715462d945be8b67097626dc5b5802504061afc8d787c90ec612b41dd829f087a36948fe8b54826700dc551813116d212ec4db8b6b04061afc8d787cd0f6e059c5b2812f168a2df45b381330f961fcc8cd87f703b6208c5aa41678266194c23685e88267194c01289b716d600dc551813116d212ec25683bb19b204641558791026610a48fe8b6716fa094a099c03719b226dc5b58aa302622da425d82030d7e4c2c8d74131826217a421289b7006e2a8c012840f0b422d8416180a1098a133c154847119b204641418eec82630e8c4db80371546080c0128b6b084a2d840508132814f03045b486bf097649fa01bc037136e029c5188b6b004a059c5b486bf20d209a43e483bb22621e7c63781df23c22dbc16d81310fed0b6e01b825388d22d920efc03716ca11a40b381de8263357c45b813083bf1fdc5b48b6709462dac0538a310d7e41a43e487bd0f9a201401b8b650bd20084043805106fe4c4c5a24167806e2d942328858806f059c0d38b6f006e2d9c22887f116aa18dc1c28b6b0d66029c5188129004a16ac129842903be0f8422b41df83be059a129cb6b034e2dbc35984d102fa00942d589b709320eec8df87a3032a077e2fb846f0fed059e01b8b67014e28c44db8b6b004a16ac5b486bf04d241a41dd87cd0f9247843db879f16de31bc1d78167037b10a422991fd037a2d520b3c02516d626dc5b48a310252082420788d911ba094c22b85fb09960ea41f24037814e28c422889b716d6236446e8479006e2da43a886bf20d20ddc37d8aea806f00942078479084a0b0a012cb63004a108c5b58b6909e62bac2d6841f16c222f41d1402596c60b6c3fb803716c6059c518831b145a0c3c83b87cd0f921edc89881df16ca4054012813196d604c44db41df96d626dc8af823f02634d8c575403796c61fdc0b3813114622da483b87cf027e1f2489887cd100a1d644db820902aa019c3ea8b6b05ce1ae446c88dd08122d945758b6d071202fc2d69383100e0a6411f825b00f2077c5a28d811c4634645d4873521620d640928377006e4ad20efc1d311f601ac0ef80e521e10b9e47c923b0d1218820b3c42316d2029c5518167083e2d820b3cb6b02ce26da16dc42316d1029e23980a685872d844db8b6b16ce2d8c48c879f0fea0b0c63b8b6e858726dc5b38b6b16c22d8c48c879f0f921ecc5b487a70dfe069c1738aa282432d844db8b6b02422da40b3c33f15d504ce06082c282432d840c48d5316d626dc101809715d602fc94180d516de1bdc3cf81210263108c5b141218d8e2bac5b589b7081e48e448c87e507762d9c8f18645099e078c24b81e126a60b6a053cb6909e611d423587f716ca1aec28187cd100a029c18790a8814f2da423a87f70d7613cc28187cb0fe61f343db846b16ca17dc031821511b2237409880a716c212dc0b389cb021e04845a2835908ae11642528429085a2d9c5d18b6f0cc645fc2c885930b161cba053c46b16ca018c10a89cb014e2d1426a83348263018c10a8167026604c417a43a383c22dba1cfc68907390e3615390fc8703169466c883100871b040214375898a23920f0c1e100190dce52d8981143e21ac4378a4d0d7e1bec8d74365932646544da41e783ce1322173c20305cd076e1b281da81ef03d407b43718b422222011c37d00450d46314845a8693018c1b942b380c60aca19dcced22410bae332864285d3019c1e0414f840e053a15fc26f07190a961f184128517177c6e142778e064bf43b64245937a0da4503423987120ba4175848e83cb0a2c9b341cd8e3a0cec11c844481c34db407041bb851204b208dc1cd0555037e4a28e7480f7207c0eb927e803b1d8425e831d06262712008ce2304aa4382006c6250c5211d42378119003a12840dd800d156230f427384e50556107c2da9110801b189423786770622046c2138011001900de244928519b100762d0846f08ea18a431281190c2601ec06f801d006e19ec0f286950c8a155c1e18251001900de2d0861308de11d4315862900f6037c31283710276109c01b8553224e1b7a00ec1bb0b4200720ddc83f0b4a122466c883109fa1b0c3e79285241e091409f82d30326122c370401d8c263e4c7c68e911f3e3e8402b85490a6e157c62b87e107c618b41fa80050afa3bb4152801c81bf04642f681cd0ba60a3415583490e523e4c7c68e911f3e) (ReplayFast.packedGroup 6 0x12412c9287017e1b0443391b704fa152c02a87630a6a019c15c80930fee027c0a38437170601ac8af8b4c813f23bc47989bd147600dc04184c280cf00944de8af5017e2e3c2d68049013e28ec033820901fe23bc47986c10cfe4a1c1ce88670ee601e4898880702a2049c098409f80922e3c47788f3137a0514031809f154e1fdc35c80250cfe1dec3b987790dfa44c43b187f915ea16b438d9287100e3734961855b0ab201540508036813f0094049c475171e11a45c186c1009228ec094827301fe07842898093147604a44de8b8f0cfe1dcc89887770f6e083c309812f08ae1a241ce91b703ea2bd2049c5a1085210ac46a843b170e07cc26a8b7480d726f40338b8f004a19fc3bc87f90ef61bf43bb87590ee61b041c1820911e64a7c9348af50b5a02fc1df8223250e373403581b50ab615ac03c80e50755023e0128b8f137a08240a2804912d2023c37b813f22621de48e4835903c222744a0817b15ea02fc8a584db04b608f48aa834e811f00944de86e115e9023620d85b481170e04871405b8a0a11c4046805b0d8e022c0f0830d01c2069c04f82a9249a1dc404b830f011e02a431687f721c6169441886b9017e219c012408f83c2022c21281f68117016c04681e10d8e19ec18680e1013e49041548425034e0bac14780270126023c045915701f2090c7a783bd09360abc49440e1838e027e23881a70232027c02d808d055210940d382b909e2108c152409f80b602349208425034e027c13f8c91012e078407082b1052604e429182b70241027e02d808d2482493434a86c70cf60aa421281a70846190411084f107fd02360dc805b850a016c12a81e1034e1b1c02d847108c614242118425038e0e3c12b866906620a0c5cc804f26a604ec13b82fd011a061407c8103048602ac25781de80b711c40f08b9900b6080c07a8a2d013e068202dc425084607840d3805a840707842388423084a080c0d38a2d00b5080e10181e108460c0c9a9813a8407080c07a830880b72e6402d8355224a0c82101c607047e0d640d382030432038403f8293056202fc2d688070e9644c437e877301aa472408e84250155086614e82191b7d0aae15582c7055e3ad2155ce9b1d42110c751422d858e0abc1b7902c8407080c2a18359045a0a760d3837a84a707fc1d68fb904730dbc822422d8c0e069c15c8a9f01c20b7c22e84ef1061080e303860b0bd500f601e83f722e507fe3c587850e5a1fb40ff8e2120ce11ec7e141ff909a402a0fbc1a70486165c0558c91216a01dc2b683c5057207dc1418777045a1c2488c805f16e107de6ad93891825077e4f68bff181200bc5b9410984d6077a081c07704860424055835d072e304c4f88bc9020505ce2d680bf071208e40b941f18cde212a095c0a10f2a219c05d80bd000214b202cc5f90cb61f343ac8211062a0b9c17b812b0ab201620f6c10b063a124a0ddc2690b560eec3d08158830349d43e787f9027e130435985ab01824a042f38d59216e4a8404e83b4826f141409b81f104b207c40f683f9084e10640fb831103c20ef40c0847708be06ea0c0c6770ce6135c6528181051d07c60fb866d03fd07b60f8867703c607b4226867303ee19b414781ff83c20d320f8cb8103da0fe421384190c3e0fe41eb8426826f19b433b820306760fe40f88427083207840fb834d173223a43338555062217c42508253012e09bc6488d53026e32341d28255049e0b34669852f0fee07fc9ad80251ada0a74155836515950aae15b8a9d1be10a76547937115d1094e1fc866d03c207dc1a68b9911d2199c2aa828d062219dc17d8e170602203a101c1f10cda07840fb834d07f219dc3398181079107c60f08b9903ee19b41a683f90cee19cc26781f1053907de1fc84170ed2133c21341f3972616445c741df8a8645442f541db88324bf20ddc3bd0375074e4168b8d2005050e146834d03c24e7a096cc0f13de00bc60040919f8a3f24223819c811b0f74048801f004e02340a1812c8397030405f926326fe074451141bd9df60b3c76f4047808e28d424a8a548337254c1ed411d87164db2078d04d1f82419c1c88f188093012475f407387de27aa024c0490b423b22024c07303363b1c024823708863b12024c1bd00e601240cd8ec708863b140e580f103e604720cdc0730336074c20089728337161444188d104a2072a039c2b903363afc15c807308923b1a039cebf03a60f9c7618073088e3b120e9c13703963afc29d82b91c7a1e2c39682511d2e249414180068397096413f825904d6072a0cdce7d1d7e010429d85851106111c2248ec51d8e174c1d68781000a1b340e984511d824434754819b04a23a5a0e9c43903ee11e44f58ec2839739f475f853b0b0a220c75581d309d6111c76285d308923b1c020853b0f161e1437a872d03962204003810d214232f474b41d39d7e14ec2c2888303a61e0427541d3a1ee0ae47558e7d00f22eec1998a771d624ba4003827d037b3a5c0cdce7d07223afa0b3d0b7260a0dbc44241038d8222d2055c07d0266069c121810317a202ac5ec81670252066c3dd870d040200920cdc0ab17b2040c5e8816700fa04cc2fb92a70852066c9e2835717a5066e0b4810317a2059c0558bd9254e10a45eb812900fa04cc0d382430b2e17dc4ed835717a6133c0c38e6117660eec2118385179e)) (q (ReplayFast.packedGroup 6 0x12ec73686130bd2081c47887cb0e221cf40288a5c80bb107c2714051840e13e4526837906e5003e18a80508007000c237800e800b03042d586c1041e0e0c3bd87730ef21bf43d287f9216e105495080650a9216342c392e50abe18c43f08159000a17ec1db402580b630fa007c00300b617a2004c5910b0e039435f87210e3e1bb43ce8009250249fc05d83ca801346b43e7813f0f921e7c108809d25f231bc13d90b68007003c001807900ba009410985010faa1df4004806b133e36d433f8359061e020c149406b80d6000c4cf406b80120784007805d00f2009410985010faa1df400185a11b6a19fc1ac830f15f60d7c574847514360c5c573860707d634c417a809f0c0e0c3c1f58d3105ea09ac13288ed002a013a004c00900062a3a007c05d0972000c0048a8f00ba01e401285ff0faa1df410984a10b42003c13889c3060a02d403583bb07a209a45bf400f804a07841be87f71ab60c3c00780208007017400184a3096e12e4250800900f2009404980bf042616b42ff80df11f2253c0f287c9006a14d48988cc92295024e2d08993138626e44dd84ff06fa021c19e80b51a8e0f4c1ea82372485000e03c85ad001201742d08025042638cc8c2850106b21f2489880031326024c14b825b013607844e188bd06be26e44da80b5013f0e84996409b861e020c9b6409386b208fc039c30f010609649b6801d04fe02a2001c5010f9244c43e887d50b5a460c88a86bf1926073c8a58807006a026c19b8339033e000c0b9814b0c2a0c9c3af8d808013017425d80090fee01cc02e820700f214040c48025230a47fc1ac81e112e2241448086fb0df101ce00487f703c2017457d91ff0049002602e820700f212ec28087d50efa1f3c3fc87c922621f440c4809301720f8c07080e5004a47fc8ca91c5001212cc070805d00f2081c25d85010fa21f2489887cf0ff2024c05c83e301ca00948ff9195001201cc2d5841f15dd01ce02e8025232a01e410384bb0a021f443e491310f9e1fe404980b907c6038407291ff00122ba445288a1133e0e0c09f87bd0f3e1afc47c85bf0ab618540ac8567013e166c57987e9030e364400286cd00e62bba004c6bf0b5a1c6c4a7855b0c2a000c2b3859b0fd243dc86b80c504c600240618b49037d031614c8297018a0922072c5590b524c1a039c20704d231bc85b92ab00e64b5404f887e81c3039401240b980ba0094523805d0976081c03c85010faa1df401291c506b2062405c835d1372238447183b315d902e602e84bb0c26038410380790a021f543be8025238a0d64489830f0f9244c40c4849f020a0d948cc899f0b5a019c11f825105360a5c05c825b22ba0bec0f1881922e9041602e84bb00f21afc19f80a10d2e023c45088a5020701ec05d80bd0002041429640e5948e0172070c18900ba12ec0708849070d0386012805d031201e407089c3067e12cc94240e186d6100a04fc5670c6a18e487e409380ba009418c8a4680f301e4012408f81420d8a03cc079147a017436189bf011e2e5c8ff8aa925260854031835902220d240bd92bb08fe02c404b80b9094249fa047c08f00f228f402e86c3137e08442d0928506b217fc3e487cf0faa44c409f877d07360c3c00d83c715ee02fc6e68097021e2a7404981e303de45d403381fd047e0cb41474093937e2bdc05f92af1fca193412d8265034a071414a823d0469023e03c8475147901e602e86c3137e084403c87f7011e2e1428187cd0f921f3c3ea87b7226204fc907877d0252051436189bf04220c3c5248af71b9a28040cf809706b206340f08aa9172e04444df8af7017e02a411f8807052a1a2412d835725b22e22047c07908d21fda03cc1d100b901ae26a840c80bb26f4012820f171e1b0403c8b75011e0e643bc87f900ba2e4c10e8af480bb00944de820f171e1b0404783990ef601e45ba805d06fa0dd4553405d80d60172047c05d06b2023c035c1e100d625a2047c359137a0094107807916ea01741878b8f0b422e4c44e8bcd010625a4253860715ea34c41f5826705ea09440544079937a2e3c012805d061e01e451d808f06460c5c2538af501260d642d6814d029625a41f181e11726227405a80a9047e201c04f91310fea1c6a054cdf70f8e096421981c0813f0dac05f85ad041e1b041c188070e621d1c3a585350cb21ec437e81b5089e1a6c6e640938b5a083c360839910c22d1c3b9853505ca0bc203cc9bd004a2e3c02e830f08ea2bd4035835904fa13ba035c7f700ba2b4c5c7830f08d62e0c2fb8135044e2a9c57a85ad004a1b041c189bd00d62e4c0bb82750fbe070c1358b8725b22d62035c0bf0b5a083c36083830ca6019c11f88070e6211543a3874b22621d243d886fd0ee606546e691c90ace00d40c981992492113a033cdab04b21a4c351834c80bb017457a40378cfe1dec3d291bf0ad200d498288850a92015c29a80c10ee61d8c258826107da00dc09188eb0515017603589bd171e009433f87790ff21dcc3b191310ef61bf4107838300ce23bc47985ad017e1b84943871b100e373401a825b00f215ac29a854b00aa025c1b88093006e01740d68127024a12fa02ec80700aa01e401a805c812726f40f980a106fa2a9a035c9bd171e009433f87790ff21b049618af480cf2e3c57a85ad137a0094107839d0cfe1dcc8988807047e) (ReplayFast.packedGroup 6 0x268a004c009135e000c4d1808d0efe1dec3e892b0811b084c4d1400980122c84026c0e700050026004804d144e074458f404d8012084402688b3115e287c83b87cd0f9220143cf800305260bcc0aa82e72256156c2ac86890be622f48da80ab0b0e1c7c3c692d318de01f2004c009042202340688e750faa1df406c80eb02ae356a075c0d915fa1d9c00140d980c608544e540d1811a08441878d5d054611ac58c408d963e000c4a5846b166900260048a9b15322a4c026c38304221ad495884b9241e4a1428d86190f92185432b85b702b1002600491ff163d002602691ff015647fc59088b3098222bc108800306da475495180d10b1a18c400484ad00fb107c58b404da3fe2c7c26082110b22146a020c423166100ee5158a0916ee01da013c49f078900661ac846b08ea01f48c9812c802b005412b8019004e0464011804101d606ac2308351187a02340a14027802a094412b803b008249cc076802700320134967823d04fa09ac140827f0232047c01185e9273e18a4146874f104a107c07c84e90a42231a020c0191ca6005201dc433002b006408c804106fa30fc0208377035206c41be8019050a46a414180ff04b217a461e8a7700c213dc3098625049e20e400a8049064200ea05bc0d712d10106020801901fe118408c84f71b5a01d42f48c3d0b42184c3128259049e036405b82ff01de0054147804900760c8486081b30899036607f8839015e005414792430092208c01d83e312f900ee078803b1f76091c7dc40418032095402080a9987e18ac05480cd886a00a2063c9b106d2268a02bc24513c5010600c811880773fa407882af04f2411200cc03b0032018c0b0816304b2107c063403b8032018c84d847508d611c42d0816102c6000c159842704b20134219826b04fa07f418581ef0832044407c835d0057103407c807d250a04b200cc14502c60104015826d0b420584128930f0ca619dc09080f50cd211ac47e8fe906b200ec11f8063213611d42388003019a109c00c80d9032210641e180f900ad03360908fe900760f8c20f840d0776015c0178ac70976030a017c0cd024a27fc60c8bdf005e3082092cb1d167200bc59940cda50a12ec56182691579015e1558057055e049202bcfd70e263f72020c16100c6426c34f815b056613d420f80cc8057018c84d85a102c60584128828f08ea11ac238815b261e2e6425488fd0da6093c0158225068e1104180935108320234188841f0a3a00641e1864a805716847f481450006208c8fa924d026e138c1f180570056010440e40578092001c16882c51d2901067f4802b01e2015c7dc8fc300823ef202bc2af047100ae01582d1045a002a015c12f0056015c7e382c51f6104be7e282c51f5d048601d8321024104a629a802a82433fa4024812104a61fec826404180821fea092d0bb115a1c9c02b87ed202623d4845412183fe0122088c41f08322002020c78b0dea01041434105873e1202002c0052609040615a88ec81bb02fc06f40b182fa135c05840cf819e06b40a380dd08f903ce6318e7481cb28541518a0e81c307345608ac51aba2afa063c1e703f90316091836081872654942899a81833f3c82180b985aa0672054c05b0201027e1668002813715e49c94093826e139a035c06b05920b547d9406b9ed60b1c7a840659f4222647c8401180ca25dc008898902e226344c0807f0d8201ac02d89910c6a227c001406b80d6262a040c5a507f50046001806512ee00444c8836d00d6262c4c689790b5a11e441b883b130201fc6d09213168e1dec3b9858d0b22161c3d291310ec601dc2668421130a031c53c9239077602042e1923112fe0a9c6d2406b80222644032897723fe2602008c05b131607844c780110005019604981e1132201940354093800601944c58011131d019602d899100ca11943c8406580ca26342c8842500ed01964c3846f012625fc31b806513020e0c4c686b3131e17dc32e881102b216ac2118984812701944c689790b5a01ac6358077012645244c4409382f60ddc32684d1057e4b62035c06513024a4c4c5406593020da400140118c26004404f806508520814035809314fa01e452b4093813e01942148613040a0bb2035c2ed130d019604f86bb00ca01ac10880931cea46bc5d184a3150101ae008898712962602032c61300221f34402806b00ca261c9b6840880d7184c0088a7d05621022032c09f0c26004403c8a570bee01ac2f4401180a201940088977142e39d43e68805001e3464506401180ca13e430980b90182004404d8021241e02a4035c0210d76187493e880900ee1f4403584a309f5030668c82bd057618240798bae8173021c04d40a98bf2290a032c09b013e021c04d809f004210a403290b101720304054832508f238cc03584b700ed030630980791cea1f34402800f0c3a290c2f8814119ce438205cc02114ba1ccc7198077094601aa054c6bb12fe26240ba84a30c7e120c3de8ab8813f01940288977142e01e466c409b8c2617a2049c2111cea4ac454640658c2601942f44079863e0a8a032c0510c26019425184b700ee01ac4bb8a17141e04e4151406b8042483c4c08a5d14b2196c8f092150f920eec6588a5480cb184c02886bb09f61f343d8844b0852201400784f900ca00848548e331486346452b40658852283468c847680a3))) (q (q (ReplayFast.packedGroup 6 0x6ec58b4001801e007c00080050012008423a8a1e8043000c00280970ca603a400484111526008400bc607065634c41f582f4801f007c000865301d200242d0800f002e181c1958d31006e00540e08df700d20944628828e806f00140018a1f014a2a4a00bc01f0002000c0078005143e005c57e4021800a2bf400180178626049c2de400f8002007c0028009065e043c5498b1f1346084432981450c26000c1b68403030201f40994001803e001400b8079164607840108051000600040028b1f134639d43e687cb100a1c4400783a715fa2a4c194810e8003001400b801f1646000c0f0805100422c7c4d188b300f2025c73a81e501a61f2c0ee80bb017a00043888059074e2bf4549832901b1005e00f800513462c7c59186bf0006005c04b8087152612ec086807a802f007c0f08021000a014400189a3163e39d43e68805001e2bf41948017006e019c1258251002a0b340598100806f001400f800303c2008402889a3163e39d43e68805001e2bf4194810f1526051445988af011e02aa00fcb1d000b0014212803b000a016c026801f041603ac01b8b41041a2ca201bc00500b6013400f891301d6082c01b89b1134a028c21189a6806f00dc01d804d003e244c0758d110eee20143aa87090416000c1c1840b0db2121486c83430a16087c23d88b90d1217d42ad804b0e4500de002805b009a007c489803701d500ee002805b009a007c489800301d612cc1ad8369018e01e463580379656177c0204005800a013400f891301d634443bb8709028a03b40018053152e1b6401b8777007601d4026801f028a023407c825501990236026801f028a03b40758053118223143aa89130416000c1c188b10686142c34485f50ab6012c391847b081501d6026801f028a03b402988050eaa000c03a8b3b05e62ccc870829f021608ca01dc04d003e051407680eb00a6000c3608525160100de1ad836900f2021c07c4005809a007c48980eb1a221dec37e8715028a03b4105800306ce041c00289ab006e2c9405091a310f500de0268005006e007c0a280ed0006014c26c88c11356244c0758d110ef61e9437e820b0d82107c0e58b2d126e21a443d828b007631ba01bc04d003e4cd40294005809a007c48980eb1a22016c01b89af1192232c5a08b77165210840028b2e806f016c00f800306ce013448980eb1a221dec3d286fd0416136401b89b1119a108c5988691051631bc85b93050077026404e80c4806f4cd400fc04d01d6007c01b801101da289402d8425007500de238804d006e014e59c805101cd00de001804d01d60c7c01b82a3011900de001801f063e073407586c1070626ac46288c1152e19fc1b387770ef61dcc3aa86fd00a62c9401b8b3b014e107c59689370d22059c04c809d019e0b82053c1d7063e19fc3ba87f30eee1d541b386c10a1e041443385870b1a15640c7818b22b20b84318823080a719fc3bd86fd0d8204ac0b580a6806f194c00f8a97000626ac18f80eb006e075414580ac806f000c00f8a9706ce00dc03c8379000e194c18f80eb1356230446281cd00a602b620f8b2c80a719fc3bd86fd0eee1d543b9836707061a44145816701320274067805305b2038c29640378ca6000c18f80eb135619fc3b987630ef61e9437e801f152e0d9c46088c5039a05bc0538b25083e2cb43ae8691237e31bc85b9305006e15a42a4855b071a0d02053c67f0ef61bf438a83670d820284053812a803f0134056847301de03e407f801f167103fe001831f009a11cc07780f9042a018c2358cab010e01e41ad83951602252c57f40f981ce2cea077c4730006013400489ab08d60492056c003009a03ac1498011145203b4512805b145603bc0af8591015903be026846701db0084073404d81d601340f0846f08ea11a400180ed144a07b459940ed81d64a141518369063a28aa026c1e108de26ac02689b081d7000c0758b3f00b62cdc0768a9926f2078459e40ed81da289c0758b3f00b62cdc0f08063167a0cf418f8733164d03b60758b3f00b62cdc0a281e1004103ae32985e90c5603ac513800302160c7406840eb8ca611d40738b3708e62a6459e8da10eea1fcc1b589ad041e145434188b1000503a603c80e9164603ac1ad800281d703a49428b2281d301e445f800281cf03a4075407981ce2c4403c80e9161a03bc5488473143a2c3c4d08b0501da2c1c6208423161103b60738b1100f203b2077c9a1161e01e45898b0516ee2c1c0738b1101db03a42128b0c80f32c3c0738b111342016c58680791609039e07681e11626039c00140ed80b62c4c0778a9101da000a077c9a1161e2c145bb8425160d03b607680e703c22c4a076cb0500b611cc5898a1d06d20e4c2328b0a81cf2c340738b0481d700245a0401f83c2014200bc017003e09940c14051811a2c840288a9b097636d41b38002811f12ec35f80a10d2e040c047405196420084031833d16521ccc18780d902ad008614980030042023410880510d762c7c45788b3143e41dc12f87cd15fa1c240758a930a2e08040a981dd0246217c25d814f0ab6023c3d782e90f161fea075c07504aa287c0019341163210d47114051964200860288021153628a428f800280a30144010c021241d01460e88a0900a2000a074c08d00122c8c59f807980f2000a068c015057102364d7800301d2) (ReplayFast.packedGroup 6 0x107c00c8242802700044ff8003004a00bc9428aca802309f40018005050617a412c8009000208fc2378475002a0d643128629187a2ac400683770022107c25a80cb0b6a194426a840d02da3d3a008c0130066004403b84dd049a00c2019c00902160c740558f551dba0fd47a5403180ee1374542824114b9004e00480d10922004a016c2b1016e4db2014c009007a131a003c0091fd21244003402597be277406b8be0800f00240248fbb0e263ee2002c007000a09540544005800a001c12a8015187e02d421a821502ba021423584730506109c05882a110ae02bc07e400584ae00140018015000e09540148015004a00b431580cd187d00b610b85050846066a002c007000a0054014c33d187d00160ae8475000e0054187804f04aa00242398145084e0a840f584191c8e001427640258012391c0128013821601da003c0090026095c00a8255061e001c3158c3f00b6007c23b8e851e863d547a98f4b00be0f8c34c40078026005412a814508d611c423a8283187e0ca4187800304ae073401c8fe9012e09bc07b817f000224b4003802186a64d7491d920f0f9e00fc09f9382800f00247e780071f4606747d3855d021a0a442dc80c323de0382009c2570026005412a830f004a00848718cd90b4a0a3c12d9287000100960048fe921663a147a18f551ea63b747a58089121d00860048021002a013c12a815d08d611d40d783291e9e30fc30880248043002400a804f002609543158c3f1732016c014815d02ca11ac19483710c2200847a7802580b604dc3338311030a01749a940218ba60d144618a5e8027095400a82570042004c1878025003d00860048e851e863d547a98edd01923d2a009c01308ea11c4235816500060d64194934f077a4c3c1bc87b5057619c40ed802a803f12242d290e305463362009c255002618ac61f805b0051004e004832908ea11ac00a8257261e30ec0f8866926a6105c24e8f4e801f0244004c0030012004c00a800f003d004e004800f045e00b400a800300120084141801280430084007804905aa3a1a009c22f00723834395878900060084018914d0c2648cc0094031804208bc01c8539001e00c416a806b155a3d92018d01d06420eb2016c015013d008616382cf0571004e0078f6705aa407a004c255000600c401980210006003c1178009002a24b2004c00900260f8c01682af006d0026004800280670a0c018c255000600c40198021802a0082019c015006500de001800f04560b2c7f840338006003c00487d28063095400a85a10006003c01b803100760e44019403b801e0f3a01bcce30b4208bc7f48003001e30ec85d872b0f1200dc01688a9037a0abc9d3806c806f003c445890d055d0026016800f00120b5c12e4009801e0022019ce77059e39ea018c00f03450086007800705ae0b2c743400f8042095400185a1001e00543158c3f00664d7c422910f01ee09bc19883bd00620b5c01b82af03b6141a018c5a1000e002c11580311e4200b4157813703a500ce0078021187e10d402d862b173208bc00a80390b423fa412a8003061e0b8c17c8329043611dc85d82dd0e46435c01d82d700660abc1f1805f009e0dc4921850d027a228a01dc003033a0204086810b01ca438a01bcf5b1f1e00b474640339f1e3d6c6c08e8c8043005400780030042012415c82d70016042c1b7903a80630ec40ce400f802a03d461f82830062000c07a8a71045e0524157872507c61f8c2f4861308de11a421e8427123e105c022890d064209b496882d51ec2003c03282ef1f2500c6141803714e203d4987822f04b2000c01980310bd208bc01c861308d221d421e8549109e10ea018c22f007229c47f490bb0e461b3402785d503f6453428281b70c26109c030803110ea103c20c85491e4e422c69c9086806f03d4538930f084a1b2420f822f00723fa485d872b0de6096411f8003006609b40008037081a0eec04d89ff03f203ec0ed87530512062401d80470092374c822403b87c608bc01c861310ea15245a88d67202500de07a84250d92107c987914d036e00341bb86ea806708bc38080f080430b4405c401d9492007406e84a6803f08bc38286e8801f3ce47744009833a0b3c7f74005800216b41c4847300c608542358cab000a000c8cc80090d82003c50289fb139e46ac30087770ee61d640ac934d24be18bc08b89d8801f000c10a8063195611ac239800f139a252c4e4400f842a018c655919908d611cc007801f067a0df44f780b113fa12ac0438bca803f466423980570729003e06d91aa801300cc4e289df13ce1afc2fc8009100642a2004c75702b24d3492f862f022e2742002c46b000200240198003001e007c1878004803f084405f85ad1cea07944d480f301be253c3e687c90a6a00d43ac9131100e152c02a806f0dc61bb487b90d70fce4b9c6c0855f101a4d345f5400f817e008c1be825703ca03cc04b825b0225002600085a1000a0c3c12b85e906fa010a002c0230bd10006002846f00010016002800100b61e445914001800a007c000835900122c84073837d06f2000c54991d300f10026002800903c22c8a004c01f000a000432980e906ee2a4c001810d003e001458f86bf1346000432980e906ee2a4c2608359231207640b488df163649d43e587f30f9a1ec43e4800310561a0c481842927a2)) (q (ReplayFast.packedGroup 4 0xc003801f04760014128823d04fe09ac525809507760ac49b7802112c6009c134841f008d008602d8306803f006c13f85a10006001c008800501a20084212801e8043034400a8197125e141404990c080371684001800700fe001412c8001047e006c9b782b1017e06fc3a586fd01aa04741e284250059006e2d080050022001c08c808b057100260048622803300247a74007802200140a2800708e2020c0e68019047a00040bc80032332006c56980bf135216b473a894f01be07943e48535006a44c440380550a9601bc37186ed21ae1f9c6c083150abd006600480050022020c2388007028a09640008003002a15348ba82cd1fd200e49878b9909521754329880f04960064137915d058232441f1802105a60d4c9ae8e851e96035c0384021801203047e293691f4d00660018015059a0bec0f48013834a228c2914007828a0044002808300060004238846b01a2001c13f8251001604241a9810d241e0382005c0490016410c4219039045204a2003c009000a00548ba8011010611c40e681451f6e001c987809704de4abc010401184fa00440f080050022194c141826d002a42cc00c805b0002004c016401980123f0c7d28ef10ad649247dc401384b208fc0a2800708d60054001802300b60d6433b80f5005200ac03583bb0026) (ReplayFast.packedGroup 3 0x15001209ac00385a100220784006800107424e7a000c0070b42006c004827f000600342378011039212840e081e1000a184c00082511bee002c039801d1492129c05f85ad1cea23e479b834b0f9214d401a9131100e01542a582e50abe0c4c3a2400b8572042c005400d801209ac00385a10022078400d846f023645449cf4009802a16840028259000e00440f0801b013e17540018469156230f421e880f04960bfc0068115001e004c14782f5016a005c44988290032042c30f81db0011004e009809e803711d4003400b9052002a003c5a1000a001c2b2801b0b42))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29911 : (runProg 6 (evenMask 217) (s29911,get4 s29911 0) p29911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [44, 47] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h42 h84 h86 h88 h90 h100 h104 h106 h108 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R Z7374 u116 116),(R u1 Z3 1)⟩,⟨(R u15 Z759 15),(R Z4896 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1959,Z5803,Z1959,Z1959⟩,⟨(R u63 Z3037 63),(R Z6521 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4112 u120 120),(R Z7727 u116 116),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z5048 u120 120),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2316,(R Z6022 u68 68),Z2316,Z2316⟩,⟨(R u63 Z3235 63),(R (R Z6721 u68 68) u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u42 Z463 42),(R Z4417 u90 90),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1382,(R Z5439 u87 87),Z1382,Z1382⟩,⟨(R Z2478 u40 40),(R Z6158 u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3415,Z6934,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4740 u72 72) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1553,(R Z5572 u90 90),Z1553,Z1553⟩,⟨(R u113 Z2745 113),Z6326,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3632,(R Z7119 u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3884,(R Z7575 u116 116),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4957 u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2058 104),Z5833,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R Z3096 u44 44),(R Z6556 u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z262,(R (R Z4313 u87 87) u90 90),Z7804,Z262⟩,⟨Z1236,(R Z5103 u90 90),Z1236,Z1236⟩,⟨Z2348,Z6056,Z2348,Z2348⟩,⟨(R u127 Z3256 127),(R Z6758 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z512,Z4498,Z512,Z512⟩,⟨Z1410,(R (R Z5462 u87 87) u96 96),Z1410,Z1410⟩,⟨(R u113 Z2530 113),(R Z6194 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3467,Z6986,Z3467,Z3467⟩⟩,⟨⟨Z695,(R (R Z4801 u72 72) u87 87),Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5605 u96 96) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u86 Z2797 86),(R Z6412 u98 98),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3682,Z7168,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3990 u72 72) u87 87),(R Z7640 u116 116),(R u1 Z42 1)⟩,⟨Z934,(R Z4978 u90 90),Z934,Z934⟩,⟨Z2135,(R Z5954 u68 68),Z2135,Z2135⟩,⟨(R u127 Z3151 127),(R (R Z6591 u99 99) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4353 u87 87),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1286 u90 90),(R Z5144 u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2364,Z6088,Z2364,Z2364⟩,⟨(R u63 Z3273 63),(R (R Z6820 u68 68) u99 99),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4540 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1468,(R Z5508 u87 87),Z1468,Z1468⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z6224 u116 116),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3524,(R Z7034 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z718,(R (R Z4824 u72 72) u90 90),Z718,Z718⟩,⟨Z1875,Z5679,Z1875,Z1875⟩,⟨(R (R Z2884 u24 24) u40 40),Z6452,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3739,(R Z7235 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4062 u87 87),Z7674,(R u65 Z128 65)⟩,⟨(R Z1046 u22 22),(R Z5011 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2241 u99 99),(R Z5986 u68 68),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3201,Z6666,Z3201,Z3201⟩⟩,⟨⟨(R u1 Z415 1),(R Z4385 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1314 u58 58),(R Z5187 u120 120),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R Z2395 u106 106),Z6124,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3341,Z6888,Z3341,Z3341⟩⟩,⟨⟨(R u108 Z604 108),(R Z4682 u120 120),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1506,(R (R Z5533 u90 90) u96 96),Z1506,Z1506⟩,⟨(R (R Z2673 u20 20) u36 36),Z6264,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3585,(R Z7073 u99 99),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4854 u72 72) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,(R (R Z5729 u96 96) u120 120),Z1923,Z1923⟩,⟨(R u122 Z2992 122),(R Z6484 u116 116),(R u122 Z2992 122),(R u122 Z2992 122)⟩,⟨Z3793,(R Z7269 u116 116),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3863,(R Z7424 u98 98),(R u1 Z8 1)⟩,⟨(R u15 Z763 15),(R Z4906 u87 87),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1966 104),Z5809,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u127 Z3056 127),Z6527,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4138,(R (R (R Z7738 u98 98) u99 99) u116 116),(R u65 Z227 65)⟩,⟨(R u86 Z1119 86),Z5053,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2327,Z6031,Z2327,Z2327⟩,⟨(R u63 Z3241 63),(R Z6736 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u42 Z472 42),Z4422,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1390,(R Z5446 u87 87),Z1390,Z1390⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6163,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3434,Z6963,Z3434,Z3434⟩⟩,⟨⟨Z671,(R Z4746 u72 72),Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5578 u90 90) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2756,(R Z6338 u116 116),Z2756,Z2756⟩,⟨Z3639,(R (R Z7128 u98 98) u99 99),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3898,(R Z7585 u116 116),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4964 u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2083,(R Z5857 u120 120),Z2083,Z2083⟩,⟨(R u122 (R u108 Z3109 108) 122),(R Z6562 u98 98),(R u122 (R u108 Z3109 108) 122),(R u122 (R u108 Z3109 108) 122)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4318 u87 87),Z7813,(R Z273 u22 22)⟩,⟨Z1247,(R (R Z5112 u90 90) u120 120),Z1247,Z1247⟩,⟨Z2352,(R Z6063 u98 98),Z2352,Z2352⟩,⟨(R u127 Z3260 127),(R Z6767 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4518 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u84 Z1428 84),(R Z5479 u87 87),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2535 113),(R Z6199 u99 99),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3493,(R Z6993 u98 98),Z3493,Z3493⟩⟩,⟨⟨Z703,(R (R Z4808 u72 72) u87 87),Z703,Z703⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5623,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2811 63),Z6426,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3697,(R Z7192 u98 98),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4000 u72 72),(R Z7646 u98 98),(R u65 Z66 65)⟩,⟨(R Z941 u20 20),(R Z4988 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u42 Z2154 42),(R Z5959 u68 68),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3162 127),Z6607,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4361 u87 87),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1291,Z5159,Z1291,Z1291⟩,⟨Z2368,Z6094,Z2368,Z2368⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z6827 u68 68),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z568,(R Z4550 u96 96),Z568,Z568⟩,⟨Z1480,(R Z5515 u90 90),Z1480,Z1480⟩,⟨(R u49 Z2597 49),Z6234,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3540,Z7042,Z3540,Z3540⟩⟩,⟨⟨Z722,(R Z4832 u72 72),Z722,Z722⟩,⟨Z1893,Z5700,Z1893,Z1893⟩,⟨(R u49 Z2927 49),(R Z6458 u99 99),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3758,Z7242,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4076,(R Z7689 u98 98),(R Z162 u20 20)⟩,⟨(R Z1075 u87 87),Z5025,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z5992 u68 68) u98 98),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u122 Z3210 122),(R Z6691 u116 116),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4401 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1350,(R (R Z5419 u87 87) u90 90),Z1350,Z1350⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6130 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3355,(R Z6892 u99 99),Z3355,Z3355⟩⟩,⟨⟨Z618,Z4706,Z618,Z618⟩,⟨Z1513,(R (R Z5538 u90 90) u96 96),Z1513,Z1513⟩,⟨(R u49 Z2706 49),Z6286,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3596,Z7099,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4858 u72 72) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1931,(R (R Z5740 u96 96) u120 120),Z1931,Z1931⟩,⟨(R u122 (R (R Z3014 u90 90) u106 106) 122),(R Z6495 u98 98),(R u122 (R (R Z3014 u90 90) u106 106) 122),(R u122 (R (R Z3014 u90 90) u106 106) 122)⟩,⟨Z3810,(R Z7290 u116 116),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3873,Z7442,(R u1 Z16 1)⟩,⟨(R u15 Z767 15),Z4912,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1990,Z5813,Z1990,Z1990⟩,⟨Z3068,(R (R Z6536 u98 98) u99 99),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z238 65),Z4153,(R Z7746 u98 98),(R u65 Z238 65)⟩,⟨Z1141,(R Z5090 u87 87),Z1141,Z1141⟩,⟨Z2338,Z6038,Z2338,Z2338⟩,⟨(R u127 Z3248 127),(R Z6744 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z486,Z4452,Z486,Z486⟩,⟨Z1395,(R Z5452 u87 87),Z1395,Z1395⟩,⟨(R u49 Z2514 49),Z6174,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3452,(R Z6972 u98 98),Z3452,Z3452⟩⟩,⟨⟨Z683,(R Z4750 u72 72),Z683,Z683⟩,⟨Z1619,(R Z5582 u90 90),Z1619,Z1619⟩,⟨Z2767,Z6344,Z2767,Z2767⟩,⟨Z3645,(R Z7135 u98 98),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3931 u96 96),(R Z7593 u98 98),(R u65 Z34 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z4968 u90 90) u96 96),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z2096,(R Z5869 u120 120),Z2096,Z2096⟩,⟨(R u63 Z3125 63),(R Z6571 u99 99),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z291,(R (R Z4326 u87 87) u96 96),Z291,Z291⟩,⟨Z1259,(R Z5127 u96 96),Z1259,Z1259⟩,⟨Z2356,(R Z6068 u99 99),Z2356,Z2356⟩,⟨(R u63 Z3265 63),(R Z6806 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4524 u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5487 u87 87),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2540 113),Z6204,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3500,(R Z6999 u98 98),Z3500,Z3500⟩⟩,⟨⟨Z709,(R (R Z4812 u72 72) u87 87),Z709,Z709⟩,⟨(R Z1786 u36 36),(R Z5650 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2846 127),Z6436,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3710,(R Z7218 u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z88,(R Z4014 u72 72),(R Z7652 u99 99),Z88⟩,⟨(R u88 (R u84 Z997 84) 88),Z5001,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2189,(R Z5964 u68 68),Z2189,Z2189⟩,⟨Z3175,(R Z6618 u116 116),Z3175,Z3175⟩⟩,⟨⟨Z364,(R Z4371 u90 90),Z364,Z364⟩,⟨Z1299,Z5163,Z1299,Z1299⟩,⟨Z2378,Z6103,Z2378,Z2378⟩,⟨Z3320,(R Z6833 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R Z588 u44 44),(R Z4610 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1495,(R Z5519 u90 90),Z1495,Z1495⟩,⟨(R u49 Z2610 49),Z6248,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3557,Z7049,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4838 u72 72) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1899,(R Z5719 u96 96),Z1899,Z1899⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6464,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,⟨Z3762,(R (R Z7248 u98 98) u99 99),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4080 u96 96),(R Z7695 u98 98),(R (R Z167 u20 20) u36 36)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5030,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6006 u68 68),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3219,(R Z6702 u116 116),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z441 65),(R Z4406 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1357,(R (R Z5425 u87 87) u90 90),Z1357,Z1357⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6135 u99 99),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3375,Z6905,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z622 15),Z4718,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1524 u22 22),(R Z5553 u90 90),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2727 113),Z6302,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3613,Z7107,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z749 79),(R Z4874 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1941,(R Z5748 u96 96),Z1941,Z1941⟩,⟨Z3018,(R Z6500 u99 99),Z3018,Z3018⟩,⟨Z3817,(R Z7322 u98 98),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R (R Z7450 u98 98) u116 116),(R u65 Z21 65)⟩,⟨(R u79 Z791 79),Z4919,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z2007 104),Z5824,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z3092 u44 44) u58 58),(R Z6547 u98 98),(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨Z249,Z4170,(R (R Z7763 u98 98) u116 116),Z249⟩,⟨(R Z1153 u24 24),(R (R Z5099 u87 87) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2343,Z6050,Z2343,Z2343⟩,⟨(R u127 Z3252 127),(R Z6753 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4472 u96 96),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1401,(R (R Z5458 u87 87) u96 96),Z1401,Z1401⟩,⟨(R u113 Z2526 113),Z6186,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3460,(R Z6979 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z691,(R Z4763 u72 72),Z691,Z691⟩,⟨(R Z1630 u24 24),(R Z5586 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2777 u22 22),Z6407,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3661,Z7150,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3974 u72 72),(R Z7633 u98 98),(R u1 Z38 1)⟩,⟨(R Z889 u22 22),(R Z4974 u90 90),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2130 u106 106),Z5907,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3136 63),(R Z6586 u99 99),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z300,(R Z4335 u87 87),Z300,Z300⟩,⟨Z1280,Z5137,Z1280,Z1280⟩,⟨(R u42 Z2360 42),Z6079,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3269 63),(R Z6814 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4536 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1456,(R Z5504 u87 87),Z1456,Z1456⟩,⟨(R u49 Z2545 49),Z6218,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3517,Z7023,Z3517,Z3517⟩⟩,⟨⟨Z714,(R (R Z4817 u72 72) u90 90),Z714,Z714⟩,⟨Z1791,(R Z5662 u96 96),Z1791,Z1791⟩,⟨Z2870,Z6443,Z2870,Z2870⟩,⟨Z3722,(R Z7228 u98 98),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4034 u72 72),Z7661,(R u1 Z100 1)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z5007 u96 96),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R Z2214 u44 44),(R Z5978 u68 68),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3197,Z6624,Z3197,Z3197⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4377 u90 90) u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1309,Z5178,Z1309,Z1309⟩,⟨Z2388,Z6112,Z2388,Z2388⟩,⟨Z3326,(R (R (R Z6845 u68 68) u98 98) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z594,Z4646,Z594,Z594⟩,⟨Z1500,(R Z5528 u90 90),Z1500,Z1500⟩,⟨Z2652,(R Z6256 u98 98),Z2652,Z2652⟩,⟨Z3575,Z7057,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z733 15),(R Z4847 u72 72),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1918,(R Z5723 u96 96),Z1918,Z1918⟩,⟨(R u113 Z2953 113),Z6479,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3767,(R (R Z7254 u98 98) u116 116),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4088,(R Z7709 u116 116),(R u1 Z200 1)⟩,⟨(R u86 Z1111 86),Z5042,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2295,(R Z6015 u68 68),Z2295,Z2295⟩,⟨Z3223,(R Z6714 u68 68),Z3223,Z3223⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4411 u90 90) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1370,(R (R Z5429 u87 87) u90 90),Z1370,Z1370⟩,⟨Z2454,Z6140,Z2454,Z2454⟩,⟨Z3393,Z6915,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4736 u72 72) u87 87),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u86 Z1535 86),(R Z5558 u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2738 113),(R Z6310 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3617,Z7114,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z753 79),(R Z4890 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z1952 104),Z5790,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u63 Z3025 63),Z6512,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3829,Z7351,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,Z7375,(R u1 Z4 1)⟩,⟨(R u15 Z760 15),(R (R Z4898 u72 72) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1960,Z5805,Z1960,Z1960⟩,⟨(R u127 Z3049 127),(R Z6522 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4130 u87 87),Z7728,(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z5050,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2318,(R Z6023 u68 68),Z2318,Z2318⟩,⟨(R u63 Z3237 63),(R (R Z6722 u68 68) u99 99),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z465,(R Z4418 u90 90),Z465,Z465⟩,⟨Z1387,(R Z5441 u87 87),Z1387,Z1387⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6159 u116 116),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3417,(R Z6936 u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z658 79),(R Z4742 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5573 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2750,Z6328,Z2750,Z2750⟩,⟨Z3633,Z7124,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3885,(R Z7578 u98 98),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4958 u87 87),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5834,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R (R Z3097 u44 44) u58 58),(R (R Z6558 u98 98) u116 116),(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4314 u87 87) u90 90),(R Z7805 u116 116),(R Z270 u22 22)⟩,⟨Z1238,(R (R Z5104 u90 90) u96 96),Z1238,Z1238⟩,⟨(R u42 Z2349 42),Z6058,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3257 127),(R Z6760 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4502 u120 120),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1413,(R (R Z5463 u87 87) u96 96),Z1413,Z1413⟩,⟨(R u113 Z2531 113),(R Z6195 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3488,(R Z6989 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z696,(R (R (R Z4802 u72 72) u87 87) u96 96),Z696,Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5606 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u86 Z2799 86),(R Z6414 u99 99),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3684,Z7177,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3994 u72 72) u90 90),Z7641,(R u1 Z43 1)⟩,⟨Z935,(R Z4980 u96 96),Z935,Z935⟩,⟨(R u42 Z2141 42),(R Z5955 u68 68),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3152 127),(R Z6594 u99 99),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4354 u87 87),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1287,(R (R Z5145 u96 96) u120 120),Z1287,Z1287⟩,⟨(R u42 Z2365 42),(R Z6090 u116 116),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u63 Z3274 63),(R Z6821 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z562,(R (R Z4542 u96 96) u120 120),Z562,Z562⟩,⟨Z1470,(R Z5509 u90 90),Z1470,Z1470⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6226,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3525,Z7037,Z3525,Z3525⟩⟩,⟨⟨Z719,(R (R Z4825 u72 72) u90 90),Z719,Z719⟩,⟨Z1885,Z5681,Z1885,Z1885⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6454 u98 98),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3741,Z7236,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R Z4064 u87 87),(R Z7682 u116 116),(R (R Z139 u68 68) u99 99)⟩,⟨(R Z1048 u22 22),Z5021,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5988 u68 68),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R Z3203 u58 58),Z6667,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4387 u90 90),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1341,Z5188,Z1341,Z1341⟩,⟨(R Z2396 u106 106),Z6126,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3351,Z6889,Z3351,Z3351⟩⟩,⟨⟨(R u108 Z607 108),Z4694,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1507,(R (R Z5534 u90 90) u96 96),Z1507,Z1507⟩,⟨Z2700,Z6272,Z2700,Z2700⟩,⟨Z3589,Z7096,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4855 u72 72) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1924,(R Z5730 u96 96),Z1924,Z1924⟩,⟨(R u122 Z3002 122),Z6486,(R u122 Z3002 122),(R u122 Z3002 122)⟩,⟨Z3794,Z7270,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3864,(R Z7431 u116 116),(R u1 Z9 1)⟩,⟨(R u15 Z764 15),(R Z4907 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1970,Z5810,Z1970,Z1970⟩,⟨(R u127 Z3057 127),Z6528,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4142,(R (R Z7739 u98 98) u99 99),(R u65 Z232 65)⟩,⟨(R u86 Z1120 86),(R Z5054 u120 120),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2328,Z6032,Z2328,Z2328⟩,⟨(R u63 Z3242 63),(R Z6737 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4426 u96 96),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1392,(R Z5448 u87 87),Z1392,Z1392⟩,⟨(R u49 Z2509 49),Z6164,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3437,Z6967,Z3437,Z3437⟩⟩,⟨⟨Z676,(R Z4747 u72 72),Z676,Z676⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5579 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2761,(R Z6340 u116 116),Z2761,Z2761⟩,⟨Z3641,(R Z7129 u98 98),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3903,Z7586,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4965 u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u42 Z2084 42),Z5859,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u122 (R u108 Z3113 108) 122),(R Z6563 u98 98),(R u122 (R u108 Z3113 108) 122),(R u122 (R u108 Z3113 108) 122)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4320 u87 87),(R Z7815 u116 116),(R u86 Z281 86)⟩,⟨Z1248,(R Z5113 u90 90),Z1248,Z1248⟩,⟨(R u42 Z2353 42),(R Z6064 u98 98),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 Z3261 127),(R Z6781 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4519 u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u84 Z1429 84),(R Z5480 u87 87),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2536 113),(R Z6200 u99 99),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3495,(R Z6995 u98 98),Z3495,Z3495⟩⟩,⟨⟨Z704,(R (R Z4809 u72 72) u87 87),Z704,Z704⟩,⟨(R u42 Z1729 42),Z5628,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u63 Z2814 63),Z6428,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3699,Z7215,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4002 u72 72),(R Z7648 u98 98),(R u65 Z67 65)⟩,⟨(R u84 Z951 84),Z4989,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R (R u42 Z2159 42) u44 44) u58 58),(R Z5960 u68 68),(R (R (R u42 Z2159 42) u44 44) u58 58),(R (R (R u42 Z2159 42) u44 44) u58 58)⟩,⟨(R u127 Z3164 127),Z6608,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4363 u87 87),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1293,Z5160,Z1293,Z1293⟩,⟨Z2372,Z6095,Z2372,Z2372⟩,⟨Z3317,(R (R Z6829 u68 68) u98 98),Z3317,Z3317⟩⟩,⟨⟨Z573,(R Z4552 u96 96),Z573,Z573⟩,⟨Z1490,(R Z5516 u90 90),Z1490,Z1490⟩,⟨(R u49 Z2598 49),Z6242,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3542,(R Z7043 u98 98),Z3542,Z3542⟩⟩,⟨⟨Z723,(R Z4833 u72 72),Z723,Z723⟩,⟨Z1894,Z5701,Z1894,Z1894⟩,⟨(R u49 Z2930 49),(R Z6459 u99 99),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3759,Z7244,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4077 u96 96),(R Z7691 u98 98),(R Z163 u36 36)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z5026 u120 120),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z5994 u68 68) u99 99),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u122 Z3214 122),(R Z6692 u116 116),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4402 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1351,(R (R (R Z5420 u87 87) u90 90) u96 96),Z1351,Z1351⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6131 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3357,Z6893,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z619 15),(R Z4710 u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1516,(R (R (R Z5539 u90 90) u96 96) u120 120),Z1516,Z1516⟩,⟨(R u49 Z2707 49),Z6288,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3601,Z7103,Z3601,Z3601⟩⟩,⟨⟨(R u79 Z746 79),(R Z4870 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1932,(R Z5742 u96 96),Z1932,Z1932⟩,⟨(R u122 (R (R Z3015 u90 90) u106 106) 122),(R Z6496 u98 98),(R u122 (R (R Z3015 u90 90) u106 106) 122),(R u122 (R (R Z3015 u90 90) u106 106) 122)⟩,⟨Z3811,Z7295,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R (R Z7444 u98 98) u99 99),(R u1 Z18 1)⟩,⟨(R u15 Z768 15),Z4916,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2001 u40 40),(R Z5814 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3071,(R Z6538 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z239 65),Z4154,(R Z7755 u98 98),(R u65 Z239 65)⟩,⟨Z1142,(R (R Z5091 u87 87) u96 96),Z1142,Z1142⟩,⟨Z2339,Z6040,Z2339,Z2339⟩,⟨(R u127 Z3249 127),(R Z6746 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z496,Z4456,Z496,Z496⟩,⟨Z1397,(R Z5453 u87 87),Z1397,Z1397⟩,⟨(R u49 Z2515 49),Z6176,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3455,(R Z6973 u99 99),Z3455,Z3455⟩⟩,⟨⟨Z688,(R (R Z4754 u72 72) u90 90),Z688,Z688⟩,⟨(R Z1627 u24 24),(R Z5583 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2770,Z6402,Z2770,Z2770⟩,⟨Z3647,(R Z7141 u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,Z3939,(R (R Z7594 u98 98) u116 116),Z35⟩,⟨(R (R Z886 u20 20) u22 22),(R Z4970 u90 90),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z2099,(R Z5870 u120 120),Z2099,Z2099⟩,⟨(R u63 Z3126 63),(R Z6572 u99 99),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z4327 u87 87) u96 96),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1260,Z5129,Z1260,Z1260⟩,⟨Z2357,Z6070,Z2357,Z2357⟩,⟨(R u63 Z3266 63),(R Z6807 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4530 u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1447,(R Z5495 u87 87),Z1447,Z1447⟩,⟨Z2541,Z6210,Z2541,Z2541⟩,⟨Z3501,Z7012,Z3501,Z3501⟩⟩,⟨⟨Z710,(R (R Z4813 u72 72) u90 90),Z710,Z710⟩,⟨(R Z1787 u36 36),(R Z5654 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2849 127),(R Z6438 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3716,Z7223,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4018 u72 72),(R Z7656 u99 99),(R u1 Z90 1)⟩,⟨(R u84 Z998 84),(R Z5003 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2203,(R Z5966 u68 68),Z2203,Z2203⟩,⟨Z3177,(R Z6620 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4374 u90 90),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1300,Z5164,Z1300,Z1300⟩,⟨Z2382,Z6104,Z2382,Z2382⟩,⟨Z3321,(R Z6835 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R Z589 u44 44),Z4630,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1496,(R Z5520 u90 90),Z1496,Z1496⟩,⟨(R u113 Z2633 113),Z6250,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3559,(R Z7050 u116 116),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z730 15),(R Z4840 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1905,(R Z5720 u96 96),Z1905,Z1905⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6470,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,⟨Z3763,(R Z7249 u98 98),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z194,Z4085,(R Z7701 u99 99),Z194⟩,⟨(R u86 Z1108 86),Z5032,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u108 Z2287 108),(R Z6007 u68 68),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u122 Z3220 122),(R Z6703 u116 116),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4407 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1361,(R (R Z5426 u87 87) u90 90),Z1361,Z1361⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6136 u99 99),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3378,(R Z6907 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z630 15),(R Z4722 u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1525 u22 22),(R Z5554 u90 90),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2731 113),Z6303,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3614,(R Z7108 u98 98),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z750 79),(R Z4877 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1942,(R Z5749 u96 96),Z1942,Z1942⟩,⟨(R u63 Z3019 63),Z6502,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3823,Z7332,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,Z7567,(R u65 Z22 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4952 u87 87) u90 90),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u104 Z2013 104),Z5827,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z3093 u58 58),(R Z6548 u98 98),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z251,Z4174,(R Z7764 u98 98),Z251⟩,⟨(R Z1154 u24 24),(R Z5100 u87 87),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2344,Z6051,Z2344,Z2344⟩,⟨(R u127 Z3253 127),(R (R Z6754 u68 68) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4478,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1404,(R (R Z5459 u87 87) u96 96),Z1404,Z1404⟩,⟨(R u113 Z2527 113),Z6188,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3462,Z6980,Z3462,Z3462⟩⟩,⟨⟨Z692,(R Z4764 u72 72),Z692,Z692⟩,⟨(R Z1631 u24 24),Z5589,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2778 u22 22),Z6408,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3665,(R Z7160 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3975 u72 72),(R Z7634 u99 99),(R u1 Z39 1)⟩,⟨(R u86 (R u84 Z902 84) 86),(R Z4975 u90 90),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨(R Z2131 u106 106),Z5911,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3137 63),(R Z6587 u99 99),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4338 u87 87),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1282 u90 90),(R Z5139 u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u42 Z2361 42),Z6080,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3270 63),(R Z6816 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4537 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1464,(R Z5505 u87 87),Z1464,Z1464⟩,⟨(R u49 Z2547 49),Z6219,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3519,Z7025,Z3519,Z3519⟩⟩,⟨⟨Z715,(R (R Z4821 u72 72) u90 90),Z715,Z715⟩,⟨Z1871,Z5674,Z1871,Z1871⟩,⟨(R Z2881 u24 24),Z6444,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3724,(R Z7229 u99 99),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4036 u72 72),Z7663,(R u1 Z102 1)⟩,⟨Z1023,(R Z5008 u96 96),Z1023,Z1023⟩,⟨(R u108 Z2218 108),(R Z5980 u68 68),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3198 u58 58),Z6659,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z406,(R (R Z4378 u90 90) u96 96),Z406,Z406⟩,⟨(R Z1311 u58 58),Z5179,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2389,Z6118,Z2389,Z2389⟩,⟨Z3327,(R (R Z6860 u68 68) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u108 Z595 108),Z4676,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1501,(R (R Z5529 u90 90) u120 120),Z1501,Z1501⟩,⟨Z2658,(R Z6258 u99 99),Z2658,Z2658⟩,⟨Z3578,(R Z7058 u98 98),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4850 u72 72) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1919,(R Z5724 u96 96),Z1919,Z1919⟩,⟨(R u113 Z2955 113),Z6480,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3769,(R Z7255 u98 98),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4106,Z7710,(R u1 Z201 1)⟩,⟨(R u86 Z1112 86),Z5043,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2300,(R Z6016 u68 68),Z2300,Z2300⟩,⟨Z3227,(R Z6718 u68 68),Z3227,Z3227⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4412 u90 90) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,(R (R Z5430 u87 87) u90 90),Z1371,Z1371⟩,⟨(R (R Z2475 u40 40) u44 44),Z6148,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3395,Z6919,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4737 u72 72) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1536,(R Z5562 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2739 113),(R Z6312 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3618,(R Z7115 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z754 79),(R Z4892 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z1953 104),Z5791,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u63 Z3030 63),Z6518,(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3830,(R (R Z7353 u98 98) u99 99),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,Z7412,(R u1 Z6 1)⟩,⟨(R u15 Z761 15),(R Z4899 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z1964 104),Z5806,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u127 Z3050 127),(R Z6524 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4134 u90 90),(R Z7730 u116 116),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z5051 u120 120),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2319,(R Z6024 u68 68),Z2319,Z2319⟩,⟨(R u63 Z3238 63),(R Z6731 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4419 u90 90),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1388,(R (R Z5443 u87 87) u96 96),Z1388,Z1388⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6160 u116 116),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3418,Z6960,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z659 79),(R Z4743 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5574 u90 90) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2753,Z6334,Z2753,Z2753⟩,⟨Z3635,(R Z7125 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3886,Z7582,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4962 u87 87),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5853,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u122 (R u108 Z3100 108) 122),(R (R Z6559 u98 98) u116 116),(R u122 (R u108 Z3100 108) 122),(R u122 (R u108 Z3100 108) 122)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4315 u87 87) u90 90),Z7806,(R Z271 u22 22)⟩,⟨Z1239,(R Z5106 u90 90),Z1239,Z1239⟩,⟨Z2350,Z6060,Z2350,Z2350⟩,⟨(R u127 Z3258 127),(R (R Z6761 u68 68) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4506,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1415 u20 20),(R Z5477 u87 87),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u113 Z2533 113),(R Z6196 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3489,Z6990,Z3489,Z3489⟩⟩,⟨⟨Z697,(R (R Z4804 u72 72) u87 87),Z697,Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5619,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2800 u120 120),(R Z6416 u99 99),(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3686,Z7190,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3996 u72 72) u90 90),(R (R Z7643 u98 98) u99 99),(R u1 Z44 1)⟩,⟨(R Z938 u20 20),Z4982,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u42 Z2143 42),(R Z5956 u68 68),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3153 127),(R Z6595 u99 99),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4355 u87 87),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1289,(R Z5146 u96 96),Z1289,Z1289⟩,⟨(R u42 Z2366 42),(R Z6091 u116 116),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u127 Z3291 127),(R Z6823 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z565,(R (R Z4544 u96 96) u120 120),Z565,Z565⟩,⟨Z1471,(R (R Z5510 u90 90) u96 96),Z1471,Z1471⟩,⟨Z2594,Z6227,Z2594,Z2594⟩,⟨Z3536,Z7040,Z3536,Z3536⟩⟩,⟨⟨Z720,(R (R Z4827 u72 72) u96 96),Z720,Z720⟩,⟨Z1886,Z5683,Z1886,Z1886⟩,⟨Z2912,(R Z6455 u98 98),Z2912,Z2912⟩,⟨Z3746,(R Z7238 u98 98),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z146,(R Z4066 u90 90),Z7683,Z146⟩,⟨(R u86 Z1057 86),Z5023,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 Z2274 108),(R (R Z5990 u68 68) u98 98),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u122 Z3208 122),Z6668,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4392 u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1343,Z5189,Z1343,Z1343⟩,⟨(R Z2397 u106 106),Z6127,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3352,Z6890,Z3352,Z3352⟩⟩,⟨⟨(R u108 Z610 108),Z4695,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1510,(R (R Z5536 u90 90) u96 96),Z1510,Z1510⟩,⟨(R u49 Z2701 49),Z6278,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3591,(R Z7097 u98 98),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1929,(R Z5738 u96 96),Z1929,Z1929⟩,⟨(R u122 (R Z3012 u106 106) 122),Z6488,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩,⟨Z3799,Z7279,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3866,Z7432,(R u1 Z10 1)⟩,⟨(R u15 Z765 15),Z4908,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1975 u98 98),(R Z5811 u120 120),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u127 Z3062 127),(R (R Z6534 u98 98) u99 99),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4146 u96 96),(R Z7744 u98 98),(R u65 Z233 65)⟩,⟨(R u86 Z1121 86),(R Z5055 u120 120),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2329,Z6034,Z2329,Z2329⟩,⟨(R u63 Z3244 63),(R (R Z6738 u68 68) u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u42 Z478 42),Z4434,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1393,(R Z5450 u87 87),Z1393,Z1393⟩,⟨(R u49 Z2510 49),Z6170,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3439,Z6969,Z3439,Z3439⟩⟩,⟨⟨Z679,(R (R Z4748 u72 72) u120 120),Z679,Z679⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5580 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2764,Z6342,Z2764,Z2764⟩,⟨Z3642,(R Z7133 u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3915 u87 87),(R (R Z7588 u98 98) u99 99),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4966 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2086 42),Z5864,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u108 Z3116 108),(R Z6564 u98 98),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z282,(R Z4322 u87 87),(R Z7837 u116 116),Z282⟩,⟨Z1254,(R Z5114 u90 90),Z1254,Z1254⟩,⟨(R u42 Z2354 42),(R Z6066 u99 99),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3263 127),(R Z6782 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4520 u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1430,(R Z5484 u87 87),Z1430,Z1430⟩,⟨(R u113 Z2537 113),Z6202,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3496,(R Z6997 u98 98),Z3496,Z3496⟩⟩,⟨⟨Z706,(R (R (R Z4810 u72 72) u87 87) u120 120),Z706,Z706⟩,⟨(R Z1735 u36 36),Z5643,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u63 Z2815 63),Z6434,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3703,Z7216,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4006 u72 72) u96 96),(R (R Z7649 u98 98) u116 116),(R u65 Z69 65)⟩,⟨(R u84 Z952 84),(R Z4991 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R u42 Z2160 42) u44 44) u58 58),(R Z5962 u68 68),(R (R (R u42 Z2160 42) u44 44) u58 58),(R (R (R u42 Z2160 42) u44 44) u58 58)⟩,⟨(R u127 Z3165 127),Z6615,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4365 u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1294,Z5161,Z1294,Z1294⟩,⟨Z2376,Z6096,Z2376,Z2376⟩,⟨Z3318,(R (R Z6830 u68 68) u99 99),Z3318,Z3318⟩⟩,⟨⟨Z579,Z4602,Z579,Z579⟩,⟨Z1491,(R Z5517 u90 90),Z1491,Z1491⟩,⟨(R u49 Z2608 49),Z6244,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3543,Z7045,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z726 15),(R Z4834 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1896,Z5704,Z1896,Z1896⟩,⟨(R u49 Z2932 49),(R Z6460 u99 99),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3760,(R Z7245 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4078 u96 96),(R Z7693 u98 98),(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z5027,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u108 Z2278 108),(R Z5998 u68 68),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u122 Z3215 122),Z6694,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4404 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1355,(R (R Z5422 u87 87) u90 90),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6132 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3359,Z6897,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z620 15),(R Z4712 u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1519,(R (R Z5540 u90 90) u96 96),Z1519,Z1519⟩,⟨(R u49 Z2718 49),Z6298,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3602,(R Z7104 u116 116),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z747 79),(R Z4871 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1933,(R Z5743 u96 96),Z1933,Z1933⟩,⟨(R u122 (R (R Z3016 u90 90) u106 106) 122),(R Z6498 u99 99),(R u122 (R (R Z3016 u90 90) u106 106) 122),(R u122 (R (R Z3016 u90 90) u106 106) 122)⟩,⟨Z3813,Z7296,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R Z7445 u98 98),(R u65 Z19 65)⟩,⟨(R u79 Z785 79),Z4917,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2002 u40 40),(R Z5815 u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3080,(R Z6540 u98 98),Z3080,Z3080⟩⟩,⟨⟨Z244,Z4155,(R (R Z7756 u98 98) u116 116),Z244⟩,⟨(R Z1150 u24 24),(R Z5093 u87 87),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2340,Z6042,Z2340,Z2340⟩,⟨(R u127 Z3250 127),(R Z6751 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4458 u120 120),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1398,(R (R Z5455 u87 87) u96 96),Z1398,Z1398⟩,⟨(R u49 Z2524 49),Z6182,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,Z6974,Z3456,Z3456⟩⟩,⟨⟨Z689,(R (R Z4757 u72 72) u96 96),Z689,Z689⟩,⟨(R Z1628 u24 24),(R (R Z5584 u90 90) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2775 u22 22),Z6404,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3649,Z7148,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3943,(R Z7595 u98 98),(R u1 Z36 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4971 u90 90),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2109,Z5883,Z2109,Z2109⟩,⟨(R u63 Z3127 63),(R Z6579 u99 99),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z4328 u87 87) u96 96),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1273,Z5134,Z1273,Z1273⟩,⟨Z2358,Z6071,Z2358,Z2358⟩,⟨(R u63 Z3267 63),(R (R Z6808 u68 68) u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4532 u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1452,(R (R Z5496 u87 87) u120 120),Z1452,Z1452⟩,⟨(R u49 Z2542 49),Z6211,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3505,(R Z7013 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z712,(R (R Z4814 u72 72) u90 90),Z712,Z712⟩,⟨(R Z1788 u36 36),(R Z5659 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6440 u116 116),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3718,(R Z7224 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4030 u72 72),(R (R Z7657 u99 99) u116 116),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5004 u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2211 u44 44),(R Z5970 u68 68),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3185,Z6622,Z3185,Z3185⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4375 u90 90),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1302,Z5166,Z1302,Z1302⟩,⟨Z2383,Z6106,Z2383,Z2383⟩,⟨Z3324,(R (R Z6836 u68 68) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R Z590 u44 44),Z4633,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1497,(R (R Z5521 u90 90) u96 96),Z1497,Z1497⟩,⟨(R u113 Z2635 113),(R Z6254 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3566,Z7051,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z731 15),(R Z4844 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1906,(R Z5721 u96 96),Z1906,Z1906⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6472,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,⟨Z3764,(R Z7251 u98 98),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4086,(R (R Z7702 u99 99) u116 116),(R u1 Z195 1)⟩,⟨(R u86 Z1109 86),Z5034,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6008 u68 68),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u122 Z3221 122),(R Z6704 u116 116),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4408 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,(R (R Z5427 u87 87) u90 90),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6138,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3380,Z6909,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z634 15),(R Z4726 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1526 u22 22),(R Z5555 u90 90),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2732 113),Z6306,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3615,(R Z7109 u99 99),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z751 79),(R Z4879 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1943,(R (R Z5750 u96 96) u120 120),Z1943,Z1943⟩,⟨(R u63 Z3023 63),Z6503,(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3826,(R Z7343 u98 98),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R Z7568 u98 98),(R u65 Z23 65)⟩,⟨Z811,(R Z4954 u87 87),Z811,Z811⟩,⟨(R Z2029 u99 99),Z5828,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R (R Z3094 u44 44) u58 58),(R Z6554 u98 98),(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨Z258,(R Z4178 u120 120),(R (R Z7766 u98 98) u116 116),Z258⟩,⟨Z1155,(R Z5101 u87 87),Z1155,Z1155⟩,⟨Z2345,Z6052,Z2345,Z2345⟩,⟨(R u127 Z3254 127),(R (R Z6755 u68 68) u99 99),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4482,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1406,(R (R Z5460 u87 87) u96 96),Z1406,Z1406⟩,⟨(R u113 Z2528 113),Z6190,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3464,(R Z6982 u98 98),Z3464,Z3464⟩⟩,⟨⟨Z693,(R Z4767 u72 72),Z693,Z693⟩,⟨Z1659,(R Z5599 u96 96),Z1659,Z1659⟩,⟨(R Z2779 u22 22),(R Z6410 u98 98),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3668,Z7161,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3976 u72 72),Z7637,(R u1 Z40 1)⟩,⟨(R u86 (R u84 Z903 84) 86),(R (R Z4976 u90 90) u120 120),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨(R Z2133 u106 106),(R Z5915 u98 98),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3139 63),(R Z6588 u99 99),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4346 u87 87),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1283 u90 90),(R Z5140 u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2362,Z6086,Z2362,Z2362⟩,⟨(R u63 Z3271 63),(R Z6818 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4538 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1465,(R (R Z5506 u87 87) u120 120),Z1465,Z1465⟩,⟨(R u49 Z2548 49),Z6220,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3521,(R Z7031 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z716,(R (R Z4822 u72 72) u90 90),Z716,Z716⟩,⟨Z1873,Z5676,Z1873,Z1873⟩,⟨(R (R Z2882 u24 24) u40 40),Z6450,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3733,Z7230,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4038 u72 72) u120 120),(R Z7664 u116 116),(R u1 Z104 1)⟩,⟨Z1037,(R (R Z5009 u96 96) u120 120),Z1037,Z1037⟩,⟨(R u108 Z2219 108),(R Z5982 u68 68),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3199 u58 58),Z6660,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4379 u90 90) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1312 u58 58),Z5183,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2390,Z6119,Z2390,Z2390⟩,⟨Z3328,Z6884,Z3328,Z3328⟩⟩,⟨⟨(R u108 Z601 108),Z4678,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1503,(R Z5530 u90 90),Z1503,Z1503⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6260 u99 99),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3579,Z7070,Z3579,Z3579⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4851 u72 72) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1920,(R Z5726 u96 96),Z1920,Z1920⟩,⟨(R u113 Z2956 113),(R Z6482 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3773,(R Z7261 u99 99),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4108,Z7719,(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1113 86) 88),(R Z5044 u120 120),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨Z2303,(R (R Z6018 u68 68) u116 116),Z2303,Z2303⟩,⟨(R u63 Z3233 63),(R Z6719 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z455,(R Z4413 u90 90),Z455,Z455⟩,⟨Z1377,(R (R Z5432 u87 87) u96 96),Z1377,Z1377⟩,⟨(R (R Z2476 u40 40) u44 44),Z6155,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3397,Z6921,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z648 79),(R Z4738 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u86 Z1546 86),(R Z5564 u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2743 113),(R Z6314 u99 99),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3619,Z7116,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z757 79),(R Z4894 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z1954 104),Z5792,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u63 Z3031 63),Z6519,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3831,(R Z7354 u98 98),Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R Z7413 u98 98),(R u1 Z7 1)⟩,⟨(R u15 Z762 15),(R Z4900 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z1965 104),Z5807,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u127 Z3051 127),Z6526,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4136 u90 90),(R (R Z7733 u98 98) u99 99),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5052,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2326,Z6030,Z2326,Z2326⟩,⟨(R u63 Z3239 63),(R Z6735 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z471,(R Z4420 u90 90),Z471,Z471⟩,⟨Z1389,(R Z5445 u87 87),Z1389,Z1389⟩,⟨(R u108 Z2493 108),Z6162,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3420,(R Z6961 u98 98),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z660 79),(R Z4745 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5577 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2755,Z6336,Z2755,Z2755⟩,⟨Z3637,Z7126,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3895 u72 72),Z7584,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4963 u87 87) u120 120),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),(R Z5854 u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨(R u108 Z3107 108),(R (R Z6560 u98 98) u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4316 u87 87) u90 90),(R Z7812 u116 116),(R Z272 u22 22)⟩,⟨Z1242,(R Z5111 u90 90),Z1242,Z1242⟩,⟨Z2351,(R Z6062 u98 98),Z2351,Z2351⟩,⟨(R u127 Z3259 127),(R Z6762 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4517 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1418 u20 20),(R (R Z5478 u87 87) u120 120),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2534 113),(R Z6198 u99 99),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3491,(R (R Z6992 u98 98) u99 99),Z3491,Z3491⟩⟩,⟨⟨Z702,(R (R Z4805 u72 72) u87 87),Z702,Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5621,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2806,Z6418,Z2806,Z2806⟩,⟨Z3688,Z7191,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3998 u72 72),(R Z7644 u98 98),(R u1 Z45 1)⟩,⟨(R Z940 u20 20),Z4987,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u42 Z2145 42),(R Z5958 u68 68),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3154 127),(R Z6596 u99 99),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4358 u87 87) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1290,(R Z5147 u96 96),Z1290,Z1290⟩,⟨(R u42 Z2367 42),(R Z6092 u116 116),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3293 127),(R Z6825 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z567,(R Z4546 u96 96),Z567,Z567⟩,⟨Z1479,(R Z5512 u90 90),Z1479,Z1479⟩,⟨(R u49 Z2596 49),Z6228,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3539,Z7041,Z3539,Z3539⟩⟩,⟨⟨Z721,(R Z4829 u72 72),Z721,Z721⟩,⟨Z1892,Z5694,Z1892,Z1892⟩,⟨(R u49 Z2926 49),(R Z6456 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3756,(R Z7239 u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z152,(R Z4068 u90 90),(R Z7685 u116 116),Z152⟩,⟨(R u86 Z1058 86),Z5024,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u108 Z2275 108),(R (R Z5991 u68 68) u98 98),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u122 Z3209 122),(R Z6690 u116 116),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4400 u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1349,(R (R Z5418 u87 87) u90 90),Z1349,Z1349⟩,⟨(R Z2400 u106 106),Z6128,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3353,(R Z6891 u98 98),Z3353,Z3353⟩⟩,⟨⟨(R Z612 u68 68),(R Z4698 u120 120),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1512,(R (R Z5537 u90 90) u96 96),Z1512,Z1512⟩,⟨(R u49 Z2705 49),(R Z6282 u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3595,(R Z7098 u99 99),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4857 u72 72) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1930,(R Z5739 u96 96),Z1930,Z1930⟩,⟨(R u122 (R Z3013 u90 90) 122),(R Z6494 u98 98),(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩,⟨Z3800,Z7288,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R Z7441 u116 116),(R u1 Z12 1)⟩,⟨(R u15 Z766 15),(R Z4910 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1977,Z5812,Z1977,Z1977⟩,⟨(R u127 Z3063 127),(R (R Z6535 u98 98) u99 99),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4148 u96 96),(R (R Z7745 u98 98) u116 116),(R u65 Z237 65)⟩,⟨(R u86 Z1127 86),(R (R Z5088 u87 87) u90 90),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2330,Z6036,Z2330,Z2330⟩,⟨(R u63 Z3247 63),(R (R Z6739 u68 68) u99 99),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z480,Z4448,Z480,Z480⟩,⟨Z1394,(R (R Z5451 u87 87) u120 120),Z1394,Z1394⟩,⟨(R u49 Z2511 49),Z6172,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3451,Z6971,Z3451,Z3451⟩⟩,⟨⟨Z680,(R Z4749 u72 72),Z680,Z680⟩,⟨Z1618,(R (R Z5581 u90 90) u120 120),Z1618,Z1618⟩,⟨Z2765,Z6343,Z2765,Z2765⟩,⟨Z3644,(R (R Z7134 u98 98) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3930 u96 96),(R Z7589 u98 98),(R u65 Z32 65)⟩,⟨Z864,(R Z4967 u90 90),Z864,Z864⟩,⟨(R u42 Z2089 42),Z5865,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z3124,(R Z6570 u99 99),Z3124,Z3124⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4325 u87 87) u96 96),(R Z7849 u116 116),(R u86 Z290 86)⟩,⟨Z1256,Z5118,Z1256,Z1256⟩,⟨(R u42 Z2355 42),(R Z6067 u99 99),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3264,(R Z6785 u68 68),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z531 15),(R Z4522 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u84 Z1440 84),(R Z5486 u87 87),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2538 113),Z6203,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3498,(R (R Z6998 u98 98) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z708,(R (R Z4811 u72 72) u87 87),Z708,Z708⟩,⟨Z1782,Z5648,Z1782,Z1782⟩,⟨(R u63 Z2826 63),Z6435,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3708,(R Z7217 u98 98),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R (R Z4008 u72 72) u96 96),(R Z7650 u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R Z969 u87 87),Z4993,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R (R u42 Z2162 42) u44 44) u58 58),(R Z5963 u68 68),(R (R (R u42 Z2162 42) u44 44) u58 58),(R (R (R u42 Z2162 42) u44 44) u58 58)⟩,⟨(R u127 Z3166 127),Z6616,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z354,(R Z4370 u90 90),Z354,Z354⟩,⟨Z1296,(R Z5162 u120 120),Z1296,Z1296⟩,⟨Z2377,Z6102,Z2377,Z2377⟩,⟨Z3319,(R Z6831 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R Z587 u44 44),Z4606,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1494,(R (R Z5518 u90 90) u120 120),Z1494,Z1494⟩,⟨(R u49 Z2609 49),Z6246,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3553,Z7047,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z727 15),(R Z4836 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1897,(R Z5717 u96 96),Z1897,Z1897⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6462,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,⟨Z3761,Z7246,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4079 u96 96),(R (R Z7694 u98 98) u116 116),(R (R Z165 u20 20) u36 36)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5028,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6000 u68 68),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u122 Z3216 122),Z6695,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4405 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,(R (R Z5423 u87 87) u90 90),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6134 u99 99),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3372,Z6899,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z621 15),Z4714,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1522 u22 22),(R (R Z5541 u90 90) u96 96),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2719 49),Z6300,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3604,Z7105,Z3604,Z3604⟩⟩,⟨⟨(R u79 Z748 79),(R Z4872 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1934,(R (R Z5747 u96 96) u120 120),Z1934,Z1934⟩,⟨(R u122 (R (R Z3017 u90 90) u106 106) 122),(R Z6499 u99 99),(R u122 (R (R Z3017 u90 90) u106 106) 122),(R u122 (R (R Z3017 u90 90) u106 106) 122)⟩,⟨Z3816,Z7321,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R Z7449 u98 98),(R u65 Z20 65)⟩,⟨(R u79 Z788 79),(R Z4918 u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2006 104),Z5823,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3089,(R Z6546 u98 98),Z3089,Z3089⟩⟩,⟨⟨Z247,Z4158,(R Z7757 u98 98),Z247⟩,⟨(R Z1151 u24 24),(R Z5098 u87 87),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2342,Z6044,Z2342,Z2342⟩,⟨(R u127 Z3251 127),(R Z6752 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4470 u96 96),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1400,(R (R Z5456 u87 87) u96 96),Z1400,Z1400⟩,⟨(R u113 Z2525 113),Z6184,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3458,Z6978,Z3458,Z3458⟩⟩,⟨⟨Z690,(R Z4759 u72 72),Z690,Z690⟩,⟨Z1629,(R (R Z5585 u90 90) u120 120),Z1629,Z1629⟩,⟨(R Z2776 u22 22),Z6406,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3651,(R Z7149 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3973 u72 72),Z7628,(R u1 Z37 1)⟩,⟨(R Z888 u20 20),(R Z4973 u90 90),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2128,Z5887,Z2128,Z2128⟩,⟨(R u63 Z3128 63),(R Z6580 u99 99),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4334 u87 87),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1274,(R Z5135 u120 120),Z1274,Z1274⟩,⟨(R u42 Z2359 42),Z6072,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u63 Z3268 63),(R Z6812 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4534 u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1455,(R (R Z5503 u87 87) u120 120),Z1455,Z1455⟩,⟨(R u49 Z2544 49),Z6212,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3506,Z7014,Z3506,Z3506⟩⟩,⟨⟨Z713,(R (R (R Z4815 u72 72) u90 90) u96 96),Z713,Z713⟩,⟨(R Z1789 u36 36),(R (R Z5660 u96 96) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2860,Z6442,Z2860,Z2860⟩,⟨Z3719,Z7227,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4032 u72 72),(R Z7658 u99 99),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z5006 u96 96),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R Z2212 u44 44),(R Z5972 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3186,Z6623,Z3186,Z3186⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4376 u90 90),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1305,Z5168,Z1305,Z1305⟩,⟨Z2384,Z6110,Z2384,Z2384⟩,⟨Z3325,(R Z6837 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R Z591 u44 44),(R Z4638 u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1499,(R Z5523 u90 90),Z1499,Z1499⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6255 u98 98),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3572,Z7055,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z732 15),(R Z4845 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1911,(R (R Z5722 u96 96) u120 120),Z1911,Z1911⟩,⟨(R u113 Z2952 113),Z6478,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3765,(R Z7253 u98 98),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4087,Z7708,(R u1 Z199 1)⟩,⟨(R u86 Z1110 86),Z5035,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z6014 u68 68),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u122 Z3222 122),(R Z6713 u68 68),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4410 u90 90) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,(R (R (R Z5428 u87 87) u90 90) u120 120),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6139,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3392,Z6913,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z645 79),(R Z4733 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u86 Z1534 86),(R Z5557 u90 90),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2733 113),Z6308,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3616,Z7110,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z752 79),(R Z4889 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1944,(R (R Z5751 u96 96) u120 120),Z1944,Z1944⟩,⟨(R u63 Z3024 63),Z6510,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3827,(R Z7350 u116 116),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R Z7569 u99 99),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4955 u87 87) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z5832 u120 120),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z6555 u98 98),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z260,Z4186,(R (R Z7773 u99 99) u116 116),Z260⟩,⟨Z1235,(R Z5102 u90 90),Z1235,Z1235⟩,⟨Z2347,Z6054,Z2347,Z2347⟩,⟨(R u127 Z3255 127),(R Z6756 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4494,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1407,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1407,Z1407⟩,⟨(R u113 Z2529 113),Z6192,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3465,Z6984,Z3465,Z3465⟩⟩,⟨⟨Z694,(R (R (R Z4799 u72 72) u87 87) u90 90),Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5604 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u86 Z2788 86),(R Z6411 u98 98),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3680,(R Z7167 u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3978 u72 72),Z7639,(R u1 Z41 1)⟩,⟨Z917,(R Z4977 u90 90),Z917,Z917⟩,⟨(R Z2134 u106 106),(R Z5943 u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3140 63),(R (R Z6590 u99 99) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4350 u87 87),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1285 u90 90),(R Z5142 u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2363,Z6087,Z2363,Z2363⟩,⟨(R u63 Z3272 63),(R (R Z6819 u68 68) u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4539 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1467,(R (R Z5507 u87 87) u120 120),Z1467,Z1467⟩,⟨(R u49 Z2551 49),(R Z6222 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3522,Z7032,Z3522,Z3522⟩⟩,⟨⟨Z717,(R (R (R Z4823 u72 72) u90 90) u120 120),Z717,Z717⟩,⟨Z1874,Z5678,Z1874,Z1874⟩,⟨(R (R Z2883 u24 24) u40 40),Z6451,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3735,Z7234,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4046 u72 72),Z7665,(R u65 Z126 65)⟩,⟨Z1038,(R Z5010 u96 96),Z1038,Z1038⟩,⟨(R u108 Z2225 108),(R Z5984 u68 68),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3200 u58 58),(R Z6664 u116 116),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4380 u90 90) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1313 u58 58),Z5186,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2394,Z6120,Z2394,Z2394⟩,⟨Z3335,Z6885,Z3335,Z3335⟩⟩,⟨⟨Z603,Z4680,Z603,Z603⟩,⟨Z1504,(R Z5531 u90 90),Z1504,Z1504⟩,⟨(R (R Z2671 u20 20) u36 36),Z6262,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3581,Z7071,Z3581,Z3581⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4853 u72 72) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1922,(R Z5728 u96 96),Z1922,Z1922⟩,⟨(R u113 Z2958 113),(R Z6483 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3774,Z7268,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4110 u120 120),(R Z7720 u116 116),(R u1 Z212 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z5047,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2304,(R (R Z6019 u68 68) u116 116),Z2304,Z2304⟩,⟨(R u63 Z3234 63),(R Z6720 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z459,(R Z4415 u90 90),Z459,Z459⟩,⟨Z1381,(R Z5437 u87 87),Z1381,Z1381⟩,⟨(R Z2477 u44 44),Z6156,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3399,(R Z6922 u98 98),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z656 79),(R Z4739 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5565 u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2744 113),Z6318,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3620,(R Z7118 u98 98),Z3620,Z3620⟩⟩,⟨⟨Z758,(R (R Z4895 u72 72) u120 120),Z758,Z758⟩,⟨Z1958,Z5802,Z1958,Z1958⟩,⟨(R u63 Z3036 63),Z6520,(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3832,(R Z7360 u98 98),Z3832,Z3832⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29911 ok29911)
