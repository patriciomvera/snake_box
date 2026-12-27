import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s27575 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 57349) (lf 57349)) (node (lf 30239724216359) (lf 882810539452432392) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405666967695) (lf 747672308155727880) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846315731) (lf 9002956971651933814852) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033517067) (lf 95667980976156) (lf 5033517067) (lf 5033517067)) (node (lf 4362477609) (lf 1004411578487455764) (lf 4362477609) (lf 4362477609)) (node (lf 134704470319253) (lf 9002758786880050085908) (lf 134704470319253) (lf 134704470319253)) (lf 70926889492573)) (node (node (lf 12013707411) (lf 116560447045686) (lf 12013707411) (lf 12013707411)) (node (lf 8120705081) (lf 1004423674591936554) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218709) (lf 6936777502612443775012) (lf 139103322218709) (lf 139103322218709)) (lf 17249018049)) (node (node (lf 121506572230797) (lf 123158187999296) (lf 121506572230797) (lf 121506572230797)) (node (lf 96718788228421268288241712) (lf 891820484734795844) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892519) (lf 891816085010481200) (lf 1892519) (lf 1892519)) (lf 3440961))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 666609717040283660) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101206735) (lf 1062924286098276360) (lf 15101206735) (lf 15101206735)) (lf 136905641205973)) (node (node (lf 1206980094371930116) (lf 123155772080156) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 3825623061) (lf 1004393987374891044) (lf 3825623061) (lf 3825623061)) (node (lf 999917328870719638) (lf 7231925398996240449556) (lf 999917328870719638) (lf 999917328870719638)) (lf 141304224653533)) (node (node (lf 954848892909928580) (lf 138551351017536) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261800) (lf 129749620613168) (lf 136352328261800) (lf 136352328261800)) (node (lf 1827031) (lf 8117414159328276348964) (lf 1827031) (lf 1827031)) (lf 3326221)) (node (node (lf 8117414155484147122316) (lf 123159530176596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1459221260487139332) (lf 990900776048754758) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7315742795) (lf 990902974870536240) (lf 7315742795) (lf 7315742795)) (lf 3342663))) (node (node (node (lf 13221666949) (lf 117657408552976) (lf 13221666949) (lf 13221666949)) (node (lf 12416524453) (lf 1004411577950584844) (lf 12416524453) (lf 12416524453)) (node (lf 133605361377491) (lf 9002677717688710758412) (lf 133605361377491) (lf 133605361377491)) (lf 16577781975)) (node (node (lf 13892706443) (lf 100066832859176) (lf 13892706443) (lf 13892706443)) (node (lf 7852236821) (lf 1004413778584485924) (lf 7852236821) (lf 7852236821)) (node (lf 67626206978131) (lf 9002857866071852417044) (lf 67626206978131) (lf 67626206978131)) (lf 974943)) (node (node (lf 172041) (lf 138552693194836) (lf 172041) (lf 172041)) (node (lf 9224227824150619963546) (lf 1004423675128807474) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1594336947366314084) (lf 882796790993518630) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3490079)) (node (node (lf 1826971) (lf 8043744299713359953998) (lf 1826971) (lf 1826971)) (node (lf 1035945575865442438) (lf 1099000918584492112) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 138554371817700) (lf 9002839868166017318962) (lf 138554371817700) (lf 138554371817700)) (lf 3277139))) (node (node (node (lf 13356032135) (lf 9150449830861283524624) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122137102) (lf 81370236190740) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135158293) (lf 8117396131735627300876) (lf 64327135158293) (lf 64327135158293)) (lf 8389615707)) (node (node (lf 88520417976457) (lf 8265096200508301541416) (lf 88520417976457) (lf 88520417976457)) (node (lf 100617327796375) (lf 1004403883113906214) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555816989) (lf 7674593222366639472676) (lf 53332555816989) (lf 53332555816989)) (lf 1958079)) (node (node (lf 14698111115) (lf 9150593962542034059310) (lf 14698111115) (lf 14698111115)) (node (lf 105565801365660) (lf 1062972119954849848) (lf 105565801365660) (lf 105565801365660)) (node (lf 2007269) (lf 846774590507466800) (lf 2007269) (lf 2007269)) (lf 3195179)) (node (node (lf 6509830161) (lf 666607518017028104) (lf 6509830161) (lf 6509830161)) (node (lf 129207314800843) (lf 666607514862911496) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449976913) (lf 7305793459875714990136) (lf 7449976913) (lf 7449976913)) (lf 3539297)))) (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (node (lf 100617059377319) (lf 1004411577682149384) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532684431) (lf 8117315064743311228936) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 9003002015344788996178) (lf 2007157) (lf 2007157))) (node (node (lf 13624254603) (lf 113260167282716) (lf 13624254603) (lf 13624254603)) (node (lf 3959873587) (lf 1004417076045676564) (lf 3959873587) (lf 3959873587)) (node (lf 134704470204565) (lf 801722100888240148) (lf 134704470204565) (lf 134704470204565)) (lf 68726792364093)) (node (node (lf 12013756563) (lf 105565599039546) (lf 12013756563) (lf 12013756563)) (node (lf 4362543145) (lf 105015708942384) (lf 4362543145) (lf 4362543145)) (node (lf 1135030266232520916) (lf 8117369123332002562084) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3187075)) (node (node (lf 121506840682645) (lf 9150539929242110165056) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115557171361) (lf 945863686705791044) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577781927) (lf 990895278289027120) (lf 16577781927) (lf 16577781927)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 7084252365015470014480) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061861) (lf 765688908842614796) (lf 31339370061861) (lf 31339370061861)) (node (lf 123159329751184) (lf 9002812823478508863496) (lf 123159329751184) (lf 123159329751184)) (lf 1117027414004498644)) (node (node (lf 702640716170477700) (lf 95668786282536) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7852236851) (lf 860285396368900132) (lf 7852236851) (lf 7852236851)) (node (lf 6510272597) (lf 6936804515414115024916) (lf 6510272597) (lf 6510272597)) (lf 139104664527037)) (node (node (lf 116558702747780) (lf 1785946) (lf 116558702747780) (lf 116558702747780)) (node (lf 94905178124558541550665754) (lf 860288695843356722) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890896033) (lf 8707745998485074772004) (lf 123709890896033) (lf 123709890896033)) (lf 3490065)) (node (node (lf 221207) (lf 123159664394326) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 1099000917913403462) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 1098992666072973360) (lf 16846266603) (lf 16846266603)) (lf 3260747))) (node (node (node (lf 1543577607) (lf 138548129792016) (lf 1543577607) (lf 1543577607)) (node (lf 1342130966160039946) (lf 1004418175020449804) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1089990970819895442) (lf 7674584201973245181964) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 2039929)) (node (node (lf 1187857) (lf 105564391079976) (lf 1187857) (lf 1187857)) (node (lf 11363716799950965997588) (lf 945846088077295652) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 121510733439131) (lf 9002902902068126203924) (lf 121510733439131) (lf 121510733439131)) (lf 2105591)) (node (node (lf 10330428900450144256008) (lf 123159932829786) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 35738222026781) (lf 1004406083345154104) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925351) (lf 1098969576328527910) (lf 1925351) (lf 1925351)) (lf 3227941)) (node (node (lf 1564815) (lf 8265123242996786741326) (lf 1564815) (lf 1564815)) (node (lf 14027382921) (lf 1098993765584724050) (lf 14027382921) (lf 14027382921)) (node (lf 16913375460) (lf 9002857882564526833714) (lf 16913375460) (lf 16913375460)) (lf 3277145))) (node (node (node (lf 9740061023700435124228) (lf 119856431841296) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 855780147877691534) (lf 860288693830090772) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852433477) (lf 6125057704176870785044) (lf 7852433477) (lf 7852433477)) (lf 16980599019)) (node (node (lf 7674566190327676371080) (lf 9298167911833444024360) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9076653869361651925158) (lf 1004411579695415334) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057693) (lf 7674611236765148987428) (lf 68725987057693) (lf 68725987057693)) (lf 1056893)) (node (node (lf 18143888187405) (lf 9298023804341949300790) (lf 18143888187405) (lf 18143888187405)) (node (lf 138551351550108) (lf 882810542942093372) (lf 138551351550108) (lf 138551351550108)) (node (lf 15906676933) (lf 1062947375842476080) (lf 15906676933) (lf 15906676933)) (lf 3162419)) (node (node (lf 15100813469) (lf 1004392885984198664) (lf 15100813469) (lf 15100813469)) (node (lf 128657491869899) (lf 7231790284410349322248) (lf 128657491869899) (lf 128657491869899)) (node (lf 13577380159482921353264) (lf 9002893914660080746552) (lf 13577380159482921353264) (lf 13577380159482921353264)) (lf 3244397)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 819750800968704134) (lf 1004418174752014344) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8781650092566125265038) (lf 801715503818473480) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8121131093)) (node (node (lf 13624369291) (lf 7600842270470639566876) (lf 13624369291) (lf 13624369291)) (node (lf 133603213598867) (lf 990896931314827284) (lf 133603213598867) (lf 133603213598867)) (node (lf 1098995421161226388) (lf 909808493555744788) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 114852675792889672121417788)) (node (node (lf 1220629) (lf 123157785346106) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 107764957872176) (lf 136902151184567) (lf 136902151184567)) (node (lf 1135030266232471708) (lf 7231952429390097743908) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3178761)) (node (node (lf 103914386137229) (lf 116562057658446) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595545760) (lf 1004423676336767044) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892521) (lf 945863679390810160) (lf 1892521) (lf 1892521)) (lf 3260741))) (node (node (node (lf 4630814725) (lf 8264898028930557345808) (lf 4630814725) (lf 4630814725)) (node (lf 10920724719606218145800) (lf 1004400582834143244) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12470512451469814947858) (lf 8707691939896383438856) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 8121147447)) (node (node (lf 85771571798148) (lf 1376296) (lf 85771571798148) (lf 85771571798148)) (node (lf 4094107685) (lf 860290893927120932) (lf 4094107685) (lf 4094107685)) (node (lf 794711) (lf 8117396136133673811988) (lf 794711) (lf 794711)) (lf 9445872513900345131196)) (node (node (lf 12282159251) (lf 116562057658446) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 882810542271004722) (lf 138001394393267) (lf 138001394393267)) (node (lf 9445746397716005126304) (lf 8707800041680603316260) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3424537)) (node (node (lf 1319067) (lf 136354475212896) (lf 1319067) (lf 1319067)) (node (lf 1468229559387742214) (lf 1004423676739420234) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16040943787) (lf 1062970465587003440) (lf 16040943787) (lf 16040943787)) (lf 3457359))) (node (node (node (lf 9597689991) (lf 9150368766067990708240) (lf 9597689991) (lf 9597689991)) (node (lf 129204361715851) (lf 1098983321835044876) (lf 129204361715851) (lf 129204361715851)) (node (lf 5704933445) (lf 882782497342357516) (lf 5704933445) (lf 5704933445)) (lf 13872528070710259515448)) (node (node (lf 44531361882121) (lf 9150449844055423057960) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 1062954526426628132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 8117513229723985657876) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056439)) (node (node (lf 6107389979) (lf 7084369475098456277038) (lf 6107389979) (lf 6107389979)) (node (lf 4362575901) (lf 891817741928415288) (lf 4362575901) (lf 4362575901)) (node (lf 1876069) (lf 828755793683021866) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 270365) (lf 8265123247394833252438) (lf 270365) (lf 270365)) (node (lf 1613961) (lf 1098999263142862940) (lf 1613961) (lf 1613961)) (node (lf 909391) (lf 9002947954557074407474) (lf 909391) (lf 909391)) (lf 3277149))) (node (node (node (lf 11342520453) (lf 7822347307946563190800) (lf 11342520453) (lf 11342520453)) (node (lf 8781505959233624260750) (lf 860290892853379092) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 6936714443421567451156) (lf 51132995510293) (lf 51132995510293)) (lf 16846315707)) (node (node (lf 936836693155217544) (lf 1425454) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1515577) (lf 1098983323579875366) (lf 1515577) (lf 1515577)) (node (lf 105181121531399715726983196) (lf 846766893926055972) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 8658034753)) (node (node (lf 51131384569869) (lf 105565599039546) (lf 51131384569869) (lf 51131384569869)) (node (lf 516143) (lf 909830485197799484) (lf 516143) (lf 516143)) (node (lf 15369543845) (lf 891813885987192880) (lf 15369543845) (lf 15369543845)) (lf 3424567)) (node (node (lf 1008911880453062800) (lf 74773166424072) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1053962173398212746) (lf 6567779555349635563528) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7852679219) (lf 9003002001051137835064) (lf 7852679219) (lf 7852679219)) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652230) (lf 1098983321566609416) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 53331750412305) (lf 909801896485978120) (lf 53331750412305) (lf 53331750412305)) (lf 136905641320661)) (node (node (lf 9887580933094851559428) (lf 113260167282716) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133053390676114) (lf 1098983322371915796) (lf 133053390676114) (lf 133053390676114)) (node (lf 5839151175) (lf 1062930883168043028) (lf 5839151175) (lf 5839151175)) (lf 139105067180221)) (node (node (lf 5704491029) (lf 116561118134336) (lf 5704491029) (lf 5704491029)) (node (lf 1116998273120780456) (lf 114355585286192) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778327) (lf 8707691955289546227748) (lf 778327) (lf 778327)) (lf 3326217)) (node (node (lf 6936696433977169445004) (lf 136353267253326) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 178127595274309) (lf 1099000917779185732) (lf 178127595274309) (lf 178127595274309)) (node (lf 2039977) (lf 936857579513495600) (lf 2039977) (lf 2039977)) (lf 3211591))) (node (node (node (lf 10000375941) (lf 105562780467216) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335497) (lf 846753702135431180) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605092925651) (lf 666609713886167052) (lf 133605092925651) (lf 133605092925651)) (lf 16712130775)) (node (node (lf 9731956871) (lf 123156577386536) (lf 9731956871) (lf 9731956871)) (node (lf 7852204069) (lf 1004410480049553444) (lf 7852204069) (lf 7852204069)) (node (lf 991329) (lf 7453331363877431509012) (lf 991329) (lf 991329)) (lf 9445872510601273245884)) (node (node (lf 14429905047) (lf 117661971955796) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 936846585403932722) (lf 138001260109995) (lf 138001260109995)) (node (lf 942181) (lf 9003074047650059616292) (lf 942181) (lf 942181)) (lf 3490077)) (node (node (lf 1826977) (lf 8043735292514105196622) (lf 1826977) (lf 1826977)) (node (lf 13893165191) (lf 945870277333106768) (lf 13893165191) (lf 13893165191)) (node (lf 9224444023324234301610) (lf 7231952437086679138354) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244369))) (node (node (node (lf 11208351879) (lf 105562780467216) (lf 11208351879) (lf 11208351879)) (node (lf 128654538793098) (lf 1004392886789505044) (lf 128654538793098) (lf 128654538793098)) (node (lf 64327672045651) (lf 9002812825677532119052) (lf 64327672045651) (lf 64327672045651)) (lf 17249018101)) (node (node (lf 82209907429036952849072136) (lf 136350717116456) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135802102669491) (lf 1098968476817285156) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 747687701318516772) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2023663)) (node (node (lf 14698127515) (lf 9150449847353957941294) (lf 14698127515) (lf 14698127515)) (node (lf 106115557187741) (lf 1004418177973239864) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852564549) (lf 990885382684278826) (lf 7852564549) (lf 7852564549)) (lf 3424553)) (node (node (lf 270353) (lf 122606687084582) (lf 270353) (lf 270353)) (node (lf 1486237360290619402) (lf 6789032397843495747592) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16040911055) (lf 7231970454783723536440) (lf 16040911055) (lf 16040911055)) (lf 3440993))) (node (node (node (lf 1006739467) (lf 8265105194513416765456) (lf 1006739467) (lf 1006739467)) (node (lf 35737416622097) (lf 882786897200971796) (lf 35737416622097) (lf 35737416622097)) (node (lf 134705007206611) (lf 8707601874500905631764) (lf 134705007206611) (lf 134705007206611)) (lf 2072701)) (node (node (lf 5570256915) (lf 136351119769646) (lf 5570256915) (lf 5570256915)) (node (lf 4362543159) (lf 882810541734133802) (lf 4362543159) (lf 4362543159)) (node (lf 123709890977949) (lf 990882084149395492) (lf 123709890977949) (lf 123709890977949)) (lf 17249050873)) (node (node (lf 85837127663781805736230924) (lf 9150566947541339553850) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564847) (lf 1004418178241675324) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 990893079265738800) (lf 6912794663) (lf 6912794663)) (lf 3506491)) (node (node (lf 15302197413) (lf 860288693024784392) (lf 15302197413) (lf 15302197413)) (node (lf 114912858300615) (lf 7674584199774221926408) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443662547) (lf 9002947960054632546364) (lf 16443662547) (lf 16443662547)) (lf 3482023))))) (node (node (node (node (node (lf 90117) (lf 3309941) (lf 90117) (lf 90117)) (node (lf 56628540153895) (lf 882780300131205128) (lf 56628540153895) (lf 56628540153895)) (node (lf 131405532717255) (lf 6789149491433807593480) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315699) (lf 9003002007648207601732) (lf 16846315699) (lf 16846315699))) (node (node (lf 9597722763) (lf 102265050841116) (lf 9597722763) (lf 9597722763)) (node (lf 3288670225) (lf 909808494965243924) (lf 3288670225) (lf 3288670225)) (node (lf 134705007206597) (lf 765693303735009300) (lf 134705007206597) (lf 134705007206597)) (lf 68727329366109)) (node (node (lf 14161191059) (lf 117659958689846) (lf 14161191059) (lf 14161191059)) (node (lf 466985) (lf 1062942977796333610) (lf 466985) (lf 466985)) (node (lf 123709890928797) (lf 7231925407792333471780) (lf 123709890928797) (lf 123709890928797)) (lf 17248821441)) (node (node (lf 121508719730843) (lf 136352327729216) (lf 121508719730843) (lf 121508719730843)) (node (lf 96718788228421268288241696) (lf 1004411581708681284) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 909830483788398640) (lf 16040911047) (lf 16040911047)) (lf 3473729))) (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061863) (lf 860277698176778252) (lf 31339370061863) (lf 31339370061863)) (node (lf 14027448465) (lf 1098953083654111240) (lf 14027448465) (lf 14027448465)) (lf 9298276040563618513108)) (node (node (lf 86321394720907) (lf 136349911810076) (lf 86321394720907) (lf 86321394720907)) (node (lf 7852204083) (lf 860280998322323492) (lf 7852204083) (lf 7852204083)) (node (lf 1108007568553951382) (lf 7305712375291212873748) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304224653501)) (node (node (lf 116558702747794) (lf 1687630) (lf 116558702747794) (lf 116558702747794)) (node (lf 1531963) (lf 134153237332016) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 8707709969688055742500) (lf 1827023) (lf 1827023)) (lf 3375377)) (node (node (lf 8117414157133615890572) (lf 136353669906516) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15369674949) (lf 1004423676470984774) (lf 15369674949) (lf 15369674949)) (node (lf 7315742763) (lf 945870276460675120) (lf 7315742763) (lf 7315742763)) (lf 3162443))) (node (node (node (lf 13221798021) (lf 119856431841296) (lf 13221798021) (lf 13221798021)) (node (lf 11342749833) (lf 909804096918732812) (lf 11342749833) (lf 11342749833)) (node (lf 1089990970954121427) (lf 738667307924226060) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 16577781943)) (node (node (lf 11745222791) (lf 7600878305864728363048) (lf 11745222791) (lf 11745222791)) (node (lf 7852040213) (lf 936838888822538276) (lf 7852040213) (lf 7852040213)) (node (lf 104576584825608357357895706) (lf 7748515297854340235284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 909407)) (node (node (lf 466965) (lf 119861129461846) (lf 466965) (lf 466965)) (node (lf 9224227823600260169882) (lf 1098983324385181746) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892581) (lf 936839987327270950) (lf 1892581) (lf 1892581)) (lf 3522847)) (node (node (lf 1237135) (lf 8265105228598277226574) (lf 1237135) (lf 1237135)) (node (lf 14027382981) (lf 1004423677276291154) (lf 14027382981) (lf 14027382981)) (node (lf 15906717924) (lf 7231970451485188653106) (lf 15906717924) (lf 15906717924)) (lf 3293523))) (node (node (node (lf 7305658333200028598407) (lf 113259361976336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384971431) (lf 122605479002132) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241820741) (lf 7231970430594467725324) (lf 6241820741) (lf 6241820741)) (lf 8389615675)) (node (node (lf 114908697043081) (lf 8265105207707556298792) (lf 114908697043081) (lf 114908697043081)) (node (lf 135801968418983) (lf 1004406082137194534) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398294557) (lf 8117315080136474017828) (lf 51133398294557) (lf 51133398294557)) (lf 1827007)) (node (node (lf 14698373275) (lf 105565330604086) (lf 14698373275) (lf 14698373275)) (node (lf 138551351550138) (lf 1098983324787834936) (lf 138551351550138) (lf 138551351550138)) (node (lf 1876165) (lf 882803388063301680) (lf 1876165) (lf 1876165)) (lf 3309867)) (node (node (lf 6510092321) (lf 1004384089891045384) (lf 6510092321) (lf 6510092321)) (node (lf 120410416439435) (lf 6567707497755597504520) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315529777) (lf 7748515317645549535288) (lf 7315529777) (lf 7315529777)) (lf 3162467)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 100616656707719) (lf 909801897895477256) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092566125297862) (lf 9002758780282980319240) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8389566579)) (node (node (lf 11476787339) (lf 116558702215196) (lf 11476787339) (lf 11476787339)) (node (lf 11289920815357227327506) (lf 945860935041040404) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 1098999269653364932) (lf 828743699055116308) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 114852675792889672658419804)) (node (node (lf 14161240211) (lf 1523770) (lf 14161240211) (lf 14161240211)) (node (lf 8120705081) (lf 122607894986800) (lf 8120705081) (lf 8120705081)) (node (lf 1008927827197329564) (lf 8707664933691781955620) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3219847)) (node (node (lf 103914654638221) (lf 8265105220901695832128) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197728441) (lf 945863680263340100) (lf 141300197728441) (lf 141300197728441)) (node (lf 15503777959) (lf 1062952873400696880) (lf 15503777959) (lf 15503777959)) (lf 3178821))) (node (node (node (lf 4630618117) (lf 7822122127965194256400) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 105012756086796) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728595) (lf 7231952413996934955016) (lf 1728595) (lf 1728595)) (lf 1135041812513980628)) (node (node (lf 79174300680324) (lf 100066832859176) (lf 79174300680324) (lf 79174300680324)) (node (lf 3422855189) (lf 1004400584444756004) (lf 3422855189) (lf 3422855189)) (node (lf 8120885333) (lf 7231952420594004721684) (lf 8120885333) (lf 8120885333)) (lf 139104664395965)) (node (node (lf 450583) (lf 1835104) (lf 450583) (lf 450583)) (node (lf 94905178124558541550600218) (lf 1004403883919212594) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214564942032) (lf 9002893903664964468772) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522833)) (node (node (lf 778267) (lf 136353804124246) (lf 778267) (lf 778267)) (node (lf 1468229559387799623) (lf 936859779543466058) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 15906726091) (lf 990907372917112880) (lf 15906726091) (lf 15906726091)) (lf 3293515))) (node (node (node (lf 2617319431) (lf 6715398548333900709904) (lf 2617319431) (lf 2617319431)) (node (lf 1342130966965346314) (lf 990868890211549196) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1089990970954113170) (lf 9002749775282748817420) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 8121147509)) (node (node (lf 9346855575561) (lf 7600923341861002149928) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 1004418176631062564) (lf 1499191) (lf 1499191)) (node (lf 138003542139083) (lf 9002920916466635718676) (lf 138003542139083) (lf 138003542139083)) (lf 2105583)) (node (node (lf 1269787) (lf 136354475212896) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 882810542673657912) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990887) (lf 9002812839971183280166) (lf 1990887) (lf 1990887)) (lf 3260709)) (node (node (lf 1826959) (lf 9150593980134220103758) (lf 1826959) (lf 1826959)) (node (lf 1630345) (lf 1099000918718709842) (lf 1630345) (lf 1630345)) (node (lf 1957999) (lf 9002893911361545863218) (lf 1957999) (lf 1957999)) (lf 3391835))) (node (node (node (lf 9731907719) (lf 123154966773776) (lf 9731907719) (lf 9731907719)) (node (lf 1071961176664260774) (lf 828743701672427540) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5704818709) (lf 738671705970737172) (lf 5704818709) (lf 5704818709)) (lf 16980599003)) (node (node (lf 936828446616682632) (lf 100067235512366) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651925142) (lf 936839988334166054) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718556701) (lf 8707628904894762926116) (lf 68725718556701) (lf 68725718556701)) (lf 8658067553)) (node (node (lf 33537050976269) (lf 117659958689846) (lf 33537050976269) (lf 33537050976269)) (node (lf 532543) (lf 882808887433527356) (lf 532543) (lf 532543)) (node (lf 15906676901) (lf 1098976173398310960) (lf 15906676901) (lf 15906676901)) (lf 3391797)) (node (node (lf 12953329809) (lf 747672311309844488) (lf 12953329809) (lf 12953329809)) (node (lf 119860593516682) (lf 9002677715489687502856) (lf 119860593516682) (lf 119860593516682)) (node (lf 1657395038999150640) (lf 9002947957855609290808) (lf 1657395038999150640) (lf 1657395038999150640)) (lf 3260781)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 1035927981531660455) (lf 990866691188293640) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8781650092016033906830) (lf 828737101985349640) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8389566549)) (node (node (lf 13624500363) (lf 7822284264148849655836) (lf 13624500363) (lf 13624500363)) (node (lf 102266796662930) (lf 990873288258060308) (lf 102266796662930) (lf 102266796662930)) (node (lf 9003002017000365523092) (lf 936830091722620948) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139105067245805)) (node (node (lf 237589) (lf 138550948364346) (lf 237589) (lf 237589)) (node (lf 136901614297257) (lf 107758515421232) (lf 136901614297257) (lf 136901614297257)) (node (lf 1826911) (lf 7305739405685070168100) (lf 1826911) (lf 1826911)) (lf 3211529)) (node (node (lf 121506572181645) (lf 117661569302606) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231151776) (lf 1062957271447494724) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 2040037) (lf 990899676335603760) (lf 2040037) (lf 2040037)) (lf 3293509))) (node (node (node (lf 9463472261) (lf 95667175669776) (lf 9463472261) (lf 9463472261)) (node (lf 10920724719606218129416) (lf 860288693293219852) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 12470512453668838203410) (lf 9002839845076273135624) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 7986667575)) (node (node (lf 3154255887) (lf 113260972589096) (lf 3154255887) (lf 3154255887)) (node (lf 4094107669) (lf 1004406082002976804) (lf 4094107669) (lf 4094107669)) (node (lf 991319) (lf 8707691946493453205524) (lf 991319) (lf 991319)) (lf 9445872513900345000124)) (node (node (lf 14429642899) (lf 117661569302606) (lf 14429642899) (lf 14429642899)) (node (lf 103916399583387) (lf 882803389875388466) (lf 103916399583387) (lf 103916399583387)) (node (lf 1153045214564843680) (lf 9002947946860493013028) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3375389)) (node (node (lf 1319063) (lf 138553498501216) (lf 1319063) (lf 1319063)) (node (lf 12027736550504854511622) (lf 1062960569982378058) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16846250187) (lf 1098999263142838320) (lf 16846250187) (lf 16846250187)) (lf 3539279))) (node (node (node (lf 10134560903) (lf 7084369458605781860368) (lf 10134560903) (lf 10134560903)) (node (lf 129205167022219) (lf 1098955282677751820) (lf 129205167022219) (lf 129205167022219)) (node (lf 7852433491) (lf 936825693676109836) (lf 7852433491) (lf 7852433491)) (lf 16712130805)) (node (node (lf 44533509398541) (lf 9298023796645367906344) (lf 44533509398541) (lf 44533509398541)) (node (lf 93696104730989123407757334) (lf 1062939679261450276) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 9002956945263654748180) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056431)) (node (node (lf 10537361555) (lf 105564793733166) (lf 10537361555) (lf 10537361555)) (node (lf 8389140541) (lf 1004411580903374904) (lf 8389140541) (lf 8389140541)) (node (lf 7852630117) (lf 846770192460939306) (lf 7852630117) (lf 7852630117)) (lf 3211559)) (node (node (lf 2214830097) (lf 9150593984532266614870) (lf 2214830097) (lf 2214830097)) (node (lf 1712265) (lf 1099000919389798492) (lf 1712265) (lf 1712265)) (node (lf 909359) (lf 9002956961756329164850) (lf 909359) (lf 909359)) (lf 3318163))) (node (node (node (lf 11342585993) (lf 9150512881256066826256) (lf 11342585993) (lf 11342585993)) (node (lf 35737416622121) (lf 846758100181942292) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327672045589) (lf 7231862348601457147924) (lf 64327672045589) (lf 64327672045589)) (lf 16846250203)) (node (node (lf 1204243) (lf 116559910174766) (lf 1204243) (lf 1204243)) (node (lf 4362543159) (lf 1098969576328912934) (lf 4362543159) (lf 4362543159)) (node (lf 12839492374438441811996) (lf 882795691481890852) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 1056865)) (node (node (lf 85835946946058649289785356) (lf 116560715481146) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1581247) (lf 1004413780195098684) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 909828284765110320) (lf 1892455) (lf 1892455)) (lf 3473719)) (node (node (lf 1351717) (lf 122604673695752) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 6789140484234552836104) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 7748515319844572790844) (lf 7718199347) (lf 7718199347)) (lf 3375473)))) (node (node (node (node (lf 80273610948740) (lf 3539325) (lf 80273610948740) (lf 80273610948740)) (node (lf 1384489) (lf 1098953083654496264) (lf 1384489) (lf 1384489)) (node (lf 5436465169) (lf 936823494652854280) (lf 5436465169) (lf 5436465169)) (lf 139104664576213)) (node (node (lf 1206973497100812292) (lf 116558702215196) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1089973376620322962) (lf 1098959680724262932) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 7986667603) (lf 1098959680723877908) (lf 7986667603) (lf 7986667603)) (lf 139105067049149)) (node (node (lf 117108525670547) (lf 117660629778496) (lf 117108525670547) (lf 117108525670547)) (node (lf 136352328261814) (lf 120959097602096) (lf 136352328261814) (lf 136352328261814)) (node (lf 778319) (lf 9002839860469435924516) (lf 778319) (lf 778319)) (lf 3178765)) (node (node (lf 8117288054694580748428) (lf 138552290541646) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 178126521409540) (lf 909835982755938374) (lf 178126521409540) (lf 178126521409540)) (node (lf 136354878750888) (lf 990900775847247920) (lf 136354878750888) (lf 136354878750888)) (lf 3227975))) (node (node (node (lf 11074117765) (lf 1179664) (lf 11074117765) (lf 11074117765)) (node (lf 12416524455) (lf 1004406080392364044) (lf 12416524455) (lf 12416524455)) (node (lf 118211795902611) (lf 6789068428839538032652) (lf 118211795902611) (lf 118211795902611)) (lf 16712130743)) (node (node (lf 11745239183) (lf 136350717116456) (lf 11745239183) (lf 11745239183)) (node (lf 7852204053) (lf 1004411579561197604) (lf 7852204053) (lf 7852204053)) (node (lf 1549304248956272724) (lf 7674692292762348781588) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 1056863)) (node (node (lf 963870385950048390) (lf 119860995244116) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7010609527555859234970) (lf 1004417078058942514) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876647) (lf 801731996492890150) (lf 876647) (lf 876647)) (lf 3522845)) (node (node (lf 1269911) (lf 8265096221399022469198) (lf 1269911) (lf 1269911)) (node (lf 15503909063) (lf 990906273606893648) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 7674674294856513683506) (lf 1941613) (lf 1941613)) (lf 3162451))) (node (node (node (lf 13355835527) (lf 7822284257551779889168) (lf 13355835527) (lf 13355835527)) (node (lf 128655344099466) (lf 860278798225293332) (lf 128655344099466) (lf 128655344099466)) (node (lf 51132995624981) (lf 6936804511016068513804) (lf 51132995624981) (lf 51132995624981)) (lf 16712114361)) (node (node (lf 82209907429036952849055752) (lf 7822347321140702724136) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 101717107859607) (lf 1099000915631702052) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 6789149506826970382372) (lf 1810525) (lf 1810525)) (lf 2023647)) (node (node (lf 12550627475) (lf 9150512897748741242926) (lf 12550627475) (lf 12550627475)) (node (lf 139101174472891) (lf 990896933730746424) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852564517) (lf 1062942977795948586) (lf 7852564517) (lf 7852564517)) (lf 3457321)) (node (node (lf 532513) (lf 122607492390962) (lf 532513) (lf 532513)) (node (lf 1486246156383641610) (lf 7231754255613330292744) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16040911023) (lf 7674692312553558081592) (lf 16040911023) (lf 16040911023)) (lf 3473761))) (node (node (node (lf 1812045835) (lf 8265123208911926280208) (lf 1812045835) (lf 1812045835)) (node (lf 4362477615) (lf 1004410478975811604) (lf 4362477615) (lf 4362477615)) (node (lf 121510330785941) (lf 9002749779680795328532) (lf 121510330785941) (lf 121510330785941)) (lf 68727732084845)) (node (node (lf 5570453523) (lf 138550143057966) (lf 5570453523) (lf 5570453523)) (node (lf 3825655849) (lf 882798991828877354) (lf 3825655849) (lf 3825655849)) (node (lf 139103053766869) (lf 1062939679261065252) (lf 139103053766869) (lf 139103053766869)) (lf 17249050849)) (node (node (lf 86322065875085) (lf 113262583201856) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 1062952873400983612) (lf 1581121) (lf 1581121)) (node (lf 1958119) (lf 1062950674377408560) (lf 1958119) (lf 1958119)) (lf 3350935)) (node (node (lf 125355601207428) (lf 828737104602660872) (lf 125355601207428) (lf 125355601207428)) (node (lf 131405666967755) (lf 8117306057544056471560) (lf 131405666967755) (lf 131405666967755)) (node (lf 16443662515) (lf 9002956967253887303740) (lf 16443662515) (lf 16443662515)) (lf 3506545))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 10847144907794660253702) (lf 1004410478170505224) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 113813078204559) (lf 7231871349203642138632) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 9003074065242245660740) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403029131) (lf 105563585773596) (lf 10403029131) (lf 10403029131)) (node (lf 4362477585) (lf 1004413777510744084) (lf 4362477585) (lf 4362477585)) (node (lf 121510330671253) (lf 6936741465019331723284) (lf 121510330671253) (lf 121510330671253)) (lf 68727329366077)) (node (node (lf 12013723795) (lf 123157516910646) (lf 12013723795) (lf 12013723795)) (node (lf 8120639529) (lf 1099000916034355242) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218653) (lf 7305712384087305895972) (lf 139103322218653) (lf 139103322218653)) (lf 1157563659344150720)) (node (node (lf 88521223348365) (lf 7896134310629814681664) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288176160) (lf 909834883244310596) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911015) (lf 936852081955274800) (lf 16040911015) (lf 16040911015)) (lf 3506497))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 738667311078342668) (lf 26940786663433) (lf 26940786663433)) (node (lf 123709085573265) (lf 6789203534629336137736) (lf 123709085573265) (lf 123709085573265)) (lf 1135043461982863588)) (node (node (lf 86321394720901) (lf 7822347314543632957468) (lf 86321394720901) (lf 86321394720901)) (node (lf 4094058533) (lf 105014366699556) (lf 4094058533) (lf 4094058533)) (node (lf 1108007568553853078) (lf 7674647256766074994708) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141304224522429)) (node (node (lf 116558232961156) (lf 1736788) (lf 116558232961156) (lf 116558232961156)) (node (lf 33539064487979) (lf 134148203995184) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321745) (lf 9002857874867945439268) (lf 6510321745) (lf 6510321745)) (lf 3408145)) (node (node (lf 270363) (lf 138552693194836) (lf 270363) (lf 270363)) (node (lf 14295801989) (lf 1062958370959122502) (lf 14295801989) (lf 14295801989)) (node (lf 7181262891) (lf 990906273405468720) (lf 7181262891) (lf 7181262891)) (lf 3195211))) (node (node (node (lf 7231862348606289805445) (lf 123154966773776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416524425) (lf 936825694683004940) (lf 12416524425) (lf 12416524425)) (node (lf 981902380739747986) (lf 6789140486433576091660) (lf 981902380739747986) (lf 981902380739747986)) (lf 16577650871)) (node (node (lf 13892706439) (lf 9150404808059149271080) (lf 13892706439) (lf 13892706439)) (node (lf 11363716799950966112276) (lf 1004417077119418404) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 121510733439179) (lf 8117450179329202356244) (lf 121510733439179) (lf 121510733439179)) (lf 115457138689183988937637950)) (node (node (lf 270345) (lf 123159664394326) (lf 270345) (lf 270345)) (node (lf 1548349) (lf 1098976173398679602) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 990883183661023270) (lf 1925349) (lf 1925349)) (lf 3178789)) (node (node (lf 1564823) (lf 9150548944137946316878) (lf 1564823) (lf 1564823)) (node (lf 1630405) (lf 1062964968028889170) (lf 1630405) (lf 1630405)) (node (lf 16913375466) (lf 7674692309255023198258) (lf 16913375466) (lf 16913375466)) (lf 3178841))) (node (node (node (lf 1122313) (lf 116557896908816) (lf 1122313) (lf 1122313)) (node (lf 131403384971407) (lf 860285395295158292) (lf 131403384971407) (lf 131403384971407)) (node (lf 7852499029) (lf 7674692288364302270476) (lf 7852499029) (lf 7852499029)) (lf 8255135803)) (node (node (lf 114909770817677) (lf 9150548923247225389096) (lf 114909770817677) (lf 114909770817677)) (node (lf 135801968320663) (lf 882796792805621798) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718605853) (lf 8707610890496253411364) (lf 68725718605853) (lf 68725718605853)) (lf 9445859000902036996286)) (node (node (lf 1286173) (lf 7822284278442500816950) (lf 1286173) (lf 1286173)) (node (lf 1135012671898730652) (lf 1098979471933562936) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876133) (lf 936846584397054000) (lf 1876133) (lf 1876133)) (lf 3326251)) (node (node (lf 10805813393) (lf 860277697908342792) (lf 10805813393) (lf 10805813393)) (node (lf 129206509461643) (lf 6789068426640514777096) (lf 129206509461643) (lf 129206509461643)) (node (lf 1657395038999380048) (lf 8117450199120411656248) (lf 1657395038999380048) (lf 1657395038999380048)) (lf 3342691)))) (node (node (node (node (lf 1161938600137375748) (lf 3473785) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 127005875364007) (lf 936823495659749384) (lf 127005875364007) (lf 127005875364007)) (node (lf 8191291231262545068174) (lf 765686706665242632) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68727597867093)) (node (node (lf 13624270987) (lf 123155772080156) (lf 13624270987) (lf 13624270987)) (node (lf 102816619585683) (lf 945837291984273428) (lf 102816619585683) (lf 102816619585683)) (node (lf 990909030104334484) (lf 846758097833033748) (lf 990909030104334484) (lf 990909030104334484)) (lf 114852675792889672658419772)) (node (node (lf 14161436819) (lf 113262180548666) (lf 14161436819) (lf 14161436819)) (node (lf 8120639529) (lf 105015977410608) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811344028) (lf 9002812838871671652388) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3285391)) (node (node (lf 121506840682637) (lf 9150548936441364922432) (lf 121506840682637) (lf 121506840682637)) (node (lf 869299194305118368) (lf 1004418178778546244) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2040039) (lf 1098981670956531760) (lf 2040039) (lf 2040039)) (lf 3195205))) (node (node (node (lf 2483200005) (lf 92368640737296) (lf 2483200005) (lf 2483200005)) (node (lf 31338833158153) (lf 76972189679628) (lf 31338833158153) (lf 31338833158153)) (node (lf 12470512453668972429395) (lf 7453313342881852227592) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 1135043461982748884)) (node (node (lf 85771571798154) (lf 102265856147496) (lf 85771571798154) (lf 85771571798154)) (node (lf 7852154917) (lf 860288694903832612) (lf 7852154917) (lf 7852154917)) (node (lf 712789) (lf 7674674278363839266836) (lf 712789) (lf 712789)) (lf 139104127525053)) (node (node (lf 712727) (lf 2031736) (lf 712727) (lf 712727)) (node (lf 103916399648939) (lf 860290894866645042) (lf 103916399648939) (lf 103916399648939)) (node (lf 1013431976714698912) (lf 9002902910864219226148) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375385)) (node (node (lf 778255) (lf 138552827412566) (lf 778255) (lf 778255)) (node (lf 1468220762757849094) (lf 945866978798223434) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 15906726059) (lf 1062964968028782640) (lf 15906726059) (lf 15906726059)) (lf 3342667))) (node (node (node (lf 4764803079) (lf 7822203192758487072784) (lf 4764803079) (lf 4764803079)) (node (lf 102816082649227) (lf 1004423672578670604) (lf 102816082649227) (lf 102816082649227)) (node (lf 1744981) (lf 828739301008605196) (lf 1744981) (lf 1744981)) (lf 8658034805)) (node (node (lf 18143082815497) (lf 7896071247040891846696) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339772796967) (lf 990896932388569124) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855819) (lf 8117504222524730900500) (lf 138003407855819) (lf 138003407855819)) (lf 2105567)) (node (node (lf 3959660571) (lf 138553498501216) (lf 3959660571) (lf 3959660571)) (node (lf 8389107771) (lf 882806688410271800) (lf 8389107771) (lf 8389107771)) (node (lf 1990891) (lf 7674674288259443916838) (lf 1990891) (lf 1990891)) (lf 3309861)) (node (node (lf 8191210140627507527822) (lf 8265105231896812109908) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1712325) (lf 1062970465587028060) (lf 1712325) (lf 1712325)) (node (lf 909419) (lf 9002902918560800620594) (lf 909419) (lf 909419)) (lf 3178845))) (node (node (node (lf 11342520455) (lf 136349106503696) (lf 11342520455) (lf 11342520455)) (node (lf 1071961176664260750) (lf 1004403881905946644) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852433429) (lf 6567779561946705330196) (lf 7852433429) (lf 7852433429)) (lf 16980598971)) (node (node (lf 936836693155233932) (lf 102266258800686) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9076653869361651826838) (lf 1004418176765280294) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839492374438441861204) (lf 801730896981262372) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8658067521)) (node (node (lf 51129237020685) (lf 123157516910646) (lf 51129237020685) (lf 51129237020685)) (node (lf 516155) (lf 1004410481660166204) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 846777889042399280) (lf 16443547845) (lf 16443547845)) (lf 3424565)) (node (node (lf 15100813457) (lf 1004393985495842824) (lf 15100813457) (lf 15100813457)) (node (lf 128656686538890) (lf 6125057697579801018376) (lf 128656686538890) (lf 128656686538890)) (node (lf 1990771) (lf 8117513249515194957880) (lf 1990771) (lf 1990771)) (lf 3309933)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 1035923583082487942) (lf 1004423672310235144) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1712209) (lf 846751500763267080) (lf 1712209) (lf 1712209)) (lf 112434676557187077582389332)) (node (node (lf 7453250302387237781643) (lf 7896071240443822080028) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133053390700723) (lf 1004423673115541524) (lf 133053390700723) (lf 133053390700723)) (node (lf 1098999269653250196) (lf 945837291111579668) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 139105067245757)) (node (node (lf 5704491029) (lf 1572928) (lf 5704491029) (lf 5704491029)) (node (lf 136902151184553) (lf 114354578513968) (lf 136902151184553) (lf 136902151184553)) (node (lf 794719) (lf 7674674287159932289060) (lf 794719) (lf 794719)) (lf 3227913)) (node (node (lf 121508719730837) (lf 119860592590926) (lf 121508719730837) (lf 121508719730837)) (node (lf 1153027620231119008) (lf 1098986074036666436) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16711983273) (lf 1062957271447273520) (lf 16711983273) (lf 16711983273)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 100065222246416) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335525) (lf 828739303625916428) (lf 101716168335525) (lf 101716168335525)) (node (lf 12470512453668972421138) (lf 7231970428395444469768) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 16712130803)) (node (node (lf 5301739535) (lf 116559507521576) (lf 5301739535) (lf 5301739535)) (node (lf 7852236857) (lf 882810541331480612) (lf 7852236857) (lf 7852236857)) (node (lf 794709) (lf 9002839851673342902292) (lf 794709) (lf 794709)) (lf 9445872513899808129212)) (node (node (lf 12282159239) (lf 123159127523406) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393259) (lf 1004410480989077554) (lf 138001394393259) (lf 138001394393259)) (node (lf 843877) (lf 9002956954059747770404) (lf 843877) (lf 843877)) (lf 3391773)) (node (node (lf 1319055) (lf 138555109113976) (lf 1319055) (lf 1319055)) (node (lf 14430101703) (lf 1098989367538212938) (lf 14430101703) (lf 14430101703)) (node (lf 16846250155) (lf 1099008059235991600) (lf 16846250155) (lf 16846250155)) (lf 3178833))) (node (node (node (lf 11208302727) (lf 100065222246416) (lf 11208302727) (lf 11208302727)) (node (lf 102266259726474) (lf 1099000914021089292) (lf 102266259726474) (lf 102266259726474)) (node (lf 5704933397) (lf 990868890009862156) (lf 5704933397) (lf 5704933397)) (lf 136905775554745)) (node (node (lf 44533509398537) (lf 113260972589096) (lf 44533509398537) (lf 44533509398537)) (node (lf 101717107957927) (lf 1062972118612672548) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 9003001981259928535060) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056415)) (node (node (lf 10537361547) (lf 7822284274044454305838) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 936849883938816056) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 882798990016774186) (lf 7315693637) (lf 7315693637)) (lf 3309863)) (node (node (lf 4362346525) (lf 9298167937122211463254) (lf 4362346525) (lf 4362346525)) (node (lf 114362498449544) (lf 1099008059235991647) (lf 114362498449544) (lf 114362498449544)) (node (lf 16040943823) (lf 9003001997752602951730) (lf 16040943823) (lf 16040943823)) (lf 3375457))) (node (node (node (lf 756683911430455428) (lf 7896161305839299887120) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941189333009) (lf 1004406080929234964) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327135043605) (lf 7305649324896429572116) (lf 64327135043605) (lf 64327135043605)) (lf 16846250171)) (node (node (lf 1543675923) (lf 119858445107246) (lf 1543675923) (lf 1543675923)) (node (lf 466999) (lf 1099000915765919782) (lf 466999) (lf 466999)) (node (lf 123709890978005) (lf 891802890870849572) (lf 123709890978005) (lf 123709890978005)) (lf 1056833)) (node (node (lf 85837127663781805736280084) (lf 117660227125306) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 936852082962071612) (lf 1564859) (lf 1564859)) (node (lf 7449927751) (lf 936849882931986480) (lf 7449927751) (lf 7449927751)) (lf 3359035)) (node (node (lf 2751766533) (lf 860285394489851912) (lf 2751766533) (lf 2751766533)) (node (lf 44535523139655) (lf 6936714436824497684488) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 9002893916859104002108) (lf 16577896691) (lf 16577896691)) (lf 3408241)))) (node (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 1099000913752653832) (lf 26940786663461) (lf 26940786663461)) (node (lf 6510223377) (lf 945830694041813000) (lf 6510223377) (lf 6510223377)) (lf 139104933028069)) (node (node (lf 1206980094371930122) (lf 117658213859356) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 4094107699) (lf 1099000914557960212) (lf 4094107699) (lf 4094107699)) (node (lf 135804116164807) (lf 6789203541226405904404) (lf 135804116164807) (lf 135804116164807)) (lf 141304224719085)) (node (node (lf 117108525670533) (lf 123158187999296) (lf 117108525670533) (lf 117108525670533)) (node (lf 136351858475176) (lf 120952655151152) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843423) (lf 7231970443788607258660) (lf 1843423) (lf 1843423)) (lf 3244301)) (node (node (lf 8117414157133615939732) (lf 117661971955796) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 178127595151364) (lf 936857580520210502) (lf 178127595151364) (lf 178127595151364)) (node (lf 7449976939) (lf 1062958370958917680) (lf 7449976939) (lf 7449976939)) (lf 3260743))) (node (node (node (lf 13221601413) (lf 113259361976336) (lf 13221601413) (lf 13221601413)) (node (lf 11342766217) (lf 882782499154460684) (lf 11342766217) (lf 11342766217)) (node (lf 133605361361107) (lf 6936642381429482881036) (lf 133605361361107) (lf 133605361361107)) (lf 16577880279)) (node (node (lf 13892722831) (lf 138549740404776) (lf 13892722831) (lf 13892722831)) (node (lf 4093943829) (lf 909832139095752740) (lf 4093943829) (lf 4093943829)) (node (lf 1794139) (lf 8117414150532183326740) (lf 1794139) (lf 1794139)) (lf 1007735)) (node (node (lf 188425) (lf 123159530176596) (lf 188425) (lf 188425)) (node (lf 9224227824150620029098) (lf 945860937054306354) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942183) (lf 828753594659766310) (lf 942183) (lf 942183)) (lf 3359007)) (node (node (lf 1269903) (lf 9150539936938691559502) (lf 1269903) (lf 1269903)) (node (lf 14430036103) (lf 1004423677142073424) (lf 14430036103) (lf 14430036103)) (node (lf 1639378441399517284) (lf 8117396152626348228658) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3195219))) (node (node (node (lf 11208417415) (lf 7896071233846752313360) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 1004393986301149204) (lf 1433647) (lf 1433647)) (node (lf 64327135158341) (lf 7231952416195958210572) (lf 64327135158341) (lf 64327135158341)) (lf 17249018041)) (node (node (lf 79724190736521) (lf 8265069178910537269288) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669479) (lf 860285396503117862) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555817045) (lf 6936723459416915230756) (lf 53332555817045) (lf 53332555817045)) (lf 2023615)) (node (node (lf 14698111123) (lf 8265105211006091182126) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021021) (lf 1004423675531460664) (lf 139100906021021) (lf 139100906021021)) (node (lf 6778560549) (lf 9002812842170206535722) (lf 6778560549) (lf 6778560549)) (lf 3522857)) (node (node (lf 794657) (lf 630578720997998600) (lf 794657) (lf 794657)) (node (lf 1486246157188947978) (lf 6051198663690790535176) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16040714415) (lf 8117414170323392626744) (lf 16040714415) (lf 16040714415)) (lf 3490145))) (node (node (node (lf 2885787659) (lf 9150593946049359642640) (lf 2885787659) (lf 2885787659)) (node (lf 3288719377) (lf 891817739512496148) (lf 3288719377) (lf 3288719377)) (node (lf 134704470319301) (lf 747678905225494548) (lf 134704470319301) (lf 134704470319301)) (lf 70926889558125)) (node (node (lf 10134659219) (lf 105565330604086) (lf 10134659219) (lf 10134659219)) (node (lf 8120639543) (lf 936842187357421610) (lf 8120639543) (lf 8120639543)) (node (lf 121510733455517) (lf 1098968476816900132) (lf 121510733455517) (lf 121510733455517)) (lf 17249050817)) (node (node (lf 103914386186389) (lf 116561118134336) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738222010417) (lf 1098983325056270396) (lf 35738222010417) (lf 35738222010417)) (node (lf 2023655) (lf 1098979471933243440) (lf 2023655) (lf 2023655)) (lf 3375425)) (node (node (lf 15302172804) (lf 1004403881100640264) (lf 15302172804) (lf 15302172804)) (node (lf 114912858300559) (lf 8707601867903835865096) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880275) (lf 9003002003250161090620) (lf 16577880275) (lf 16577880275)) (lf 3539313))))) (node (node (node (node (node (lf 90119) (lf 3375481) (lf 90119) (lf 90119)) (node (lf 10847144912192706764806) (lf 891787499385962504) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 131405532717199) (lf 7674593206973476683784) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224480056519836713138) (lf 9003002014245277368400) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476770955) (lf 1277980) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 936830092729516052) (lf 1466419) (lf 1466419)) (node (lf 134705007206549) (lf 9002776801278559600660) (lf 134705007206549) (lf 134705007206549)) (lf 68727329235005)) (node (node (lf 14161207443) (lf 136351656640566) (lf 14161207443) (lf 14161207443)) (node (lf 991289) (lf 105015306240048) (lf 991289) (lf 991289)) (node (lf 139103053717661) (lf 7674647265562168016932) (lf 139103053717661) (lf 139103053717661)) (lf 3162371)) (node (node (lf 103914654638229) (lf 8265096213702441074752) (lf 103914654638229) (lf 103914654638229)) (node (lf 96718788228421268019740704) (lf 936856481008582724) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16577781959) (lf 945859281344233520) (lf 16577781959) (lf 16577781959)) (lf 3522881))) (node (node (node (lf 1409392645) (lf 85771570872336) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174537) (lf 1004392886252634124) (lf 31338833174537) (lf 31338833174537)) (node (lf 15101206673) (lf 7231925392399170682888) (lf 15101206673) (lf 15101206673)) (lf 1135043461982863572)) (node (node (lf 702640716170477700) (lf 8265069172313467502620) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4094058517) (lf 90166329212964) (lf 4094058517) (lf 4094058517)) (node (lf 9076798001593970114710) (lf 9002812830075578630164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104664527069)) (node (node (lf 954848892909928580) (lf 1753174) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 67623924949019) (lf 134155384815664) (lf 67623924949019) (lf 67623924949019)) (node (lf 106390194929471084095471648) (lf 7674728330355460833316) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3457297)) (node (node (lf 778273) (lf 119861129461846) (lf 778273) (lf 778273)) (node (lf 125358554259588) (lf 1098987168514957382) (lf 125358554259588) (lf 125358554259588)) (node (lf 16040960235) (lf 1062963868517138480) (lf 16040960235) (lf 16040960235)) (lf 3244363))) (node (node (node (lf 1105927) (lf 136349106503696) (lf 1105927) (lf 1105927)) (node (lf 828755251310133384) (lf 945832893937762316) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1089988771796639890) (lf 6936714439023520940044) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 9150697582724241866934)) (node (node (lf 13892968591) (lf 9297978760649094119464) (lf 13892968591) (lf 13892968591)) (node (lf 11363716799950563344404) (lf 945860936114782244) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 138003542139091) (lf 9002893894868871446548) (lf 138003542139091) (lf 138003542139091)) (lf 2105595)) (node (node (lf 466953) (lf 138552827412566) (lf 466953) (lf 466953)) (node (lf 4362575931) (lf 1099000916571226162) (lf 4362575931) (lf 4362575931)) (node (lf 1990885) (lf 1062940778772693030) (lf 1990885) (lf 1990885)) (lf 3195173)) (node (node (lf 1826967) (lf 9298122896727891165262) (lf 1826967) (lf 1826967)) (node (lf 1712327) (lf 1098993770618060882) (lf 1712327) (lf 1712327)) (node (lf 138554371817700) (lf 8117414167024857743410) (lf 138554371817700) (lf 138554371817700)) (lf 3211609))) (node (node (node (lf 2751602697) (lf 117657408552976) (lf 2751602697) (lf 2751602697)) (node (lf 131403384938639) (lf 1004400583371014164) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241820693) (lf 8117504218126684389388) (lf 6241820693) (lf 6241820693)) (lf 16980599027)) (node (node (lf 720655664502898824) (lf 9298122875837170237480) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7010591510958326464662) (lf 1004410480183771174) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555767837) (lf 9002758795676143108132) (lf 53332555767837) (lf 53332555767837)) (lf 8658067577)) (node (node (lf 15944730714125) (lf 9150449851752004452406) (lf 15944730714125) (lf 15944730714125)) (node (lf 138551150198940) (lf 1099000916973879352) (lf 138551150198940) (lf 138551150198940)) (node (lf 16443613413) (lf 990889780730806320) (lf 16443613413) (lf 16443613413)) (lf 3359023)) (node (node (lf 12953329821) (lf 738665112055087112) (lf 12953329821) (lf 12953329821)) (node (lf 129207314768011) (lf 6936642379230459625480) (lf 129207314768011) (lf 129207314768011)) (node (lf 1657395038999380016) (lf 8707746009480191049784) (lf 1657395038999380016) (lf 1657395038999380016)) (lf 3178861)))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (node (lf 127005875298439) (lf 945830694914506760) (lf 127005875298439) (lf 127005875298439)) (node (lf 8781650092566125297806) (lf 6789167505832317108232) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8389599349)) (node (node (lf 11476885643) (lf 138548935098396) (lf 11476885643) (lf 11476885643)) (node (lf 133603213631667) (lf 1004418175557320724) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098999269653364884) (lf 882786895388868628) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 114852675792889672658288700)) (node (node (lf 7748434236364146507923) (lf 116560715481146) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719529) (lf 122608163455024) (lf 106115288719529) (lf 106115288719529)) (node (lf 1135030266232520860) (lf 6936804524210208047140) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3318163)) (node (node (lf 121508719763613) (lf 9150593972437638709312) (lf 121508719763613) (lf 121508719763613)) (node (lf 1153027620231151800) (lf 990899676537126980) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16711999657) (lf 936856480001851440) (lf 16711999657) (lf 16711999657)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 92368640737296) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061833) (lf 860285394758287372) (lf 31339370061833) (lf 31339370061833)) (node (lf 12470404365078758055954) (lf 7674674271766769500168) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 2023543)) (node (node (lf 85771370446980) (lf 105564391079976) (lf 85771370446980) (lf 85771370446980)) (node (lf 7852154901) (lf 1004403882979688484) (lf 7852154901) (lf 7852154901)) (node (lf 8120967255) (lf 7748461254658811691028) (lf 8120967255) (lf 8120967255)) (lf 9445872513900345131228)) (node (node (lf 5838921751) (lf 2064508) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648923) (lf 1004406082942500914) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214564941984) (lf 8707773020082839044132) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3408153)) (node (node (lf 86441664369572614215221262) (lf 123159932829786) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1468229558850871302) (lf 990902975072010314) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16040943819) (lf 1098993765584617520) (lf 16040943819) (lf 16040943819)) (lf 3440975))) (node (node (node (lf 4765048839) (lf 7895990169053459496976) (lf 4765048839) (lf 4765048839)) (node (lf 129205167055019) (lf 1062926485121916940) (lf 129205167055019) (lf 129205167055019)) (node (lf 6241820755) (lf 846753699786522636) (lf 6241820755) (lf 6241820755)) (lf 8121131065)) (node (node (lf 26939175837705) (lf 8265006128515753967656) (lf 26939175837705) (lf 26939175837705)) (node (lf 93694038668630720082395158) (lf 1004423674189283364) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 120410684874907) (lf 9002947938064399990804) (lf 120410684874907) (lf 120410684874907)) (lf 2105535)) (node (node (lf 6107144219) (lf 138555109113976) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860061) (lf 1004410481391730744) (lf 68723570860061) (lf 68723570860061)) (node (lf 133056612319460) (lf 7231970444888118886438) (lf 133056612319460) (lf 133056612319460)) (lf 3326245)) (node (node (lf 1318945) (lf 8265123246295321624660) (lf 1318945) (lf 1318945)) (node (lf 14027366537) (lf 1062972122370768988) (lf 14027366537) (lf 14027366537)) (node (lf 909415) (lf 9002920932959310135346) (lf 909415) (lf 909415)) (lf 3244381))) (node (node (node (lf 9731907717) (lf 138548129792016) (lf 9731907717) (lf 9731907717)) (node (lf 1071961176664227982) (lf 846758098034458644) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045637) (lf 6789140490831622602772) (lf 64327672045637) (lf 64327672045637)) (lf 16846315739)) (node (node (lf 936836693155233928) (lf 105564793733166) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9076653868811560468630) (lf 1004423674323501094) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839366271999406669852) (lf 828752495148138532) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1056889)) (node (node (lf 51131384569877) (lf 9150539923744552026166) (lf 51131384569877) (lf 51131384569877)) (node (lf 516151) (lf 1004411581171810364) (lf 516151) (lf 516151)) (node (lf 16443547813) (lf 882806686598234160) (lf 16443547813) (lf 16443547813)) (lf 3359031)) (node (node (lf 15101075617) (lf 105012487651336) (lf 15101075617) (lf 15101075617)) (node (lf 128657491845258) (lf 738665108900970504) (lf 128657491845258) (lf 128657491845258)) (node (lf 7852679251) (lf 9002956965054864048184) (lf 7852679251) (lf 7852679251)) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 1035927981128999046) (lf 1062924286098661384) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 6510223439) (lf 882780298319101960) (lf 6510223439) (lf 6510223439)) (lf 139104933028083)) (node (node (lf 1155085) (lf 8265006121918684200988) (lf 1155085) (lf 1155085)) (node (lf 133053122240658) (lf 1062930883168428052) (lf 133053122240658) (lf 133053122240658)) (node (lf 1761367) (lf 990873288056373268) (lf 1761367) (lf 1761367)) (lf 139105067180253)) (node (node (lf 696341) (lf 113262583201856) (lf 696341) (lf 696341)) (node (lf 105565532897448) (lf 114362027737136) (lf 105565532897448) (lf 105565532897448)) (node (lf 778331) (lf 8117396144929766834212) (lf 778331) (lf 778331)) (lf 3293449)) (node (node (lf 121508719730829) (lf 123159127523406) (lf 121508719730829) (lf 121508719730829)) (node (lf 1613893) (lf 1098986069003329604) (lf 1613893) (lf 1613893)) (node (lf 1876137) (lf 1098986069003108400) (lf 1876137) (lf 1876137)) (lf 3162439))) (node (node (node (lf 11074084997) (lf 102264245534736) (lf 11074084997) (lf 11074084997)) (node (lf 11342766245) (lf 1004403881369075724) (lf 11342766245) (lf 11342766245)) (node (lf 120410953392339) (lf 9003001974662858768392) (lf 120410953392339) (lf 120410953392339)) (lf 16712130791)) (node (node (lf 9731956875) (lf 117659019165736) (lf 9731956875) (lf 9731956875)) (node (lf 3825508373) (lf 882795693293994020) (lf 3825508373) (lf 3825508373)) (node (lf 991317) (lf 7231970434992514236436) (lf 991317) (lf 991317)) (lf 9335178535360133824700)) (node (node (lf 14429642887) (lf 136353267253326) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 1004411580500721714) (lf 102816351084699) (lf 102816351084699)) (node (lf 876645) (lf 9003001990056021557284) (lf 876645) (lf 876645)) (lf 3440925)) (node (node (lf 1564833) (lf 7896161339924160348238) (lf 1564833) (lf 1564833)) (node (lf 15503843527) (lf 1099000918181838922) (lf 15503843527) (lf 15503843527)) (node (lf 15772246187) (lf 6936804531906789441586) (lf 15772246187) (lf 15772246187)) (lf 3211601))) (node (node (node (lf 13355786375) (lf 102264245534736) (lf 13355786375) (lf 13355786375)) (node (lf 128655344124075) (lf 860277698713649172) (lf 128655344124075) (lf 128655344124075)) (node (lf 51132995625029) (lf 1062926485121531916) (lf 51132995625029) (lf 51132995625029)) (lf 16712130745)) (node (node (lf 82209907429036952849072140) (lf 123156577386536) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101717107957911) (lf 1098983323445657636) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 9003074038853966594068) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2056383)) (node (node (lf 12550643867) (lf 7896071250339426730030) (lf 12550643867) (lf 12550643867)) (node (lf 8389107741) (lf 1004417078461595704) (lf 8389107741) (lf 8389107741)) (node (lf 7315693605) (lf 936842186350526506) (lf 7315693605) (lf 7315693605)) (lf 3375401)) (node (node (lf 6509830173) (lf 9150593986731289870426) (lf 6509830173) (lf 6509830173)) (node (lf 1486246157188972619) (lf 1099008066416705644) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16040943791) (lf 9003074055346641010738) (lf 16040943791) (lf 16040943791)) (lf 3408225))) (node (node (node (lf 1138699) (lf 8265096187314162008080) (lf 1138699) (lf 1138699)) (node (lf 3288719401) (lf 882810540257738772) (lf 3288719401) (lf 3288719401)) (node (lf 121510330785989) (lf 7674584206371291693076) (lf 121510330785989) (lf 121510330785989)) (lf 16846119099)) (node (node (lf 5570207763) (lf 123156980039726) (lf 5570207763) (lf 5570207763)) (node (lf 8120639543) (lf 1004403883382341674) (lf 8120639543) (lf 8120639543)) (node (lf 139103322218715) (lf 936838887815643172) (lf 139103322218715) (lf 139103322218715)) (lf 8657838145)) (node (node (lf 85837127663780156267462668) (lf 136351925076026) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564855) (lf 1004417078730031164) (lf 1564855) (lf 1564855)) (node (lf 7986798663) (lf 945857082320945200) (lf 7986798663) (lf 7986798663)) (lf 3391803)) (node (node (lf 1315106069458231300) (lf 1004400582565707784) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 100949364644900102929432590) (lf 7231862342004387381256) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846332147) (lf 8117504244514963456060) (lf 16846332147) (lf 16846332147)) (lf 3457393)))) (node (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 31338833174565) (lf 860268902083624972) (lf 31338833174565) (lf 31338833174565)) (node (lf 1513262256791076880) (lf 990866690986606600) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 139104933028053)) (node (node (lf 1206980094170578948) (lf 119857237147676) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 3825623077) (lf 860278799299035172) (lf 3825623077) (lf 3825623077)) (node (lf 1108007568553951430) (lf 6936777493816350752788) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304224719037)) (node (node (lf 85771907383428) (lf 136352327729216) (lf 85771907383428) (lf 85771907383428)) (node (lf 1116998273120780456) (lf 122610311200816) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827035) (lf 7674692301558441803812) (lf 1827035) (lf 1827035)) (lf 3293453)) (node (node (lf 8117414157133615939724) (lf 119860995244116) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1459221260487139332) (lf 945864779774967878) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 8255283307) (lf 936859778536783920) (lf 8255283307) (lf 8255283307)) (lf 3293511))) (node (node (node (lf 11074183301) (lf 116557896908816) (lf 11074183301) (lf 11074183301)) (node (lf 101716168319113) (lf 891789698409218060) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410819158163) (lf 7674512144379207122956) (lf 120410819158163) (lf 120410819158163)) (lf 16577880247)) (node (node (lf 11745222795) (lf 7084369471799921393704) (lf 11745222795) (lf 11745222795)) (node (lf 7852236837) (lf 909817291058266148) (lf 7852236837) (lf 7852236837)) (node (lf 51133398278219) (lf 8707709960891962720276) (lf 51133398278219) (lf 51133398278219)) (lf 1007711)) (node (node (lf 3825377289) (lf 136353669906516) (lf 3825377289) (lf 3825377289)) (node (lf 9224227824150620029082) (lf 1004418177570586674) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942187) (lf 846767993437683750) (lf 942187) (lf 942187)) (lf 3440927)) (node (node (lf 1564827) (lf 9298113889528636407886) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 1062963868517261392) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554371817700) (lf 8707691962986127622194) (lf 138554371817700) (lf 138554371817700)) (lf 3227987))) (node (node (node (lf 13355901063) (lf 8265006115321614434320) (lf 13355901063) (lf 13355901063)) (node (lf 26941189349415) (lf 105013292957716) (lf 26941189349415) (lf 26941189349415)) (node (lf 46734814781461) (lf 7674674273965792755724) (lf 46734814781461) (lf 46734814781461)) (lf 1153058410315284664)) (node (node (lf 114908697059469) (lf 7896161319033439420456) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669463) (lf 860288695038050342) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725987057755) (lf 7231871364596804927524) (lf 68725987057755) (lf 68725987057755)) (lf 1958111)) (node (node (lf 12550627467) (lf 9150548926545760272430) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472861) (lf 1062950674377728056) (lf 139101174472861) (lf 139101174472861)) (node (lf 1941733) (lf 828760191729549360) (lf 1941733) (lf 1941733)) (lf 3162411)) (node (node (lf 4362346513) (lf 860268901815189512) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519692063694858) (lf 6124985639985762959368) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1076488969238724782) (lf 9002857885863061717048) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3514795))) (node (node (node (lf 5033271307) (lf 92369446043676) (lf 5033271307) (lf 5033271307)) (node (lf 35737416572945) (lf 891794096455729172) (lf 35737416572945) (lf 35737416572945)) (node (lf 117112149942421) (lf 6936723450620822208532) (lf 117112149942421) (lf 117112149942421)) (lf 70926889558077)) (node (node (lf 10403094675) (lf 1490998) (lf 10403094675) (lf 10403094675)) (node (lf 532537) (lf 945849386612178986) (lf 532537) (lf 532537)) (node (lf 139103053766813) (lf 6789203550022498926628) (lf 139103053766813) (lf 139103053766813)) (lf 17249018081)) (node (node (lf 103914386186381) (lf 117660629778496) (lf 103914386186381) (lf 103914386186381)) (node (lf 96716463925156082222497824) (lf 1099000917242314812) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1892551) (lf 882808885621522480) (lf 1892551) (lf 1892551)) (lf 3408193)) (node (node (lf 1368103) (lf 1004406080123928584) (lf 1368103) (lf 1368103)) (node (lf 114912858267791) (lf 9002749773083725561864) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880243) (lf 8117513256112264724548) (lf 16577880243) (lf 16577880243)) (lf 3195253))))))
set_option maxRecDepth 524288 in
private def p27575 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x129e29084a6894b148425244a38a42128a173c37705cd0bae1bb82ea9c630dd4718449f8a42127a250c52109410e3e1b9838e871b0dcc1c6452f8a3a14ba26cc51f09b1135628f84d489a7147c26944d78a3e135a296c51d0a5914ae28e852a8a6314742984f538ade3b1276ec1e71db9394e2908e529cbb0ddc72e4f5180821d4a7a7c5610c491cc640587309e9b160410b47338e6605d27a5c103024d3d2613480c3017601d27a3c5610b363d162a586248eb3202c3ac477190161dc27a1c06718253d063c988029e7f079c1c94f3d80b23cd410a4f3b8ad20e9a0b0c1611c953ce6372826703993cde030858b07813cd606180bf00353cce280852e98ab325c6c4816b18a93cc6229846d08d2330a797c4611bfd1f860eb87e102ea1cee3c4873a9e5b19b419e48099016202245fc30d06160bf445f4f2b8b02166a794c055006a01d2775c5711dd53c9e66384551c013c9666a8e0308be3822791c6c90da21aba4b3c60512cd3c8629086410776129278fccc11bf6117c6fa4f1d9b2e326c22f8dae92cf0434223433f86ea0cfa3b2c77b0ec92346468830905f22312468c8d105f6259a78dc043074d3c6608184489e2f005c03a4f1580aa085a789c51f0a42110a788c5890b0a1b92787c27d12b13a3e081844692ef19b419f48a39306228c1a489768e2f1f4c38b47a58b02084a3b3c0b306de174c379841d1d1e17ac3d2876684c302cc130434186ea0d02786c3750cda0d02785c157033d3c262db809304b53c1e373860f0d1d09be1bc826e9e0b0dcc0f3838c9e0715bc0fe471b8e36092a780c26b1dff176c2eb854e849701f412543958e060e5238dc7990e353bf677e8c1301a2313277ec0d301aa2f6277dcc8b0282304a77cc03f023d3bde374868e9deb00ac7784ef38c4e17e42464ef18aaa0e823afc5550b4601f4015824b0ebe0e823c9c7d30f253bbe01d81fc9ddb159c35486249dd7010c0fd4e338b1638ca774c11902e93b9e2af85811d410e461b9870303de0e42772c7db1dc71fe43fb85ea9dc31c0c0f783928feb205440b87f49dbf02ec0764edd86be3b6e37e83929db31bb41c14ed78a2a1bcc20e85269dab07ac1c94ed38aaa0e72768c5530d0a16f2693ccf30bc6349a767cea10df21b92766c1ed1d3514ce38185329d97051c0a08caa9d93195c32e86e49d8f09c404680c707d91da6040824881e320443b440eb81e206d40754ec5807e07ea299c51d03de14ca702cec50ab6155c7024ec59a52154c6954cdf8456089466f4d4199e608846a04ec3821a112a168c36f05a13b06389878c9d7f15940fd4ebd804a0e7275dc2d51c653ae62b28eb7807607ea75ac08907d53ace0ac815507d53ac629085c90036054c0e64eaf883a105c4314ead8efa3aae40f87669d5306dc0e480e89d4f050463ecc6b044231f2752c7d71d47205c39a4ea18cd2199c2a74e9f89c224a274ec1eb1d3702ec07740b199ee350c1108c1a815b02b400880b09d3302241f64e9786e61c0418883949d2b16cc1f4866f0a9d3a4e1b983949d23158432d859a9d1f174c1008260881f148c063840e9d1b02241f74e8b8cde10f426a4e898abe3a1e2d585c29d0314540f18e810a4e3a163c287dd8fbe1f72741c1eb01dd3a060f183868ccb00e471c801a82a319940a883289cff1474281852e9cfb147c1ba86770dc939ee30f86b29cf318140868296834702ec0f580e6834306840d881a29cef0c2417d89629ceb15e402783b09ce70884738c1f700d21d1c389c8130e2539be01c811e9cdb0404735c0390322047a734c6830b79399e384878a9ccb0ccc0e64e63873a39862de8e5f8f1e1fa640287e89cb7062c07080a68ebf396c3af4e5d8c8a04e417547a38f46396e408878a9cb300ac72bc55d03ed39562ac802f08ea0e82729c6450272128a392c0d9102a205c3924e518f46204438d4e4f8ca619643724e4d836a06cc13786d905d9392e33584d4825315940fc41238252004c0914e49810e029a723c51d0a6539162c0823b05b70b6c721c05d042d390671c811e9c7f16842de4e3d8b6e024c1f64e3b8cea0cf271cc0ff01fa0732207c5dd081d09b61bc826c8d73148c2ee84128d6f1adc36386b88fe7148c20747c18eaa1e7e3e9879e8f571b142f5881d0f4b207c3f9479790221e8a384c7090f2d1e66408875e8ec71c2c3d2470d8e1a1f02385c70b0f311d862b881fc8e1f1c3c3b147538ada12241d3426986f209a2387c70f0f551d463a988130ec11c9e408875081b7036c3ed87f90e4d17260998137003517162e485450b8938de09a813100350e4e1b983929c6b19ac0ac84d49c67018410b4e3186b2079c1c9438586d60e12316c101052d189e31685470c4d38be18382ff05ea259a716c1011c5717ec14b4e29836606ec0cf4e27936212c44d54e2582aa05641f74e23836a06f40cf4e2185aa0c6a70ec54b051e086270cce1d1c42386270bce171c460a741588d069c47371414f8d1e9c433884692829f1b91387670e82b5053a0ac46864e1b9c360ad41588cfc9c430a8c15c8d009c3f33c41568d609c33386470ece1d05520afc67f4e1d9a360a946e04e1b99de0afc6be4e199a1e36dc1568dde9c2f36ec68a82a51bb5385602c805d0399214613d828510a1384e01e83a69c2300e40934e0f88a2118c6684e0d88d60e6a705c1e30705) (q (ReplayFast.packedGroup 6 0x296e8268add209e2a7c8288af1055e39ec52d504fa09a2b741bb8373053e413a828d04d15ba0ddc1b98f5314b60a84827c31715bd41361ba8377052a0a4c7fc85470bf6004c52d81fb15e20b0c54f504b86ee0de402a8210900b0d4c40240d78dea077c14280d6a09300c41cc8f839f0607da7d1c6031f45411e6568deb05863452822c6c90949410e3658e46a08316b42df476589be198437581d71f1e0d5c3b2503f82c619dc26a503d8df2187c32f503b816e02e400d50398a0640de37f8f26a06b053433183289fd707bc7f546338c860bba097c633025e0b4a819c1eb205b0c54816503184de3e143658e30a05f15741cf502d8e023a4a815c5c9094919960438664a053021c05750278c620bf4328502585fa04ac31882d2a04704e4253412d825604b4481410b8972389a083c10b020e0732810c437093d407e0078015015d406e0ed901aa03b07a4281852ca0370d4c37682ff070540661ba8157039921f60ab834090e721cc20e841b139521ce43e841710e5405e2ee80c708213d067a08614a02b3fe470c47778eee1dfa809c087202316b412c4faf86ba3eba7adc1e31eb54036806886ca01f055c4bb500d883a26c2805c4890c5140262fd8628a00f053c2718ee8a00b00cc0535003886e128a7f8c5dd1fe14006381852e9fff16d412d45e58fee17927fec11303a205d27f2cfe502e93fee1568c229ff304041494ff78272129247cc27d11f13fd614188ba8ecb1d943474ff39e6a09ba7f8c0c704dd3fbe2078f091fad1f563ea85269fdb005c08f4feb8e0614c27f4c6c70d96135c0de87f29fcf0c3c74986c90d963f727f2c7390ef1392601c8e489fc71cec347473589d21cd27f0c28705d53f7e0de84d69fb7082413582690db23f6a7eec20904de3f6e0e182ec9fb310dc7294fd7818e3c027eac09b1fa71c843ca4fd1807a3cea7e7c0351cd2006a7e6c0351f9739a403a4fc9837a03ba7e3c15909f2067a7e2c10102493f0e0398ecc9f8307b437d8e469f7f15142a686289f7b15ac0fe4fbb8e721e127dccf83073d3ede0da8e468bff17fc3234f5d8df63d72758c0a51d613ed60a9815500353ece0f58eda9f63073417082709f5f055c7864fad82a6046c0ce4fab8d921b4435a47ef8e421fba7d4c6fb0cda1ad27d3c2371ea53e9631e86e49f4717fc3724fa18b5a3e7e2af85c29f3b00fc0fe4f9b8056027a7ccc67506813e5e33584f70d693e562fa86289f2706f47864f9186aa1bb41c24f8f89d21bac2934f8d8da60d027c5c5ad04ad1a461c286911f1320043bf4f878e0607a429881971dbd3e16134826f0bae096a7c1c74f0f291c8e75587229f031bec79c4f7f882a14aa7bec4d909ae10dc2884729807202a206bc3850e52035a40dc0b901dd1cee39d881a9ef701cc0754f79817a03ba1dbc3b70a9d3dde02a82149eeb160410a4f7383d2391a7b8c56b03f13dbe0ac84d69edb06f407444c38cc2130a7b5c6a909293da60b1867709ad3d9e1da84111ecb1b642524f6383ae149a7b0c6f507091ca639487849ebf02ec1364f5d8a0a3c9a7adc6f707093a1674285269eb3022405747fd8ef61ff27abc1ed0a5d3ce62138f3383da391a793c1e90a5d3c7629387dd0ff53c062ee826c9db33cc478e4e8181b238342f547d78e1a1e423b2c8010fad0e561b983948e831d943a04e7b807e3afa739cd7b1aa235bc3af8c4c9cd3014402981cc9cb7157c2cd40db883a036c76b4e4d81ae17a4706c72b0ff9382e00a80749a83157c7954cdf878a1292468c3b5094922fe679855919f9209601b8ebe90470434302829890430de479c481f86f23c0240ec0231ce5205e7988f268ecf0a0c3b3481599be3502409c5531cd120461b58e8086e31474799426186e20982405c8bf11a120161b58ed88ed316943b447f9836e39323efc0331cb51f4e37c8e7a870f0dac1c345278a2a149a169c36f05a50b3e1b782ce8f130dac705438386d60e0a1c0c36b07010dfe1b5837e8f0f00bc70644c38a2e130a39fc7890e7d1dee3c487868ebb1e243ae472b8f121caa0d7c7df035d1ce63ef87388e531f7c394474f8ef61d3a390c77b0e411c663bd87188e3f1f4c38f47c38fa61f0a3fbc7f90fed1ec63fc87b08eb71fe43ad476d90161db2400c81710291f2e40b87ca8eef205c3bb476b902e1daa3a1c81f0e851c1e40f87068eeb207c3ba476f903e1dba3f8c7f110011f463f887d08f931fc43e447cf900a1f3a3dcc8050f711e9e40287a68e3b201438e47c790261f1a3dbc8130f6d15064088540801b204400647bb90221eea362c8230d891f9641286c48fc720843624743903a1b122a0c7e30a811d063f28540835f1d040d7473f8e8606ba39ec73f035d1c1e39e81ae801b1c1c006473583ae145429387d7102e1cd40a68175102a198c34787d5103e1dd415783289eab010424283a686530db4194432b86da0caa1fbc51b07ed383e2358e0e82c3147c0b04f2d86ea3cb2725c51f1c950e560f7839492ef0dd44bb4ebb8b163aea76bc1e11dad3b7e0f58ede9d8718147614e7f83d239fa0a8c36d02a13a2e28f8e8a9c770dd471d4e3589fe38d2135c37904d509c61bc82708827148c20944d18a3e1342206c5230819102e291840a8823148c20842e986ee0ba2176c37705d90bbe1bb82ee86870dd41a1433d86ea0cf219dc3750675) (ReplayFast.packedGroup 6 0xf6e03f85a107b5092e2d1824a96870b5410b4b298cda1ac2578c2d5052d2b5e048809306812b463229022959b00a40118bda958f00640574aa98fae0e82548c21d03ed295e2628f18945f00c48174a1f8c3e0c6a1b2c7ed06ca1b8c59882ab14ed0d9652b87ed0dc60d9450f86e3055628ba1b2caa908c62aa42358a9106ca11a454c4aa9958e2aa453282c316852b1e55482ad05562a6255ec37506e62bc2554c55d00622aa45328fb9157910ce07d8432957b1574018837706e607dc14f821b14e229a2554c2ab0aba00c41bb837307421e543a781f7056e086c5948a718cb60c621b2c37506e6065c3558364886717cc2194a578fda1b8c52b8b2d055629c2551c6a70ace18aa52bc7ed0dc60af41528a6492e31dec40747ed8dc625c43f68aad15522ac41548ad706ee0dcc32d831a94671bc41c34a2386aa244a3f6c6e315522ad4511837506e61fb48378a568fdb288c5198abd0fda0abc56b47ed8fda0dd41b9907306c62a8c33c86a915a215542dec5a30b792af6017837506e61e4c1578ad706c61aa47788ad094a30fe404484c507d528ce1ba837308c62b340cb83608c4715142a6862292e32aa4511814314ae0dd41b9829d20de2ac2371c9711466288c83e837506ee0dcc7fc82950bf629441b18ac7156a295c22f86d706ea1b8c367837306c2065c71a8acd09261abc7468abd209b12fc49d4a5195ae295c1608ab094670dd41bb9097052a151c5198eef14a128ce1ba8377052a151c8468a3305763bbc50f4a3386ea0ddc14a8547209a3bbc1208a3294331c9c1024971850e25c42ae855b213925c64b890af143242344b890af0586287a857c37506ee0a4c848c013003202aa5b1c01501552a2e0098019015129f626c850e93bf0e7c3eb843092e342344ef82f114fa425c4b88a9894fb0adc4efd091211a42bc4ef8a1f0586286684b8a5093bf277c53e82c3212e032483e8717178e286422f90bc94fb277c1ba837701c629f4161906d16c529f683e9097038a1b3c0db86dd048a128c2488e4708d6237c25888e093bf41f40e286dd151629a484b8a9908ba43044ef82450946124446f83cb14f9430683e8a8b212e2a6422e80c90e2e42f60258b5aa15f1c5c10e821b21270ddc1b9831716114246846828714ee0b0c84e508d86ea0ddc7fc4b518b46204a52dc01905351d8e3b183da92e30ae41618a6892d71224092485785f223aa38bca5b06ee0de44b587a5046e08f438b8b51212242f442b8031004a279242bc37706f2160410c8017001e1e9411e823721262a9456b885715620df41bb83790f4a08dc11e85810432003c00b8857156238b4554837506e625c4192908d1545215e1bb8e2d155227941ba81c9036e047c0c880e7215e215c1448854a1270ddc1bc85810432005c023800f0f4a086c11e855d05620a7c8518b2d13ea2c1c08f8191212628ba85fc191015d42f68488b510e2e0ddc1bc87a5046e2ad45ca8e2d053e2cc2848c71721220adc14f90a314c942461bb83790f4a08f411b90bc96a31c5c1bb83790f4a08f45a89090a17b279409f8a56a123051c0a189de96a31c5c1bb83790f4a08dc5a882b915692d461bb83790b02086400b8015008e003c3d2821b047a08dc5a8855921222d6c06480ab057242be55280cf1445424615c89e496b700941cf8ec100d12d4622681248e2f0ddc1bc858104320054023800f0f4a086c11d823d046e42445568b4b13f2157401881f70e9a1c5c0348b51019202a41bb83790f4a08ec11e89f9046e2ab4018821b212215740fb874d0e2e1e4c1cf8b51215e064c2318b5aa15f0ddc1bc87a5047608dc5568a690556428c5944b5196a22c24519804d215d42361ba837706f2095c8468254a17722a413c88aea17315242df50b7832a048285ac54d0b7d2556142827d12a942ce2d58e98a163159c3538622a15f033c03450ad8b7e42ae2a68624a15317e40818481088d429e0078017024942961568b30a1470dd41bb837921430a54149854b213f005c10c509d86ea0ddc5ca906d1661409603e809a92d7158c4b5410ba04a042c4d45099a04a12e44d4496b94b625ac1e6909894fb2a2c24c8a7ca137004c1d350998d9e06dc723837706f21e942cc9025892e12cc713496b94b642440e283770dba0de41b984a512fe25ac3d285810432003c1d381db05f216644d583770dba296c84881c5094a25ac1b9897f0d9e06dc378902509721dbc4d4877d06e239fc1c189ad06aa227284bc37506ee41b284ac70d0f3921e625984b910f1424e0678e70a1230ddc1bc908f8b16018410c508d8a92005410c4e8d8b563a32845cfbb02e942262b18f54813f01fc3a6871f013d421e2628e8ca10b02042d283dca10701fc04f507f8ada41fa840c5f90c4541fe2418e12a0fb0dd41bb907b821a181414d50798b5616fa83bc5631c2541d633c85bea0e70dd41bc9058a0e30dd41bc8f8aa0df06441b0506d8bf60a52835c56b1ddd41a601f8f02a0cf01f404f5065890e064c0915063803204923a4c71d0e912b7e1bb83730635296e56f8a5b20c30ddc1b9905f8b320c6a82ec5610c51416e0c98e10a0b3021c12a50578be603ec2184adf95be296c82ac37706e6414e2cc8e2ea0a3040c092504f8d9e1b7432f504d86ea0ddc14a82930a8e004c0fd4af18d520d8a56ec5f91e312a7e1bb8373062d))) (q (q (ReplayFast.packedGroup 6 0xdf448a40a18ac20282445c117111533761fd8e3c98970a0c4134c478a8a150c370919d01ce453405d85de917b22f441d4735850619f642284b11081028636986cb0d62159439a867c813b0284001809c8e6b165c36986cb0bc61cd43428d331a520e4c79f81b103d602b41e98c4b17fe033c4169185044a0d048c58ce68cfb159436986cb0d6219f46924bf5804a33aa33ec5970cf922f614289148cfb1b2c33e8735917a33941408ed5124119f633e86cb0bc6347c6948ee107263cfc0f580ad188e0f4c5fa80cf104e20b44228735044a20dc8c48cdc9a47348c41c8281105934be25c88449a53245414088b09a470a0c14288ae99d701a47608ebc99cb22f4141884895af193c48f467f9a46158433f85651a320ad469c467f8b2e19fa456c0bb04d119fe36986cb0d62159469c8d230cfe0a041a988bc8cff158c6948d230d96172c4568ce515ae3b841c981eb0cfe0a0c42285930fb712e4423467f917a22e4416867f0d0e3b5c20e85e58bca1f6a56bc6cb115e09dc141822511de20e45fe85dd122e0f4c6988f39082e2472456c6d30d96462c6758ad7072606c41a0918711592b5e8c58ceb0a8a154436988af124209dc8c788ef004a17742c9891f0c1a0e7c3c58799232634bc8cc90c515ae0fc28ccd18323322422691c5651a45244e8d18353068e244a8d1c909069a24828d0c0bb03ca03ba8cfc0870155253e3098611129d46760d881bd01cd466e1a0887d02be02ba456d183115a46661928d0aa32f07940cc519587f63a628c4c5470a8a1b4c8c5918906820b540848296a3270974131876919d5462e2a28543231546462d08e62a31f15142a186cb17fa01547bb8b4304c646246858ceb230e0c941408908a31b0794073518b84c6085400a8258a3131b4c19e833f04c6023c12c518787263cfc14181eb230b209c41b834f1091460e2a3854305aa2d0c00b829a9cc71554731427983be09e288ac55322294606015839ca09315748244735869a1cd2763c3791d8d45fe234916ea2fb15541cc51598af645628a3c4b7228d45ee01481f6a2f300ac1d04e3f8aaa38fa7c3cf871dc145de2ae91769d5b04d47564acd80622b3281ac34f20693e460ea8f909f8f07a47e34f8f83ae3e3a1b8c6fb06e11e2637b878895bb120456e4e358a3e38d28bbc031073945d60d881bd01d93d6601e8f58a2e701f42d18248a2e311ac1cf516f8ab20e7a8b6c4c507dd42de01f90b69fef19147fb516b8af615f4372516589fa4592168c63105a145a62b28246a2cf021c041826ca2cb10dc8b051638032004c072818d015145860ac84d4a2bf07a4296515d856e0aec5ff515b837606cc0cd51598b4e157c2a7405b80b60732756c20b05d909e613c837f1d5a09828abc1e5017207328aad15505560b0c6e85155999e0ab46524ca399460ab41558cc89947328c1618dcca2a7090c41251518e2e088410e89eea29f3e8c14c514d8a4602f40e650998c9242628a5c7cf0f7d452608981171125451e25a84ad13a545162db809309fe0fba8a1c5d50a9d450636987f290231bdc40843f7816a106c2e883f6a00307bc800513f810e096a89ec6cb0da61aba89dc8b500ce20fa582cbb721c22c1289cc2c3055e2aaa89bc5210a3e13844d351358a4222724efc03113bd44ce24c90569c93064472451318bf2112a897c28301b144b62fd862491c3147429188db91b6105c470512ba2562aac15e8b2ea2570aac1538ab2a25300041cf45099fa214223b0c32d04d9010e0218760a24f0d7435951258ada384a891c1910e5144860c9850a847308e478a45c78a9a151c2e3511f810e096288ec1911c21446e88d829f05622cba88dcb49054a2caa826c457209944662b88eee81b7078406d511784363baa789c4791e25445634186149cbf11bc5a88e5f1de9049e00c8126a227006408f481d80962072888c7950e424092887c8b9096222da886c101023d3c6e2b88f1aa2171ab4287510987ea439a286c1950a3a147c243850ca20f16b412d444588f6111220cc419096221aa882c6ab0c55440e290851f219544060208f3aa1ff2bbc79b8ba2a1fb3c4c2288bc2a1f7147428f84e309ce26ba87cc4bf086543de2fd90f582020a62879c4bf134e12c44d750f185aa38b25edc5fb17b543be0b2811e9fa7419c7e98ef0a1db147c2918eb48e3b1c7403450eb8d9a06e4874c393062d439e0278579075d43961c983208a131b54366851d0a3e142428581970d61426e2a3909aa173150c85c50e38ad23d52870c51f0a46024c2db83f08a1b1aac28650df8bf60a6286ec7f10c29434614290d08d1b3e2434650db8ade3bba86cc32d06c5435e290851f1d8543561968360a1a73a4c7174ee59dca149a20cc52110ce148429190d30832264a869c51d0a4226a238ec71d0e29434637a85d103be106c771cee3070d0e0637a83809dc73b8c3c1480583c61bdc33084df06a62014867cf890d1d433612f8204a197040c22544458a42147c2224ef982023be2789c5f91e2511160818444a19315ac7ce50c78b560fa2862c67702c60d02861c535073d1a4637686610d213db60d88f6c9c3b0b5470e8296a183013c10250bd8b022d0a5f8cbf1055a0abc5ee4bf197c60b0c5f850af865a0b54149509d8b5a170a846c54b042d41f62d583eca04716dc1f74fb980fe026a5edc32d0531) (ReplayFast.packedGroup 6 0x42ec13f827511dd3e3e09c82ee9117044c4454d3192960bf448247e188522ffa293c7e10a4d2ffe8aa8d331a6231da472c4b111c91f663ec8bfe929b183c4a648f7908a09f447b4f838b8a1ab48004f4983621352742c5010929328e09984488f1312e48c2415d89ae13440ae84468def1bdc742878898eb328c63a4ef789ee135a050c55f01413a9619981cc9c0f00e48d44d2f8dc21b7c36c82ef066f0cdc0e64d0b896a2492682c4b5097224fa672c3b50bbd31e648e84b9123d312e08481cc988f082418d4c37923a09ec47b4c0b8af20eca0b1c16302b611225f8c4210a652f7e09c82ec943328643a2487991f2474c8d8483d806220f2050c59701410b3e2bc90c081430b3c0508d2903d621e4682487f821231e243cc3d3188d211e0838448907b3e0c8bb4835882e22e23a4c0290e92409240cc029013a1d263a481f68e73200439bc6cb03d60e4c051817f0e711796213873681430b3c2a285431a5202842f291cb0bbe200443c42db815e471404382db1159179636581eb072615142a180a302fe065c39c8feb084a177a050cd29059e0284458822b04ee179447885450d9607ac1c9835b227e0d7c8c78543100222b416d9183238a00e42b087d983e62fc45f582ab1851179645882771a520284115821d059e150c3ec88f10d9607ac1c9918f0a86221c40091a3082a179449748018d9607ac1c9918f006602bc8e2808705b63d222f2c5450bba3a642a186d30bca14442878d0b09b20b6c23d847917be0b0c60545e5868a24ac04b84e903ae34bc2b082c30bc91f6636581eb0726028c0bf88f10e7307ac365918f01760b6c818473783da410a2f2cc3701c6381a0d2c11902ed05e62f2852682ef05dc0d281788d7b183c37487370e72202440c8f070d7a1942167c0a1116247242ee8d230d961b6475282cf072a312c400865e859f1f64141887f0456087411488011dc20b3c41a8311108e12cc25b8841200220fc23c8e5290030a0c4228c4b096a188441f47d98506087443f822b04521b2c3ec8389059e20d41888c4b108e12cc4208e470e5b0f1c7fb42cf868a0744089812b02921cb4397876f10020b3c09782d3055a0a2442086bd106e0d6c6728ef709b613942758843107e10dc81f47d990fe07441418113107a1b4c3658ee10d6221146258ce5082e3e3c18887d9106a1cc409581489d4b15844588d231dba339414186cb03ce3a4c718822b043a151c75291d1108e12dc73f883ea3a320dc1889039106a0a5441f82890c26045c6148d4b1e52329a752c8450b2612e442348bb897222ea410c117194d0b6e36986df0d961b6416d88209a5f13a47c78ea502f1312e1418d2f108d21fe625887ea32700041ce4d2d832e0da25f6c22f04462fb2682c5450a863b7c8c980ec98eb34b463a82af1a09471e27a9000814f021405351c3811202aa8d7c82305dd46ae4c784b5131146660b18342a317018410a5189807a02ba713c6d30dbe1b2c36c8e451041349e05f91ae97ff2fc45ff4333837a0ccc1344d0b82c605641b34c79865e0a62624cff7063922de02a805305dd21e621391988143159436588b7014221e48c785970ac20f4c2c9884718f2470c2f18d1490f3165c2b086cb0db2197c8c440a18142159445b8d0b0b2e1b2c74981b3231e0e542b185610db2164c4238c791a3231241e384a523a20a0c43c4d0b8b2e159445b8593231131e61838846916f159405091c70ac2165c2c988b707a60f2c2998d2700de01ac18e8ff718f2178c8878e2704ee46c41c485450a8602ec76f91a918ee342c6998d31855e341a63cc533221e09dc71391b1071215142a180bb1dbe46a463c8d0b968622b4196913e98f331e469c82af1a15349e2998847063a12e42598ff7128922de1c488b72346109c1e385930b2e33a618e8bfd9fee042a45bcbfd0b26165c42385630ac20c7445b8c498bc615445fc8d271a6600946988277044a3384308860f23160e7c6728ce90f160d7c3cc80ad22e63122698c82d0c1e033c8d58ce497fb2ff42c98597108e0c7445b91d51a6122de1e388b6a3ab035441d51d384fa34ba45bcff70966210414188b6a3a312cc45b40a782fe029a8e4d1c9239f09dc1418832a39b0dc409151cb884a14ca8d1c5450a86468a8d5d1ab18911d4600791c4840b1d4410247558eaa1e7c73a51c9905a09f445451c78b2e164c19051c5810a05fc05751c39a32193c69c51c1809a2d6a8dac91504f623c28c4d1891a4646d468c85e31a2a109c25c891d050222e28dfc78b237b1c241d8519983da15142a18ecd233146ee06a8b5aa373109c7664f8580422fda199c333011e3e128dbc33304b546d6185830d115d46ce0ca8122a36312e447b51af810e09a27fac35b0531211e7fa8846a35b46b413d8281115146b6457827711dd46ae1af80aca3531b8436f81911c81469e41f82851231311e62391a58386039a8d1ce9d233303bc8c9c0bd0bbd463e0f58e92a313247c14088baa30f17742145185923e0a1442348f991f2211a424c8fb04fa212276bc42301dd339e4a0860f127d2b5e56b827d04f620e256bc8ef050a20ca33fc1970159028633f85650d9602841c786d315ae15843588ce7125d3b5609c8ceb84120bb2673c5610d0a339c68d4ad7814215846928d0f0d960e3c675859515ae3b06185892c99d71b2c1c78d2899cf)) (q (ReplayFast.packedGroup 6 0xc2c4644caf995632d422e8caea3eb08b460045858b0a085245fc8bf0ab615746cb51f3a3e611d422f8deea3e737a42308de2a3a713ec8e951f19b2e11b464751ef807211ec7a54c919922325c647904d19292b1e0098ac6a3db098c7c34c0b8c0a302a8f5c02d17d146ae2aa8e0483bb076c0ee498789c2267a44bc987235507760ee8896a3d3334422e8cc4a3cf1bd41c351e58aba20f28f1c6f50bd12236446834912214786086849099cb10f428843298b063392168c2d103520ca28efc4fb0d5d317e62f80cf185d081e02782069dd313ac77451dd836614ba8edc5010d6525461da84a69097254442551d989f23dba39dc3570e75475e15e8cce9053076c0e88828909b216c13d884c92a30a144a851d5951639ba8d2c3b51fed3c3e259884e98170434224495789ee1aba430c2ff060e2182429c04f1815212e425885292a309f44a8484b84f6212a427c9571e1e213a4abc27d050a255a787c27b10b921468d288511e1d474e2258490a34b214443046bd8db21af40a551a3878e3fdc18d51958206122a8a1c82321ee123281ace9303660bb22dfc5670b7d409e37086df020a312a1c1c6f1070537166e882a51a65262e68f8dc5055a37e24b0c6290d5d257e4af84b90966262a4afc9610962257a803c0bd081939c60118e709fcf006414c4fe5836646926dbc015001e082c71b80629a0b377c65482af1b6d1dae3b5877e909306cc424489783a2225a4c6c5fb1a09257e4af827b1319262e4c5895c92f3260420b897a829b053c0a689789f9315545fa4f078dc21b4c36f86cb1e0d263e2d783ec92c3263c13d8960931709ec4c54ea5810a020c0e64e658dc21b7c13182651d4929f637086df14fa410c7324fc382120cbc1494f878b6209627b2c08f03993c1e78882189daf05ec0574ed583623f22703c48d092a34c62fc86249a170dbc2454d0586de12424c3c4b9130d20260d98808980f02f40398ed68e771984272814f0e7529f62d88256930f12dc4c3494d80a604ea47cc501200123de1a8900691731aa431548b5980e08ac67048838a9615342ef473b82ea1cec783488189f63a2a43cc351068e220a09ac2eb05d204d410a4849838603ba404c1c301d904b621c84a28143028409691ad0b322022096c0a1101204b481987b0904f0ed424f480990021b2c79c812c900320b449647f98b62447a3d8c8b104ee23c23d7c8231ca51e262bd859a8ee340d41a7814d1fc91cfe13d88808e7323cc13d89188e6f169c2e145d9861e463a096c0a12392166405088f9025a176235ec3b522a904b609680a10d962b5c1ca8ee1068a0bc40f78e7f0e7214bc0e8811309b6140427a88490d7a05d40a788f504fa210a2ecc0a110f1052e2ec9142825b02848e48ad7025a1cdc0a584b511ed1ce6440827d104d1cde050812d096e23e2362c611196904b6479827d107d02860968599014117961ab8884829707bc81640a1829604b40508177884e3f0a050c8bd125a12cc493883b125a1774491814b0db21bbc096839505e20b6c05086d302ee23fc0958eff22aa10e41d483f70f5e1dc440482d1050e181c304902682ef12dc492414b9256052c2cc812c8297042c0a585d70bb6028436c8789017634140bb854e86df18142a7432783663d920a5c12d0b32052c08542db861e3f9c13fc2090ff1052e0968599125a1924050812d1dfe1b6413f86cb0bae177436982db097224d44828d31029621140f580bb00e60e4c74e81a3232a381c25b893d22aa10e41e184a3091a12440dd81970d5629f20a5c63102560dbc28d86ef0da6172c05a81d907ee1ebc3d987b10ee2202439f86c505a2052c193828712220cfc1ad894d0ca10b6e0508eff0db20ea416d9155096e24f216dc3a901423bfc36c91551a0909fe1878ed4825b04b469185e504fe04b469180bb01421b6416d87370502247477f84b102ee246a39bc6cb0db222e477f88bb0c320c5c32f4177a2aa10e41e383cb02ee128a16dc12d04fe028416d8281123a3bfc85d872f8962246a16dc27f01423bfc85d910e84ff22d4096828104fe24720bbc1b301dd05ce8a391ca825b46c43658f390e7246c440086cb03d60e4c1a2918f05e2176c0508d0b06220b6c77f8619234604b48e980970e6e3e1c44681d1022605243978ea302ee05cc26d814b029e3a2c4a44f878962249a16dc6cb03d60e4c05081f90176463c2ed8065044a08ac0d187371c0e0b6c0078217028231a2685c6cb231e028418e810b1ca610e477f48018e721b2c8d8918f014222e477f88bb0c320c448d1910e8e731ce48d881eb0176176c2138edf1f0e20040774739a36222d436581eb072602840fc80bb231e176c8e883111a1647542568117128a3a4439c86cb03d60e4c05d806504563a740d183cd1c0e31cc2348c7aa3ab12d46854739a3aa3b7c39c80eea3ab02ec0f586d907a60f1c0d1849f1c0e39e43ec4d0b9a1624f28e9c1a307a63b7a8e8d1cb129712dc25a894aa397341449e51c58bf218a245ac8b9096a22d28d8c8b1050620ea8d4c6ab0c4d468e36986cb0db210e48aa84a30c0e38cc0d981c3026609a41c99183865a0a4a8aac439093d43062a790bb8872394a651c4a51946127a821c08b04b13fae330814f0d1e1cec0ba482d897224aa13fc4b5123109d627f8f6e84e709d413f883904e620ca13fc82d04eb) (ReplayFast.packedGroup 6 0x129436c9258a4b7070c92cc4111329492e28a8517135d452e205840d0db2070c25350758a3214544d44fdf881610343698fde9e3326ac4d6860d13392f568f78bac979319bc339854e976b02f420847d78ab21f5a093c011024d2e9e2be863d0a9d2e964cd860d133102a601e80890151000e28d851700052e5e2328b8e96cb031400d49c58a36146428a89c513862d1637f852a963b11b45494af38b56153a564c02b083e1e8c1ce4aa79f3a2a0a52bc51b0a2e02042d283de94a73f042e249e78a92170a406c6fb0a551ed61eb87b50f7101de2b180768f6f2f148f78a968f1b13e48af4551857e2daa03bc0770abe20345c943d982ca02b2001c79b0e121e9c3c583d900060e7220fc51b0a2e2ed203bc0370a8e01dc2af8565154e1e2c5298797083e285c4f383d700621d745058a0f098a2d9416189e0883f1e343db878b0f2e15142a8851b0a2a00943eb8a5707ae107c0688af3144a2b248438abe95e71544033883c954f154475e8a1713ce2a6e0188ed294a71e443e88a53142e284c23787b894a711a43c887d10aa2295c3dc8a5301aa2c7252bca9b15e603545904077806e01dc2a385510a3614645a2804700ae11a41cc878b0f221c243cb87bb0fa20eb41eb8ad90f722e7c5cd8ba114ae2a9a5b2c47b1e312d165a28aa7006a2d9252bc47b14ad2d962cb8074954f01dc2b28b650bc62a9a3dcc5170a2a1ee25b2c0770bc60b0c5304077968a154454d80310fae45dc3c587950f2e1d3c384855f178a2d9403b82c3152d01de28d8517006a040c00d807707b22ecc0448a4f1cb2086c03a4b658a3614640238057075a2e923ebc45d0fad2d1623480c90aa2294a3ebc39f0fae2b6628b85190bde10b254dc55f0aca2b4a529c51b0a2a107c92583989437145c28c85ef08b2286c8a5842c9437145c28a868308b213b2407c089003520362f18b128ebb145c28c845d0bde1d7477847b98d0613b23aec7d708591c5604180890fe50f5e28d85170b420f5a01bc7151436146c28a80370f361ee492c841e806f1c5450d8037172e146c28c8b448e2b00dc1e88b96806f1c5454d851b0a3214545e4846b0f0e1e2c3ca87910f1a1c243a787c90f6e12ec20f81411436496c0648b650d861b0435d8519048a0f2c3288075174e203c4068033006e39d43ae87f714a62b6406985e70462483a5e4c71502862a6a5dac07f07b11efe28b851901ee10ba3dac7970f991c5638a8b970f7e2ed45e487b50a36145420f925907a2286a5a2c3c516892f2628d85170a321e5c3dd83d707b214fc2d0800b00fe2f5421a8a53179211fc7e847bf8e2a2e5c84487be97a3158c1d347bf8f7e2f542f18b24968b2e9c3e7c04d07591efe5e88715172e010428b85190ad216ac1d3844d08fe2f243df842d0bda153c5a2903f0f9d2d1628b851907d2269c1df8641093d1f3e2268b4517911efe28b85150f7e1f3c83a84ec968b145c28c842f085a10cc07985ed05322d12579c51b0a2a2bca92dc51b0a32011c02b83ad174d2bce8bb924b083d1c56592871515b2157428d851522ee1e343db841f050620f238ac03f1d7e454c10d8a1b007e009492c871500d2012c57982371d7d1c5628d85150e2a1ee420f525981aa2c9285ac6fd071d2a462ae8a908def078c37b4eed8ace42d4776461d83d6301a30bc6170c3a052a92bc3770c761b92169c62f0db20b4c0ff826ea047024c81152538d96104270ace150431328692982c3055a328292ac64109493ffe19a8ffea4a731cc1578d02a4a33e8c14a45fd8c0217f4372524f817e09b2926c2410251492e3dc878ea49317dc2fa86e4a48f196c8d452458cda0d0a31bc11b023a3cd231ac6370c6a153a921c1df016a1bd42e8841b1d014906280852aa47f0ed446881c3082148f614291e6a4771c048c752398b1a164c75052378df21aba91ac6ad033548ce23e83a6a46318e4252522f884214aa4aacdb308c6365a426c955109948b62c386e492c315142a68960a45708fc77552298dfe14ba4b0c66912c1489e00d8f3500aa09ba898c49522621232912c1df0709488e6c78da508e2324a910c919068e243a90fc54d0c593c7678e8d931b6611d464b40d78836035a867c3530dda433c80d521d8b52170290dc5070d6d48663d78e5ca35f04e47fb8e53231646ba90bc6ff1c8d48562af85490b523b242cd52138456483a772c6f303ae3b928b8c16d02e23232010c02122e148462aa9180a3df064c8f751ab8b7646aa414c1d9105104b631e812c9def19ac77b51558c7a45528bfc02522fd483e2ab917a8a1341fc284520d8dfe3ce213ac66b04e92f7e3228bdea317162c8c5500f86ba403a7d8c3791f6123661848914861b23641868309130514c60f68530a22344441ce4939927a12c449c51f1a3e211a42358c9aa417248c20b892aa41316bc1f44f3190f2245240bc8171e6211ac2288cd28b0b01542c252078da61b64253920583761352901c4ed24031f3c3c74f1d9e3a326c2378c8e9e3b11cc2388d9691cb109c07547418b4a1d043b445e98de63c742f448c1897223923fec7fd23cd05e637981789167232417c88c0906b20d4459488d911a24728ffc7fd1ec1478e23783a08ffb1ff48f151fd88aa119c7044cd188da11942298cd0a3f7058483e51f98ad21cda8fbc9a1082e264269ac8171e62114469a48d991b2)))) (q (q (q (ReplayFast.packedGroup 6 0x16045a18e910d190e0e5268029070628541e98bbd0c622e442ae84eb073e1e5439086210ca11a365e982ad1681198e20d89968ca3026c812807f160243845d8463187060c2a310c0d3163d14ee2f18b1e89d7113423490fd17a510f67ea8ebc877308ac58f4383949a00a458f822b019e0ee45d8807f01360e0c38e43b98a3e148c8708b010e92155c8638bce87071484291804b009a43fa185c3d11429092601c90be840b01f418585370a6a0814124430b83ee0c2c3a2853b0f320922185ca1903ed0b4617b82890c62198c373860f05a2201c32842d18ede1dd41684277a01e055c785819d00723f120d5c639093d01de31086190a9d00de92c8415077214cc03b80370c121afc28d81ab034e1aec306830b0d1a06c41c1843d04ee10dc2754383877201dc01b86090d7e146c0d581a70d760e0a346c30b006e10541dc860d0a6601dc30486bf0a3606ac0d386bb0a5a0e0e27a84ea8617105403b851b07721e3444c4277882a0ee4306853300ee00dc30486bf0a3606ac0d386bb0a3226144e3835504ee26dc27a89c506160e0a306c6fb09ee14aa275c97b133609dc4c8443d89aa1b1c29543bf8a3614544dd88a7022a0efc32d859911ba048c1818a6a877f146c28a83be880b00cc4074121808204821dfc9cb096e26ea1dcc51b0a2a265c03bc0770c1a41d420280770e061bec28c83b9087a25fc4d683bf09ea12dc4ce43bf806e182435f81a70d76146420a915f113a0c2c1aa8383877e1a341c1443d877201dc37f8519135510260f5838c880b0ee492e43bf806e182436081a70d76178c4ae43b98c1a01da1dbc1ed0a590e167c4838480ef00dc20a843d076e17e403b83b522950ede01b8561077101de20a807709d60edc21e43b9882a10f403b851302960efc9308bc90a9e0f843f981c9080a1b9203bc4eb087a102403b80370a2e145420a83b9139d13ae204924b087a105427583b51fbd13ae21e840900ee145443181bd080e13ac368884f09a9218e20a843d081201dc28a83b50822481c427c437134110f683a84099efe102421e84f524b910f620480770879102620a8e47036606d47b343b988f2218a1dbc4c510c501de28c83b70a2a01dc4d443b780ee145c28c84150a6614ac7b989a709b601dc27b83b900ee00dc30486bf0356069c35d8519076e433c44a43b78c120d5c1db427786aa0eda03bc41500ee06d40e182770812391c28b851513ae18e4468440980ee070c22680370c9215847ca88d084ef01dc20484eb109e1054202840b07c2190401b856104ed25761c388d592e21942427c409082a01dc275925f080b1b4424e840489d707240e18513082a1b941da84a7099a102a204c07703861b6420484a4876f13ac7f18ee880ef00dc20a8077076e213c2fc8863876a497a427c6d9089a0ed465143b7882a0eda220c56715e501de20a8077076f0ed420842778bf2153a03bc0370ac200dc20a80770bf2052a03bc6d924be128c2019140806f00dc13b8415109e391c0db81b5036649641db80770a260efc43186d902961104251486397921b943f9863d07c2153a01bc27724b21054427852b09ea146c4c88277082a213c72381b324b214ac27b8f33076e00dc28d8ba524620f2c1e285990a36218c46a806708d2280a427c41524b209dc1db86c912ba213c28d899104ee213c37d86ff006e146c5d2495d89ea400c0d9852c909f0edc306c415099f1b2c364923e877f152c1df9260876f09dc28c83b7099e1bfc4d544cf8a3614644c9827724b2105429584f50a32267413b84151c8e06d492c8f731e6614cc03b80370a32133c3069265081e213c0d581a70a3225fc44e83551f223eec774460d963a0f1420644cf84ee105492c852b09ee0ee628c89ac876f09dc92c8077006e146c28c841507720edc306895d0a56391c27b81b5138e133c3f9495d806e0edc30682770a321bec4d644cf963a49921dbc51b0a32264c1dc827724b201dc20a843d09ea14ac2968fe9036206d41f08e8b076e104221ec51913390ee6324827724b200dc28c84150d9614ac27b84f51e3109de92c80370a32145420a9263077210f426783b504ee18444e94277876a146428a9265081e25742cc88e304ee47c428c8515089a184c4ea82750245133e20a9263006e49641dc843d24ca49a221ed2630a321454935843d082a498c28a851924d910f61dc926324b201dc28985190a2a105493783d524ce273421f843d0296102c20883e3099e13140da81c91f9e1252937d2630a321454935c3b513510ee6931925900ee146428a841524d649bc93883b50772273421f843d074a006c0a583e301821fca938c5190a2a499c4e6843f087a0e9423b814b1fbe10441f18b64a4df146428a841524c60f14936d25f135149ae01b807724b2498c58e8415078a49a6205840d0db2070c4689074a4cf11049304b1d889a0e9c0208465163a1314236845315194996234846508a62e3c2628b8aa4c7145428d8934a227004488943e7886e455481084a10da219040dd85c90a9e0f9c26c52618296102c20883e1038649542a751418376070c8a084d8880b06f420284d8a4bf128424f81c30db2104292dc51b24b5496692c925d8a2e14644d352418df6490292cc51b082a492c92c83b524b7145c4ca52598a36145c92c8e470d921b2c92d84a4a4b3146c28b81b3036a) (ReplayFast.packedGroup 6 0x2b0e01b8ac2948b00dc5224bbf806e2efa5d5c03717552ee601b8bb8973b00dc5ce498d8a9626327f5c4e51fd529f62d88a7ca3fb11b48fe48f783aa23da933c89d19b233bc1138beea4cb02f43f94f978df63e5a5bac03716e949861108c14a4bb06d474943259aca0c946ab5245a48a0d8292ccd071a2a0a8463b523fa0720c8291ac6c71e4d25c60ef8970a44b0f1c25252079d461dfc1bf4dc79bfa34841568dc6a3ff19ac359414983b2019c0a44fdf867606c47ef833c9edb3db40528fb4a3eb160411e8f14a3e70cfc19d85b5223d46060f184170ba23b8a8b8c19322bf02243944ded88e2117c6f6514b883a20ea8a0ce1f1b1944be0128e629bff11a42298dfe98ab1194231844f1c0114ee29d8c5498cb31946fb816d1975134e26c84d30cd61442771c6f51dc52276453889ca20f1b4c35950ff8c760bb287ec6d10d6543b62838492a1c31bf48c74cc59c1e331422a8dfe92e317444b850cf889e330a6f7ccef23ca35ba5c8cb9108d211446f750c1817a104a85fc4691b21406e20b85d102f13ff61aa8ffd1f76406a6fdcdfb08a237d2391c0670e45422e8459224a157088410e8c1082eb07540a78174a14b1984376868ea0ff00c42ae8aa921f141ee1fa91810f460f6a839c157067510d628c851708690e3e380838ea0e308dc10b506f8ab22d6a1cfce67073d40b636886c70cbd081e2bc8206942b1b443584a01942a28027eac1d900ce44ba141c6ef05053a060da8fd4850702d420d85d105063a022f4c5d10bd13fa616e82169fc7079c8164fdf8d8e0e4a6b3cd671b660ab467c4fd584b609b27e7c1bb0366067235cc0c70d711dde3bb81509f4b18042214f959c663fc27c7cdeb1a660ac46fc4f899a5637a415b8cc69eff3dfc15f8a009eff3dfc63d82a918d93dfe15382c11a193df635086970dc93d9e0f58e96922317f4224452792220b4448241d783ae13842934ca19efa143a407cca1101d3d960f692169e33169c2d486e49e1f3c3c8d64b3196620e4a787cd231de702843fa4ee99dfe153c2d6826c866f0b8419b4ec19f6a07940e680ed014638da745c69d0d4212526e4c5a70b5a3d7a673c19322bd2f4e7f8898f17a532be2a290aa84a309442eb8f5e99472bbc625c10d1ca52f4e71e826a979f1bfc7b94bc3887604cc3454bbd924a12d44954bb183da03b25d2cf0f10a12e8e5d18cb708d233025d1c46b08da37d25cacff11c7922ee45d88d680af015c03a4b298dfa2ca25c8cde308a637a25c4ccc708ca33125b4c68b06392d76288850f098a12425a5c02b1695022e2d6808a9697034c81243bb877643025a0c981095e25fa598c1b504dd2c7e05e80b707d92c768b380ae962317e4220408ba20e095c045826e9603459c9134af98d4e16fa579cda908d2363a3fac0bb04dd1a2e31c84a28bcf1a2c3fa85e695df19147c74acf9ad60aac64d480f901e34aa55ec4c518152ad61da842317691b9e3738f36949b11e452644cb8b66132c1f74a95a0463f5c1f543fd802a0faa046c08d07fa0faa53bc4f90245296e0098bd0949b17e450cc4c50891285615682bf0586327a500ca0105560af46e44a0199820a9465349d5841209ba4e9c4e71021271e7798624938b067483f8198935711bc8bc49a786ea0dcc83749a3898a2b72093c485024d266e2908fa485373e8c14d4971850a106c8ff495d8ace170a47dc49522da1242477c1390c8a39741778209064123b624188eb8ada0e9a46ec1e5033923462b381fc915f1c5c4f282251549035e05a80d68bb70abc67e434d817622b413681cd0bb6390a168c34d05a1211e06385fd108d22a612a808b1ec91c8e14182010166174c130872301b1229e10f8221182522768fa8d3c912b47cc6574863929e339a2c2c6d90b0a0bb241ec58f0b2a153a407c1f31942372c1558cc6900f201c25b84ad1355201e4ce84b313451d262a485450b351c7676089148dcf394c71946c19fee462c5ef468d86020d4c30782c48ca30ddc0988c4b0c6318ec175434b819e026a102c34b162208145a5827b0e2e0dd41bb837906e623bc47e8631059a095c12a8b310a9a296a102cb11069609ec1a58b11040a41cc38b81c9036e0ddc1bc837311fa08044578ad7048a039a1a5c37911e108161028b1106ea0ddc1bc8af90c6223b4475834b1ff21a321a5c34b16d20ddc1bc88eb06ea23b453b86510d1b0a2459846518dae0dd4367837706f20dcc83d909717122e541b1836108c21abc28388f286970de41ba88ed06e623bc36b86cf068a0d2c19288fb1662425c358420596220dd41bc8373040a41c431888ef068e23b2102cb110e2e1a34500822500962da4838863115f22af45ca86c1156a008c328820506c91b061ba81b7037e0dcc864836306c241ac91a468d962241c4318871706ee0de41b99153156a087445488ef11d6091417c8b4a8ca30dd41bb8ff9214918c638b825f15f1188601a81248a7745c461c816f189d13ae44d89a509d226821dcc07d00190c2e1858acf22a628541dc8a9502520c2c5678241027e2d721dcc30b159e0e0e2b28f9c86170ee45c8830b07722e441e68bbd070614ec5e7438387722e441c183cd177a43b45d88fd1078a2e8c1fa84eb09322f0c23f8141152913ae290852313250ee62758a150aba0ee441e44eb8aba2c7c41e821b045208745ae8aef00aa)) (q (ReplayFast.packedGroup 6 0x14342428b990aba11340ca851d0a3e143c33c86ad17ae3bd43c787e91c7e16f4582484b83820c2c28e851f221512a61be8b4914ea12a459d87e3156512a653a837d16920704185851d0a42121c32d817286fb23048a9837d028e27ca1bec8c122a60df425489871182454c150813f13ed12a64608565095208dc0fc44a9a50e17ec0dc88c1038e0bc43668e930aca1b6c1768e2f052e004c2cc81fa86fb1b340dc82f11d264a1c460915303820c2c0e5851d0a4200fc2438fc510960a741be89f71f4e039c51880cf10b6217c254885c9f4f070418584870a3a147c890484b807e3e9c0e0830b090e3f140e586df04de0bc436d81c705da14348a9851d0a3e2b8c59782cd22421b340dc82f11d26072c073884aa50f06e40e382f10db64a1c0ff82ed0d9a3a4c32f8e2ea50f23042b281291f3a08dc57a82bb14b9434e127834091830c0c460929303820c2c9438adb056a2acc0ca90d32236051c4f4528791824a4c86981c106160ae41588b7f032a051c50e911b806a4432869d28725122d1a460c14303820c2c28e852111822964533c48709592306290852305e21b6c0e38a6705da3cdc17585fb03820c2c15890d3118249ac22684870906412453d48c183820c2c78985210d564a345b78b79090e12644608122a1a70bc436d81c714ce0bac2b081c10616434c355928d090e166480450d38ac216648964a6794ce446c86991f5130e299c88d90d323ea0bc444f50d394ba0adc5504a6785e2070418581c70db607fc17690d3251a4a4c78986ab252a0adc14f8a8f14ce15842fd862b052e1134241801714f64a2c2ae803115020e7c5b95295a1a6050c52c5293a5262b6c15d8a58a5270adc15c8a9ca1a70bc436d81c703fe0bb488d86cd0cbe0bc436d81c703fe0bb417886cd0372434a948c1c10616113424290491731446e17881c1061638b4286911b15560a74559528f8cf21852946d28d251e29b41588a74a51f0adc15e8b48a51b2abc52c82b315654a2e2908523227141c62c09070a5130ae4555528785460a7c56d51bb844a46ea89cc57f0781425624c8b73212a415a89bc035023d2cee59d8b7f054a2d1a89ac2d50639440e54082ab166d435e571822113fd39d652e822113c527b64f68a1116e7126473a4b3b855a0afc5974ac181a210f252ac51f0a4243ec7619285151d17c62f785f11596435c5554987828e278a44fc141028627f23e9cb3f09322cda36aca55055a28c2270c41b137513765e582ad167d070628e892b0382059489b41c196e613740e084e109b6261c36a86cd0a3a148436d8525021640f430f87d30fc61abc1ae90f321ea440c1e68ac517820ab459d44e1930e148425884b51339137628e88a1096244d20e0c4db0372070426e819b226e138426d81c1037213740cd851d02262282270c51d0a3e2b0426d81c1037213740cd889f09c214742908987082e2a241e68495209b187c08549878a3a24aa26ec51d1256261c5b986d50d9a136c35785210a3e249c49484dd095e249430f892c96e7147428f8ac1925624a426f892e930f147c2918eb50a422dcc83590fb1d86261c7e8904d250a44e45db82c315814a165e582c3159544e625f845b133d413628f8a85151e413453d50fba1f62a7452c82ad14cd43ee89c8b4705562b6a4c3c4db16e6123a44fc51f21f6139e44f84e7130d227e44f84dd113543ce2a685470b852dce2e2851f09b614840dc81c10ace1aa42e1819d0a9a2b1c225851f0a463ad48798b7289c3147428f8523132a265c2708898a1e71474290851f250a43cc547528589b606e40e0819d250a44de2589136a50b147428f89af114212fc0b78b7896e7070426d81b9033a2a145b9816f110d440e24a910309154a0e2b485c2a503003c5b150fb8a3a228428e90fb134144de89b9134908f17742918379108d49fe0088e0aa4fb00cc7e549cb896e12d44e547e38aca1f8a93dc2411dd515c62b88f9ca4f303dc22f8430a4ef11fc880463d8c7a04cc25047f78ac2196c89647838f061fdc37485d3083a17aa64ec2c3193949d631c865ea4e72bbc18d52719aca36a41568cf6a4df35f467782ad1abd3fee37985ea98232fbc7fd8c10a4db326c64482ad18d522e62b388b8a4d7158431544ad927212d4256894480b7017c02d52698b2616342a74f638de63d8a746cfb50335238e04985b704b1237e0ab835d11b91ad674683ef0b661ad2460c8c11eba238a460c8c10c3e12d446f4d019a4a0abc6804ec5a03e039a0b1c6ab0bf2058c4bb47e384823b123e5c561090217e432d86288c7b127c7fb863d052d130e33083b1075a15d41fa87e30f96130a743c5691d0d3b5e0428ed69d1f11ec747524f89ea14bc0d99002a45b0104081847f02491d563aa82068f8316042b086591c9e49242da854e8b07160c91643b38af2013c12f83b30f820b3a54ace3d152a48249274b0180de2c0407646018c02131c22552439c9e16d403b45db8bb633b28efc02b073526362a3898c9bff11946ff507f88ae41fa83dc55520f53dfe1a28f7e914f087445351518cd6477a548c03115213996142924294fb399453e4e578062395a457d151115d26ae2ac89aaa47b077c91e4fff810e3ffa543c037150d2c6601b8b18970f00dc5c34a0d806e28325ddc03717752bae01b8aea967300dc59c4b55806e2d5257ec03715f9) (ReplayFast.packedGroup 6 0xec42bb85750382144c2614615876215dc2ba81c10a26276436a84c38976185433086eb0e86130c3ea46d58a3a148484c457383f604840e38b470d9a2bd20e5c0f709ba03a40e0830b0e121e2c0e591b30ae6113451741cb81ee13740fd90fb03962a740a08a1c83971e74386849901d2048436f81cb0586156c2f7845313c610c407985f114ba0b5411d82930ec21e922f8c0230f421d3c29e45738f421d3c0fd80e90242071c0e0830b032a46cc46084851732281459a855b00461b34573853d844207da07bc44503f603a40e0830b15b617c4565849908a614f455c85730f3a1c3421880f714b212148d9457389ba27a40268445159612640e38aab01d2048436f81cb16e60ec4550857305aa08ec3668213002e460c136453d89ba27a42228acb0932071c55581fb15b617c4074812103820c2c8bf878b0e121eec5b99279154229643668195118114269458a0889bb142426e81fb024214f487d8a55153a296422983cb03722a0452e804f0af20f4453d8031237e40ba29ec44503f603a40e381c10616065401a91b3023e4434226848501e62d1c5558b3f166a17bc2ad89de8a13111407481c703820c2c2848195006a44341e587d28a1313740fd8a5509320f2c54044dd888a07ec088928507960f4424884dd09322ea41618aba89bb07ec222928508aa14742908523136e27341e98417083307ec5e082c3158903a607481fb82421474290865b021503a60fd81c703820c2c26e80e915b62d1c5bf82bd153a04042848621143a106429e9089173114f622890488a1303a40fd8adb16fe0af454e81c7168e137409081c1061611342428b9900624a4420c8a1d07962ea4817878b0e122dcc0dc8af4883303a40fd8adb04562c9a074c419038e2cbc0fd8ab3058629d408084dd02420704185845301d200d41e5910d16de04940c9848514762db4014902f0f161c245b98ae30373015436640e989ba114c20c81fb15660b0c53a81c10616072c29081b913fe14f45b68485078a14241e68b6f14762ddc074849901a221d229ec41913fe137422981fb1566156c090917f0f161c2429e823b15c62c3c5b9804b23762dbc1e38b768a7b10640fd8ab309ba114c0e38b2f024214f416a90d7209114f68758120883313740fd82bf0a7a2ae422e82c114b2071c55581210db61e2c38486d5154208ec2c082d50d9a3c5400784188db715640e38aab03820c2c8bf89e9006a44340c99179144d1b560fd82bf09ba1b6c20c83cb0da91b6e007928b0dab2dcc55d46cd847642f220cc2bf03f627a426e853d15720b0452c81c7155604840e0830b0d9a06e48bf878b0e1244340c98419154208ec16a90e88833289c4f481cb0a3a06e45b98abb078e2b1407480d1083114f615f82c110be296226ec1fb088a2b2c5e582bf16f111160e0830b08563c4c2228a5486fb196c19041fba49a04861be81fb16ce04845a482bf05822abc1c18a6c82430df40fd8b67038e2cac0e0830b09ba2abc1618a6d0202065429e8b4f090a048229ec37d0daa2d8436681b91d2614f457b81c1061607ec5b384dd155e0b0c53681950a3e14840e38b2b1d862d6422e86db146e1d7c19183608db70df426e8aaf038e2cac0fd8b67058639b453646d586fa070418581fb16ce137455782c314da0654425453d86fa07ec5b384dd155e0b0c53681c716560cb40e0830b032a1b340dc8e9306c113761be81c716561b7c0e5856509ba0cb409481fd046e0044137825489bb0df42b28eef15ee0df451b915313fa1b7c0e581b9025208dc570826f1616039c12f80cf106512a600c825a83f71474290810b06fa147c29081c716563b0c5ac81fb14da115407b81c1061619242548483169e00bc26e8aaf113e0f2c5a98499205e1e2c3c887090f761f2421884bb0a7a0eac1e9841716ad13762cc812889530df40e38b2b03f629b42b085fb03820c2c31586ab251a454c44f41fb83820c2c28e852114cd071e1be81c10616147429081c705520a9c15284a903f629b455784871ea616640b944a98daa2a720fdc65b068a1b340dc81fb048243920fdc65b03820c2c28e852114b2121c0b941c7850e0df425482af038e2d248958b7f0cb6090436681b921c9071e25482ab055e0a1c1be81c10616071c36d84dd05d62d9c5578f130ade2d6422a885b15c208dc838800f03f5216e1be915313fa07041858f1316b2012c42d909516a5216e1be915313fa436c51b856f078a4a2c5a783c7001e2d5c0fd88d101a2086c7e48b6089bb1374254450d822e213226ed24d0556044414381c1061643ec7899247159611342418ab909ba289c28683cb157644cc386879123bd14360a089e889bb070418586ab0a3a147c0cb850e89530a1c1be81c1061612a426e8a6d249a43ec52c8f13248e2a3c226848314f61434018855d050e0f2c42e91028a1b278c531822b209113761be84dd0a1a0e0c557450d86fa0704185850d09ba1b540ca84450fc62b2c229885b144e46cc2428ab90ab200ac460928b10ba2aea460c00f1fd9217e0e090890615216e0e0830b088a1f8c565845303820c2c0ca884b15aa111456591b31cde121400b8ab925162aec899870d0f2245f236acb670fc62b6a26ec1c1061606542868445050e0ab426e91b3089a12145cc855d0062216c36a8e6f002e4a2c5d4885d955244ca42dc1c10616))) (q (q (ReplayFast.packedGroup 6 0x37c600a903111810f9e24a83e70a1d1f7e7fb849502e5029e3ef80a69bbf0cb414a854d227d36fe127832d1a9b190c1774d39848e45a47774cc39986091a692c08f04b5340621d84a099c708ac1128ce2919b12c44664ce599ca143a67fc6750ce249a2670c5211d21206e035881a99ab38dc18e4cd383222d22438c5590aba46ac69c4343868619c44384c758ac21854312480f965e33523eccc75101e47043ec4cc38b0215da659c32d1cf2212c2dc4cad8c2a17f42484ca58dd6170a651c0391dad312e36c86cb0cbd2f5e6258e5c979744f420c4bc18dba07142524bb78ce20d0a5c1c6d117052ea6891836497331bac2e04b8d81463ac212bc5b504ad2e0e2dc864296ff17240e646778cee4662053c033014e1e725bcc56721592dde33080ae95eb005457a433582261cea12bc33504ad2dbe0db81c901cd095612a8257002215140fe421191ee08425b6c1e503352d9e84f829696771a6c59d4b6181ca037c0e64b5982ba110a5abc64306150cc6368833105d5085e02c821696a7346c67f82af18dd2c9e68c8b2719652d3e37c857296932b1c73748c785f2231a16ec2dd061518f673c863c88e311c442d499b90b611d47924641933619042a74b478a9a096a43bc33506c521c633a854e882f21c420b8876967f00ec8cf4b0b96163bba59dc6a506152cde59b847108e637a259bcde508ea37c259ac46f19612cbe235846d08ce380a596c13b14f9190e321863f0a9d2cae2d9830a964f0aac6df4b0f807a40a2585c545227d2c160e6899b0275022e045826a95ef16b42a74af5803204ea576c10f1e692ba634c86a306152b9e0db81c901dd2b8e2b28eee95c31cdc1374adba33a465a56ac08723e60952567c5891fd12b2e0ff87170a3e0b8c375854e958b08dc0944ac183fe1c5c0e68e370aed2aee37c86b094c715ac5314ab9a0d603aa559c2171f6a2abe71b81cc955706f40da819c830306340c081cc955319143754aa18f26008254eca1d18ed2a3e2af865d1e552a2609d81cc950b377c1618ca8950304044f949f793ee37e253dc635083129d637c865e94db1a7430a4a67882610a2531cdc90b85297601e80aa94b33ecc2e240ed83d603b252ac2bb1a49292633080aa9413040400d46898d061a246c645db9412176a520c117022620aa38dc71b204928ee75086ae946f0adc15d8cfc94630adc67b4a27820a04ea50ec2b7057634ca508c6d709ad28261618ace940b155c2ad8cd69403172425041d780ee075a4ffcd151aea08746a649fd844608a467049f7858632ea4f9c51f052d27b65e484d693d3208c7b48ec293c70af415f8c9a93bf277c15b829f1949277e65682ab1b75276e11591e493b314b429581b32089148e291901e936f079428e498794023404638424d849a057c7c6826c92230cb441148f780ba01640e648e1837a3acc71285d508211816086860515e123460128ac0915315b4919489f890e416a43ac4a30266049242fcb7d055a2cb242ec03507e1216e42d885d19a611bc661485d88ae1164663485ba3d23352425c3ed07d616cc26a4833839a3ed41f847d58abe3b9c90e47d38c8a04e48d78ca3003640ec0af81cc80b7016c0a3814118dd016e5f9814317b9011e023805a8f83011c7e5479d808e49f23b0c0470f81160e02385828e87011c92846eb808e3c62372c04712211b7e0238f7c866f011c19b46db808e3b0236ac04711510a6e023829a869b011c1a64651808e1942332c047229d19860238ea48bfb011c2fe4615808e49222bbc0471c2915d602392148ae7011c92b4523808e455a290c04722d5147e0238fa28a3b011c80c4513808e1992083c047020d14260238fcc89bb011c7d844c3808e39a2222c0471e2110c60238ec88833011c76743fd808e393a1f8c0471c810e5e0238e388617011c37241cd808e07320fdc1d506a2481c47b41d78c6a197a0e5c04702f639020e3c0470b62490a005c00b000a026a0e0c055047a3dd20a2c3550ded04860a781d681f3151c2cd40f78a9a0fc2074c54b0c51011e090924d09ba03a402389e902822962023c0e9008e137422281fb0a3a1484291814501ee3cdc1e383c5072e205c24881730b3223840a08e7481ef07ec54082c3175103a602380e903820c2c0ca88c101ee4a2c55d40f789ba011c07481c1061606544608509008e03a40e0830b236612140ca88c103f604840e3928b166e2ea45c18e6d0d9a45fc5208ae90f2a08843a78e58808f137422281fb01d204840e381c1061603dc0238b3f14aa28440ca91b3118212147368023089a2e34524902f0f2a1b343a78aed04423962023c4dd01ee072c22280f9093207ec07481c106162dcc023819521f610641fe8145009a0eb41fa83cd072d05160fd8a1d0586278a023c1cb16e6111426e80f701f203a409081c703820c2c02391b31182121459a86cd15cd011e0e58b73088a137407b80f9093207ec09090fb08320f341cb83fd07ea0eb4023804d02890ff6090851f0a4610c41618a5d150a0ff4366443183f6147c291857307fa2eda20cc1fb17320b0c53d439788322a2207cc1fb0a3a14841cb80f9092212b207ccb7301d204840e381c106160654460857301f227dc0a2c6cd13d903e624c8451006240bc3c587bb0bde10c400480f9085a1e443e487f116e6157409081c7028a185436689db0daa) (ReplayFast.packedGroup 6 0xf2c1e8858d0b26196c32e91530c760ddc4c79017038206248f88df7242e2f3c29581cf036606d426d82ef08220a1c2ea814b11f60fbc147889b0c1a25cc0898771134906261bb80350c4244dc00d88e100a222dc261841103121754685498f931e3e5272dc0a11ebe46b2720d01723592d767b6802f005630e238dc5a30e3513ae8f88b5d092a226c2758113192d28de51b8c6b0572326a70acf2905aa324c1558d649a0f0b0467e4a3185520afc68348db9462324a0d4c30311b505260a481a9176214cc05d91ad029206a47b28533064238541e88fec9c2b06a45298148930b1bec2e24979969e0c5a45dc4b1130920be4178e6c860b390467841a98352052440483cb2462366a0d4c82502920c141e581a9200e202408588bb1fee1294140831d0d9227f48c78978860b20941e883048e6304048f0430582920f2c18290071012042c45d8ff7094a495418e86c91cb63a948c7882f1e310c161e581c11e563b7c2af8321061a3c620a4c8252362052217cc7010c763e8a0d4ce15021505261e882f9060a14cc81a86ff179e14ac26d883b1162236448a88870dea48f41a8811303a61e040d48731029140d61908fed861a0f2c78c430585f20c141e59035006a3fb46cd5045830e147281acdf70cb63ddc78c50318606235a7bbc303116137de7f48f10860b0be41e5810b11763fdc18e91f51e323a94182900c85f30f2c2af8df70a6640bc90b858d036a103403290f30b8a1cdc84e8ee91d422d3c7bb82f8a05f1d247cf50298d4e2de2813c507091540661bb863b0dd5176e2ed926c9bef1da403290f30b8a0f2c2af8f9f22b242742d4874908162d3c8fa82f906e63b747e583fd216a1ab489b8eb123e2125443242f985f20c5c7364ccd8df21aca5abc37716ad319e6fb8c6702d633327cace9506153c267ca90169cef02847af48c7918e0bea46cc8d9116139967eb8f090d7120d60509227239120be4bc830910690be673b882f1192399417c46638cc621aa7f6c639246240ac404927e9fd3452c4954fe79dc22002733c41111971b6436986070295230e73390e681f3152c07c42f991860be44654fd39afa322c23a8d6e9aef35bc645845f1aed3f3687f88b39cee22ca432c9a1083a21924aac95508d211946c944e1883a13827e5c5751f3d3ec60a584109f4f3bfc1374f6d98a2009c64748d7905e107446b4ca58ace1a7465249e78a86279a78bc02b2221219e43684b310cd1da60098f16867b113419e470f8ed21c3c84245099eda05f42844fa3862240d23c1c2850f052a3e2ab85bc82c711e40b149ff80563f4a4c6c54d1319087e10f89fe8bcf08ec547424d817e093212dc4c508ee15141f780190a8e1122038c32d0a8e15147f3825a80db01c4036801a888b07fc22241d383a6422a2d3c6e90bcd10f6012843c869b0de41a6427786ba09da19bc377066d15d62d385749f1b322c67782c31af93df6207918a9edb44dc07f8508841b3974106836e9e5f0af415f8cb496c700cc5b18074975300cc03a8015012e2ea40534f25894a042a5c4c10b22aa4742407c463101d2cbe5978b889e3331346ba8d6f1ae235ec83d8d7296832d044c1480f88d2203a78ac491092a13f42254f139b2e33cc1618c8e943b287482348a78bf6229a19ac1d10669342615f82a91a11380671b82ea88e3116c2388e009d1f30bc1158d1493db123c1d344d989b23a3c4f64ec189b211dc4f64d45860e2622111c1090399024604885b8843f1c5c10f8223154927fe4ff87168afb15f41854ca18b92128a60fcec1194212525fdcbfb183e35141108cf893373c944cd8f2f10b50c661b983188c03180424a46e5820e1b92320c641061525260ff871700aa3b5447b488f84ea25222edc1110bb5179644785e51241336e8138292980722746778bf3044a336a556ccf124c234fa453c5f9021d227644e88a7045608a460149ff96120874556409181220faa4fec9ff13fa3a9210ac8f704293c4667b8ce399260b0c6d44c098146029400d4bfb99c6302410e8bfa936f0da44db83629deb04dc5c64ed7862e40f2484c37b111e0da46b6434f869e2422767c61520b9288e1a48a22911f0d4c1a8888e9d9311d42308df28fa70ddc3e949e5a48a0da2113c7171d92089c10f89e49d931c5c4fc82211559084e0ff8213088b1c5c2224da195de462c5684d9b924e12c44954d83924e12cc49645a59aa6361469f8d810b4a360a6acc28f062d28460df8a1092d33db40ce433d92ce205a0adc34102b627cc19e48e986ee38dc00d81cd02120bba469c01920f9233e2758d451b4a35646d085a51b350bee46982fb12d1233646688ce91cf239c25888e89d83125424881830992143a544c4c31511139e27389af1342138c4504d0182663402759cd6f1ae635e46af8d7720fe33ba758ccf719260adc6ba4ea599ee350c10f8d749ac733cc6cb82ad1ac539d61ba81cc982f205460b4e6d9aa235d469e8d730b4a35c2734c397020e124272cc5c91c6e15f23b1c3bd003516962d2808107ea1d8c88446018c0212422bec57d0c8d393e28384949c8332341618d8c9c7340ec8c6497f930612cc4bf497d934220444be42df85be0c6a54ec143028e2f8250eca9d143a0ae46674e25a0823e2c1ad8ad69c17190c17540a78066382c053408f811e46da70ac3cb1fee47d26fcc3c722a9)) (q (ReplayFast.packedGroup 6 0x1ac42e80750032041c328902b23ea2bd432d893880eb015c32c865b1d260f4c03a80a1160246b203ac3cb00a20f4c0358405081a00cc00d808700ae196432d8e93242e3ae408f83cb07a6015c90b91f51fee366a029c05100a601ac42e879d07a6015c90b80550b1a164c75c83cb07a200cc03b8ac716ee02bc20281bb010e1034042807515ea028438082f924762a2421881ab17921b9203ad21723e201d437c92391e2206a473685db1f960b5c1a686b0810b07047228c4b160101de5c684ac80eb1444467405380a21e7402b80551d720f44019927f0ed201d480280a7106a2ea43e080530a3a47c4910830480ab0144070805700a23ae41e983cb242e015432c865b0c3e3a4c03b837906ea071410f91ad06c648c419e8b0c80ef01441e9805700aa194c32c85930b1a01dc2848b6300d621741e586190f3a3ec40e3865b1d26485c75c8033010a02bc12881c1235a047e4178eb0810b028c5598c090db62bd411188d680ab015c02a837306ee0c5c827405580a223ec06e806b00ae01541e992170b1a164c75c83cb07a200cc734801b080a302404386611a4e021457a80a105f248ec4a68657023e10641f34085881a39a490b858d0b2639bc24a8491010a2bcc3008f67063e153422584fb06d2466c79885a4863f153c2ef8a7b19c902162488ff71cf2176a02ac3d100a20f4c019904b00aa07043ce80751cd2006c58080851c4e312a02bc05100ae03860708b6280af0c7c02b80f920ba01445b1806b07a60c7c02b8eb907961d2442e88091e1e14cc8e8480990120c743c648099fee201a3cec1bd01ba1e723a4c05107a60c7c02b83cb006601548fa81c100ea3fdc05d86db163a1b2c7998172863f0dcc1bc8377235a0c7a02bc05111f6037458f83d301f21d241e580570ac2166c7d38fb1223e3a6431288091f661bf434a852080af01441e988fb01ba01ac58f83cb07a200cc734801b080a30240438d2710ba202429980571d26102487086c7183e042a02bc057063920268d68321061a39b218fc31f10112c7e02883d307960f44019904b00aa47d479581c100ea3fdc2b080bb1cd22c043658f3302152bd677991ac90bb0374070885c95e702bc57a8b76946f062c0bf81cc814f49fc028900506e61c040f380a7072524e64598d771271286636c8b829337150c7a242af991a36341578d60931f341c635485d872e302442e4223820a088a484cca50b891f06019817b030a1f0247dcb6300a30f4c028485b872e0492238c99b10b611cc23848e78dfe1bec31345c18ace1bac34985c08e6b1cd488748e181420c2a1a6c297052627cc7e18883065a0d32466d16d0a9a2862462cc4902e5220671585fb104b04240828e75052920261868b088f1b28dc7c644c98992112a331c30305ea231232ecc8b1afa0abc6af43e1857a0f82315d0f30c5116be4ff8d5087c30aac6b0439d91f612442a683e108950cf64738353119906e66788149a09235fa076c6a70b8901461e881b901da3b7c3d8805081db46c4028406f8b5e16cc218874880a303b402881b91dbe032403781491b1e369c2aa8c5300560e743ca872118a640944718d5681db01440dc80ed016e0cf4440405180de01446ba88250c5501460378825079606e4299927f06e6052467487010b1a196c32b8593131e014478845bf845247920dccd29037115ee50e85fb13bd06e6412806f19ee06e418685bf10122c5c0a48f650af6194c32c83cb094a14242c68077095915ee15c8da8837320940378d8f19ee15746ba8321062e18ec629802b162e052432e865b0a122bcc1d0878b0e12198c6b281b91a86164c1e58d991fee2dcc6d18ec310460dbc2bd8e7c8cc70ab46d445bf904a16fc315c06f19ee0bc46c791e511b63ca44fe45bf80de35d419083170c7601bc6c78b170292454c1e5865d0cb6164c2c68cf71b3214246d491770f161c2470a82ad1a8635945b9836f1b4501be1e8806e8b0b1aa485a41898bf618aa037c189079601bc2998585067a198a0c4c06f0a6606242c283f3067a20941e59017038223822c2c06f0a66482a037c78d121206242df878d00de3afc40483f30796405c5da81c10b0a22cc4614909879639023c6c5bf0f1a16fc0a4874924162c7c5d8478da41a482a2dfc189104a1e341f985bf0796405c0e088c3061a242490b81b31f9924260c488250f1a16fc1e5901703820fcc470d0311185235e45988b6918735bc6778d711a7a230c8bb478d9a4649fc0c481490f1a073a45bccef19160aac6af4881a0fa05223c6c3eb0c1a1e347bb87d3921224522dfc3cb202e09ca275c61f0b7d015e3e9810a80a300d402b80508313062427581eb06e614cc440489b91061852440c80922ea453490545098b5e2caa275c18909d614cc440831111363c24284489b831214cc0e74881904a062427581cf0cb60f2c0288df68cc7405c284d1cf11ad13ae1e58189063a3fdc299810a867b02f407640518ed20dcc01a913700ea079c028850908221b2c79f41cf9d5e198a0c4cd2906420c5c0a4818922ea2024906806f00d60f2c7fb83d10b26196c31d8377039e02f45da90170db6052c0e082ef221a0cf44c68938839f4834037806b07963fdc1e8858d0b26196c32e863b06ee3a544c78431003202dc2d792090db649a489b84eb23e2220449c418986420c5c0a4927f0ed2) (ReplayFast.packedGroup 6 0x1c1259bc48b1562112a59acfdf068219c414b4b2f88f24202595c535237a1c42482c90506352c7e67e8d490442308a474cdb711d1011e0c28046963b2fbc0688c429603089410e8bf895e733fc19f4aed8cb63bb2559c16f02e230fa558d19509292a2610290490fd9099e850874304ce336a542ce691e292a06411849280eb01d46fd4a7b889a048c5d14a31884e1ca2193c3271c8d27fe6c88d9708b2364a4fbcfd720461ae24dbc025005e2f724ccc8c1043112be8ce84af232d262e16a90a093130a9c1f08cec930f35fc6468d8d08ea06e24bace6f01ff475407e80ff16c125664ac8cf892df226c3144959857e41246cb494d99fa47946cb4945807e3f124a1ccaf1a9a0c6a49cc269037a070c57649339dd2241e0de81b5033112be08d811d1c710d1e44688a3168212bc1a38974920b22940928e3702020bba481ce2d1cf2123247dc8d7082522462ac889091af03045b248d38d96441a107c1a11c52388c08e8633041e20ca03bd04900ed1ff636490fc8e47076c3fe4443a3f6431a0aec443088e234c0ae41d983b21c8a42fc85f1561233e8b785591e811f6e3ed898a918f0af415f8cc6914b004483148939d421aca43ecff90c5a180c43e482b912620ac4b888a4915738dc177489d8cd63e92448c07d11a1210662a8840906b1b2441a485d9ca605ca420cdff1c06114470448358da21b643204825904a302a417d1a50851209686288228f831f046e3480fa3ca372a404c29511061d0a402c4911cf201aa3edca311b891f066848d37054a37522c1c825052d060e2c1854e823f047c0c18d33058231da2d9c5b31d311e76183895889530614524433985ea0c1c483429b8b6a0ce4254829a85ef0dcc1bc827316110bce17b830105e625ba17bc96505ee26223b9cc35019e318a3b4cea10d611d9e08086648ecb12dc496475b9b1a362c3418d888eab2cdc6558b3519691d2633683608e6b151c0fe4047823605ec023801a887f10fc8b0470f99560aac6dc46e58d5a3daa360cc3305862f9233ec5fd08850cf668182a31a550c266dc8d11055a37a2127c229045e2fe202bc057049e0f342998309241a2d1469190890c850c261278eeb05da0eec458424f80ae0e54127920d11b20e5433e424f80ae0e5418683090aca15841278057072a19f40f680eb1d9a03bc8d680b71f1a092419e467d9a46304c331c83b0ca7019c458430980ae166c2bf83d5049f109c210883b125a22c4127892285f70bec18488c68c872a7477d45938df61ab4295458d84460a5a28ed0491bb1036e06d8dba8a130f1c53343e79c360cf41f38d8c89bb18548054419a4722d3a116ccf7183608b46ba43bba4ce300c44e8bec866f3bf462f8d7486071f6c42242ed8ac63caa141c64305d909c62ee80c704e10a062d885b507f9093e03381d90505089e7be8f36841b013483741c7857e376a02bc057100104d6183866281b737ac1568d1480af22c4181824f00ae04a42c6813512561b0432986090e0204a4113858d0b2612b430c861f0a9e2e6428481c7096a12c4481894724761cd442080670ece10746078c31185a30bc38783cd09be1d9461589ff01b504d612780570252089c1068135096248ec39a8f43108104d691d87350269093e02b87010252089c8168c4b0cbe14742b986390502093c258806724762102127c24f18050a065f98c33055a0b0c6128a8117c9093e4a2890503fe04bc91d87730e6a21143ad80670461015e094858d11b2015c12784191256093c02b88d9025216342c983bb044e186436084b10c12251c48d8281100a46044a183371265106630f83ba849f093c37c865f0c72366a127c05711b21634094824f07771b04256424f9896163409483bb083224ac258824e8833163409486c0877704a4691833d18061e341b483630f4a390c31b9044849f246c1409181126602f421184111c66300a02bc8d90252089c2c685930c76015c32c820d095a18640eb8509049d0cde5e4814b07f9093e1278d231826019c33e424f80b224ac258891b12660a048c040598296108c932405780ae04a411385930b1a18ec62584190b89015e5de858d11b2312c09482270b2618ec20c8059125612c402b40598252089c691833d18061e346778d7d06d20d8c08d811d02fa0ab40c38f3d1abe0cdc26e86da80af04a446c8c030252089c2c9858d0c76312c20c88d900ae46b402c4057844e164c2c6863b1896106449380bb189640b42c981391cba3fdc7298fd9136e0eec411824f00ae0d0209acf431089016609a8f75067a0b8402c89b68db723dc7ba46c18db6300a106c59317be1b0472e8bd71ca6083486f85d719fe0ff236dce331c8648c2328c6590ca6106430a926a8c03394c719849f0942162472145df854633b228ec8d90e0215cc18182f51155132605d9042880b2a1468743e7857233c21a6c22305310cf670d8d6c863f052c20542519c1e331423390ce843f203c59741a989321d520c1c2bf23ad047e4fb8d1e81c3219c05390d112fd029e4cc84b3132502462e985d11121021616b832f039901de15f82a51b9501d623484531be501ae7bf898680af0ed404883ba80ab063c0c181cc80a71254264849080a30f4c1e5805700aa01440db81c5242e48c4256405180a2038402a805700a20f4c1e583d10066485c3ce80530cb2196c3298e9311f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13460508ad706f20c2a0aec9690b3201140ae84d11f06468a268c9cb23a105762e280450d321a8c1a289cb11de16ec4f984211f063c9c879815d0246210422184d1234e20ac0898c9093e705cc4e5c5c511de272c4f9842106e20c6c87981b103d21254889907d1dee1cb459b49f39396171447780450636122c55885c5085246942af88e98d4643cc39b85c3213a112c2d5827511d20d824e5c5c511f220024e1c9e721e61cdc3238ae8937b432424a431f876a0c7a1f0cc8d07c233c2419c83313e512a60568039095125a654f8fca83071bac0c1445788de115c6d7493fa1e643d2480c901127e2504168890e92b3183c49748ef8d5a0112474c67705b239f2451c45b1bc5225e6f482ad1b71093e28a85190a36270a116c22d049e3a3a418c52b1061224632d8f4690f33d74091487380720492428cddd1a2e0a946de482599ee361415e8c928fb7122488047c187a6091a391cdab08ba36ca28fd13907a905c639181711c320dd428f4731890642c2291c29f1bb1072e2919280837f06fc0e54723a02a0aca36fc6fb23b510fe27e843e8d6b0d6c594432f865e32ca26ccbc909b1030e0618df08bff2f2476045cf83ca25a20e5c1b10395173604486b48a8317342e7854089c305cc8d284e1082f21cc25b841689c31c8c2e889cb0bfd105e27084168c2316442a745ff937612e44de4171856618b470c416f85ce05c40b78c3a8a1742e42e38ee88a0b3ed40cf44e78d923cfa203c11d0236006a202cab318cd0d1e0ce815302b2112a173cca91bba05b462d429b9ade31346a88c131afa22446ba42658142022c56b423585360c2a0fec0a104d62b5a03bc41d10b101b64228285123901168178045219201dc4f390f30b8a048c40086fb0a02476c03688f9046a122c558866d03fa112c87a831b11de2b5c7989140846b15a47aa889283fb432487985c51c3243d4316911b0abe42741328f0d0d9206ec6758ad707cd0116022902e80a70a5c14a81091e1901162e2804500a6090485a4053808a43cc2e2806b05660c3c14b829502123e84786404580a601142b585c303fa004c84e807721e60b9c120856b03fa004c84e90f30b8a101c202823515c23e4c14c42e79c5e0c6c14b8d051c76228c91088790c22214211ac20905ce070c570405393ce01142b585c51762170c0fe8013213a01dc87980531c5e0c6c14b8d051c76228c25c888c80a701dc4f380450ad617145d885c3213a010c8798053046a207c56b84d31c762bbc1a382ae89a73a2c6124053808a15ac2e281fd0026427402190f300a63c3414c8e5d080e0ba48e987fc880f08240f8cad71099014e1bb80450ad617142e181fd0026010c8798e8b1552014a022c1f10089099639b85c313ce2b2c612824683e315a40f883a70026170c84e90f30b8a01ac1598825052e309437d8e53021507c64f385690b8a2ec41d285c30b561cdc879806b05660c6c16c83770dbe123c08688fb17f2300a036c6fb09ee47fa022c07700d60acc710831b008a171437d8c251f3d011602282b300d6086c87985c503e201b47d0806b21e61714412847104ca0a649108109112e30ba132d1a7218a139c4ac8c2e80db0b6416b83770a161a8436f8c2500da20948628299069a006408484d3080e0fb2022c5c51d0a0acc03582d905ae0ddc87985c503e201142d6806d0dbe12520afcb9511c501b61bb806d1a5e0d32036c2652085011603580ad21e61714022873105310116159806b05b23c3414681bd02be01b4022801b11d20ef402940778b8a01dc282818500724244092837121e6467c7d790f52386064c469906b0bfe15a447d8bf9039e1f6a2ffc0770a0a00e487985c5233e470c8358edd1f5e43d470c81850072424409280ab010609d4940831b0bfe112c813450580ee1414835806a8d8b13fc2244505a12243cc2e28a55053101de8178c490a0a1b1410d85c5201e1ff47148e231dba432470c87c106360bbc104820b15ae3e2c8a08077220248846b1846f129901de226811d0236006c61685ab0b8615a44a6807718ab0aa46764c498b8a1b148798c488a0b14142e24c49a1ea29567d08fae8d8b17140d085058a0a141c8e8450d9e6a3bfc1364325864a3612202c50d10990ace2028c490566295463842b3856a0acc63d4405880a3cbc68d82c118dd1436362850c838f071c7c782b50572347a209c3c7082530ce79583ba838f3e3c0e38d148a3b1474687484d909a30ca624c2b705620ae46604c4385d20b9c61fc6c923b930d66b68d7d0552357a428d149196921364268c9b05663632426c2b505763232362c30710a11436428884d0a1a1b12619cd6d1afa0b046454c3184460a4a194c329093d30be65e8d21058637f2616c155012916a6612829482b716a41ba8e3b02b630961bb82d90dd5307e1618bee981f102c0e74c03839e047a5fcc8d702961fca4b8c86712fe25c40534bed9046123a5f2c1cf162d2ec637d8ea123b52ace5598c6487870f0c7fb44619b56325c2308db291f70f0c47d842894cf0f0c5334ba99b0234fc6c390951ac128060818a00974709140284b9995d242e25a1caf10a962d0a261c18702fa130a5c6c8d708212e0e65b82c31be92d9667c90491b2520ce1ba82928bff0ddc09c88328b0f161c2ff4b6388a642fa44bce4b09cd1c8e3918896969f01cc0284b418716) (ReplayFast.packedGroup 6 0x12b24f6c05103d6064407384c72075275602881eb0322039c05c80b703463f94263903b1412040c6d08b68930f368418e497580a203ba4a7c19312e906fe06f81bf16c123ce02884c703d60dcc479811b063a40ec38080e70a220e4a4a5cf5d2399241679c810a898f00d401c80eb1fca131c1e39231241a366a263c0350072131a480c42702e523ce08d811d03d60dcc81d80e7037e028c55748e585260a5400c8b4690af0bfc4c0427b84f6215a444c55b0aba37a240acd6f209233ba402cd6f19de35e46be846f20911f7e6cb904919f91f665a78f788e8704740cd803d09191b560838a4c8bff13d421b924f0a5e1b447a445b586160b643a145ad879a056a2c6cfe501ce02ec36a458381723b1216ecff10bba0b722bec59900b114460c8897489a7101c0b9405980b2131e07583e5884e20021cec5b504b1047e28086b680b3016401c811f04760e7476a884907ca2d240e585c50146064c20387fd1f6624121f2c39d10923b5411d8059023e00e45a481cb03ca028c0c991a114123024203914d0d6e2b548f981031096165c1d383e5108224021f2ca1905dd0e7602c811f0072037c0728975037e07340518e370b920c6c770810a823f334c02c408582261cfa02cc59900b203ac042811f098e03ac7f281eb07261b241e38f24823f239402cc0850482165c1ce811f07ca144474490f300b21f7a1f2c085023e09041ce85c51f663e7c1e683c706363fdc0b984d300d5047e1ce808504820f947d98971023e131e2d6831a87cb0e74042824107ca131c18785110afa3c4410d920b180e07942f289868afb0f145fe45118142047e08f8ab50215131e1f2839d010a090418d861d023d0f961ce8597010a08ec12083cd01be03941e38bfd06360e4c36587f507ca131c2c1806a898f201428843e59c0e47421cec42714a602140f68427103616442cb823b0482086c1f2839d014a173c6048503074e131c298c8631299131e77088f3063601ac4a7828d021a244c78f439d810a165c2c883e51dc208ec120839d0bca0c121f2c6fb0ed10e7677089f2810b090410d808501d6166421383c708460f341ce84c7061e0e2c0d1835b101214c41f244c797fa0c6a1cec241010a03ac1e683c7084e166410d85c510e20e74270810a873b03241ce428f92be176a042c24104361664042830f071618741478edd06b62b1c14984c71e722752263c3cd084e0f1c26385318dca4742263c3cd158e0a4c1f2c0c910e20e764a587d8851f021430e838b061e090479c828f1d3a27544048359158e2052147c23b010a0c3c1c5861d03d6037c1478ddf115a1632147c3cd010a0c3c1c58f390b32090426385da810b16442cb85990476090410d85311f02021414781e5014a0d740cb8c0713aa208c4f6849308e2472a147c08510923b547c0831b06c215f416c828f0a9e17fc1b0828f158e22248d2805907ca0e740b94889a3a2222424a45ff958e3b5401e8f59078a13841d38bf90bfe3b0c2478889967602843efd20b1e2115f61b0834305de36fc36c88e324ca2752042cf8106360f3406f80e5078e021405280a31c6e28da042c31b1fee0d84042857d0dca05ca2bec0c910e2451c3ec45318b320c6c11d82411a5a0da40f28c070a621f7c40d857d13a91f7e18d83cd078e1f7a298c36903ca34b421388490a62206c36482ef0afb0d8c1b4828d1811131e05091d1092a065c24a8491195a143c26384370af910960f680bd084a03ba338c5c30b5601622c1cc310b06055c338888906812a165c18d1c94fb150c2a38b6684af095c53e830a80bf017c09d45899e0e08642c48b9889c7221c49284e31251289e2708a2694ab123c0b94a1f8da63ffc7af4885892a06042e48a848e7f1cfc44246898d0e1a246da49219b621a146d9434f869e24824f9c0a10fea46d237bc9150dee24aa4efc42723a123ce05089190fea09ec479411fa416047a4ead20b17fd270e07c905c92e31b2c36986b0922f0cb461848b5960222d218cc3770631243633686fb0d6123a657786330781224e01d8b768e6b0a4c14a80130e69222688f8ad50a9a160a438c8711c090186030801a902b205414b48339bca37b46584349922e22241a4890c81d3150c074458d84461632415c555238116362c68815910620ca3b5c9df24b1190691c8aba8b831b4436385c08c7b0b543d2421186e646740d182108c5717144f3889286ff1dac1bf45ad878e2ff22c9cc17102a2fdc10e8c048acf006421d8ca089c33fdc31e415b92d209140ad415d8d4e23ba0adc9690b32056c0ae902916f21a74295880088730a94644436f8ace18aa0aec15b02ba01142c985c484d702844ea8ad683072f8460f8c2282bb171402286a304d6060c4b485970b223a8411d85bb05e20c6c0ae84e084d7060c2e280450d5a2ac424586a312d2165c2c8823b063609ac57788e8830717144b4815b0b2e164475083d506e60c3c37e91d1008a1ab424589c3087212740c1426b984a0dba0aec0a115ae2d5c2d6826a82b705742b3815b0c5616644b4415b8b8a0574349869d0d52159c2dd861f0c8220ac21083711cfe0c6c39b85c3213a06dc185815b0c8a3cc44b8482b8b8a0574415861f139710a48d2810a905719040ae8a1f0b8919062e2815d0c36187c349869d0d52159c4b48373061e23e41c981b522b215f432085ab0a11)) (q (ReplayFast.packedGroup 6 0x12c69e433b817625d20ccd13f1a4a0662147c15710fa0cea106c3cd078e108c5a780c9041a0a3c6b7420d869211341e38b4f01920e6c8248bf31a26083468d4349969e037c1e380c9069211341e38b4f01920ec41de8d7b19de304c6b8855723810ef60648b4f08460f1c1e6828f089a0ec48248bf31a2620ac68c43b1969e0e6e10d8056869315841a4821b18661d1c1dd861909d6196480c8ee90f490d26226904917e6344c012804d00d21c643ca839a851f34446158de10456008c0268e7100d214d444485570e22379c38490b30762125c24c8de3215211e44f4870e8397499428f41798afa0c8202cc1cb0d8e1b240bc90f31d120d2402c83c51562125465184d7166e0ef46048b4880b301640e586c90df21bec5a788491e4901660bc81cb0d921b1c36786f90dfa1a8c8798e890abe42741478349169e01641e680df01ca125465184d71e1a2d8459b8a4d13fe2bd47988d6c86932d3c07583c7079a3f948ce84a509ae2cda0e5cb4f069203ac5a783490b1216640bc90f31d12179c02c855f0396111431545e7969e3aa450883c7079a2f0459b4589969e2dbc147434986921b742c48599153e40f22c4c34906ee0dcc18d902f0692157c0bc862b03962d3c5738445848e43241e686e48693072c1478b4f0b32016469c428f969e3f2c02b41cba1e605e477386b303fe1c5c2c0855f169e153c1478dc9039616241e6801501721b94124918d1181072e0ff87171b9203ac76a884903961622147c55f0b02153c2d58ee703fe1c5c8ac830b02f21acc79c8b4f0c7619145658f2b046e17641048349079a03ac669828e86931b9459b8cd3233a135a0bccb4f0d2e1ab43508179088a157c1a490f300ae08dc39b909d1c322b2c029434983fe1c5c2f3417995721ab4283850109b616ec5a78fb303ba17a441a859922d2091c84e87371d12298c860817911260d2457a8d6c86930d244464af59f661c721a4d01b0691224e1ba8f0d036206ec449919c82f3077461b920b097222ec0bc4835969e20d42be45e98a0e14043568fb303ba43cc55c84db0b762d3c57a8b6905e240bc74491591f9643041ba81c515ce2c3491884150bd222325bfcfb306412ae65958b7f169e091c1e38ab896ff2cac5b4cb4f00ad2cae5a7896913c741842be483586ee417a1e0c4a3078120c630f8507091d20862109241064e201a405c835093d0bde1b9837710160bda3a3c58107751c4e1158e708bcf08ec7e5409b8d522de2049c09316563732049c09b1a9620c4614804b170634341108023012620846e585630bce01a438887130e121d1c5b98dd308fe44047098dd7241e31622f3c8311852179c4f18dd09657026c6a588311852012c5c18d0d0442179c6e883c51b9615745fa89e381aa35aa418c9e31043026c6a58b831a1a45dc3ca874f152235aa049c8211ad6026c6a58b831a1a087404990491b95024e1e28b831a1a329c01685e71ba2026c6a58dcd0af2013c6b5821d2092372c41885571bae0f4461480d500d21c443848727221243346e780931ab920c65c18d0d0bce37446e68d6b0136352c10e90491b96013c40783d11851203e06a8e708bcf179c6b540939c7a024c7f890108bcf179c1e68dca8bcf026c6a58b831a1a08748f2409b9ad6179c62c8819013630a22f3c8310bce35ac4078dcd009a2e0c686822b00462cac6e583cd1ba2035473880690a6a155c3888dd70e123a1c1d783f51b9d2cae5c18d0d0456157472b8e710e9a03243c980ad16560644653480f970634346b5822b078a203a2f3cb830bce01aa595cb831a1a00862ae80208bcf179c418cc29103308f402845e79032375c6b588310bce372a418cb831a1a08ac01183cd24ee37441e28dd301aa373424c804d1ce22cac03448199ad620646e583cd0bc6374240ccd6b106208f440c483196d2179e2f38d6a903330a42f3cb8313b6343204dc09b1bae033c5c18d0d0456025c40c8dcb16fe019487183cd1baa051c6e880eb1b8214942f3823b106120665c18d0d0aba412440c844d022a05940918ca68137033c5c18d0d0456008c2ab92130e9a1c7c04d80071ce12e0e8a9838318522dfe0a08ca696d301446144b6784823afa4f1c3d11b9508fe11f857c931f2bd41394305860a278c4c74b4791ee3d323f7c07f1c7e1fbc7cd479d85fe1e72594c2ff1a892c0642e831a8ed31be42c785950ed11fce25281728827104c3f94763a056159c3b14ae180ee2602542cd8f1b4e324c6cf802f232128563648a14918f231c5424abb8026005c8488e8c956b23c413e883a811f44fc0474ab3863636dc1904aaf8d5e19a4333883c811f023c0cd49ff9cee46d2391d2010741115e4ff84570e4516be6bd8c4d0b5e35ba402c71d1009293677a8e28813f00a404f917a92b7419c3f785bc917717442e9895a8bd320442f488ba80e701cc2be4327864e293245acced215634ea3d7c7af15dd02c60e788b501612aa6243900094a716644f64a4d88420ed42678fb708210c9e21083b50d960c9a50cc59900ad27b6028805692bb16ac4ae49d59ef6261e02880ea91e7275426381eb00a20e4c38088f313da02dc05c80bb20762824081898693db07ac1b980e7014605ec5bf48f383d627541c987011dc2131c4f6903b12ea23cc0b949ed83d627541c987011dc2046c0b949d5832a27544f6811b2002) (ReplayFast.packedGroup 6 0x7442a78ca90bda39145b3800f20e21b3456782cb193e0a2c09e87070e661cf40d7876d0ef201f4195859f1025081613d8c7100762d9c102429d80960b1a13dc9db191907160e283cd1975071664680d30bc632fa069cc8d04f6071465d8c8d1076034c14e41c5991a09ec41d81c517ce033c14ecc3d015a17141428edd122909ee7d08a5913fd07161e78cb7038a32a413d814717cd09ee64685bf22a631c2102c147195107160ad8fa10b8a3ecc4ff8c8c836f00a42ab895a824f06dc14e406197ae0182054c205079a049c10283c50152071436e837906e60f442cc8ae7094a2e92093c0a90e2e07fc1bc8373131d02a613d8b090bce17ac552812704f62c240548a2b040a1c5c166865b1646156c1e883cd13de2c5c02583b0859b09ec56f8b0884f70ddc1b99055116508162f4820506f20dcc13d8365012e168c56b427b8bd216a42f385e9040a025c3719153059a29a413d8a64859b0b3409f827b13e90b360a089f884f70dcc1bc871706ee0b3413d88fc8bd3081452f86110bd117ae52f86110bd62c1a308d09716460b0c15d8aa50bce2c222f4cb070bd217ae1558aa48bd32c1c52f85e705422c222f3c241153d081610285e707062a9409391e48bcf02a42d4c5a30dae1b3c36e837309a1168e5a78b6e887b235c20643b988fa47121a5cec91e3d0b1e1128fc882d3050460a416783aa28ca082c2410aca279c2cd40f5803e0d2a065c2931f862024082914c80fb0b2416382f11fc1012603e855511a2168c0b48167003e398c75e843d0dd21e2c065879922e6174c2f587fb035e03d402483b884b717ec882401184b611dc1d380110026233207fc19301fe227a2c4c50709fe302a2bec04112d515ee054894e895302a425445138152144a1dec6fb07790cbe33a832e8af344b44a145678ac21942275c21b1865011e01c804689bb15b426e4267a146099a26bc54d0b51125e1a28988889307cc2bd4445988a479462e43bd8cd6255a1d7c04108fe3d2a1a4c5970c210b9e2be831682df05bc1738c6102d632c213ec55f0e6e42741a483af107609f414288f1122a09b437e925c875f09742cc83af0d521ab435183bd12aa24921dec3cd0a5647421d7c34904ba16641b78044869309742cc8f9f01922d3c6e490e1236a0ebc78d83bd182635bc1a4855906de35f21dec2370b3238bc5ef8806875f09742cc89df169e097487085991f3e37248da821b01d61c747e88dee84bb25a44f642158346467410a40d981b238347fd404f809e2fac12e844518f6086c094425d809e2fac64d83af198e097466b8555077a31040678496877b013c5f5844518f6159475b804f17d6111463d82410779111664d83af13b6331a1fad087098a1534046844922c6041a12ec3f5009e097402b43f587ea2a647e543f5953201cc0ad83af89d6111426b804f17d60f14664804d079a333c64d80d524f631ec011880f00d214d43888709075e0fd47448cca89d7111426b83c519920f34667804f17d6326c275927b18f513ae0268a05101d1116027844489af013c5f5911718f608ac64d449797ea001c21e42cf809a1c4a12fc43100ad013e027915318f5013e02883d1198e0f4c667821b047a326c6408a910e8a1c24393825f079633240278579221243346658e3d190d097e1e88cc7193608f46408a910e8a1c9c10d8ff1092e335c26b8c412026321c12f82cf0796332226bc49719ae157c11e8ff107a2331c64d8c8115221d3438f824503e60f4c6678b4f1696321c71282b2892f08f41e88cc719363204548874d0f262a6a019c0332385101614f809284bb2a6412e8ccf079a0f4c202425d84ba320411e823b088b2fac1dec1471969097610d825d078a0ef41e88cc90f422fac0a3804f0e3232d41208c9b18f60354011806884bb331c2228cc9009e09743888745092e2fac1218c9b152231ea24bc21b004a01a406a8c9a84bb15e4027821b0e121c9c88482cf199609744718c87219a326a222ca99079610165f58147196a15f40ad43bd9d0e0f14665910919910ec60688e7086eb10144434319910e3a7c49542fb837a06d40cd42f7807202aa15ac75b0d12248214ecd611b1a0a8c6b642738ace1b4436c85b9174d07260c986b6836f30d414e82b5012502a605486cf036e14bc0c98b488153269c0e482f7038a1b741bc837304e602a48f784a312be1f8c82740a9839247bc0548205012e1fb409386e305ee0bec18c8093054a2df218cc45d20910bee05480970fda1b8c17b8bc7055a2cf2139c09701521b8c1398b0705522c32139c2f7164507264d380a9012e2b8c36782f70dae1acc3718318824f086c02888ae81530dd405481c9036e0f344ba40a9824e0dd417b86d70d9e0ddc1bc837304e62c8c054819303222c6c58686b30d0e0bec84940a986f20dcc1ba82730dc20724054872914ce1c545f241278d9e06dc2978e470326049c51843758b322b7c17b904f038a1b3c0db86dd079a391c1ba8cdf02e50dd60e281b7079a1b3c72383770dba0de41b9847f0946257c7178b0886330dd41b9891310bd0bde83483b106ee0dcc53882f7169e0ec402b42f787620de41b982f70cb60ef41398b09028e27ba17bc3b106320bda1dec0510763086c36781b70dba00e404b9065076214bc4529051194212b21d8c44d09122a221cdcf5d111d0d2610d823717ea))) (q (q (ReplayFast.packedGroup 6 0x87458c43df8a36145c28c851509761f143e387970ffe295c1ef8afd0a6e14fc94790408d2f11342369101150d1a2628d8519170e157c1e983c714062e0402683ad0f361e9c84e8e8915f6295c5c2467d81ea2c4a33ac0f5163119965228b870ab211a4332446f8a2e14544d5846f2405199620f87a322f1198e55e8b388c231bfc93a44759d12184423a86618a361454328c427084624d223ac5c50c2218ac5d58475170d18ae02c8fd088eb0ecc315846f08ba11d45dd8bb923de2a1a315cfa115fa295c3cb878b0f521f4438683b30b8a19e456c8bb90c562eec8f78e55150d18ae28b851509d9185630a90b31fae02b430ccedd15ad1856056839b8a2e14541cd4613806e1b0c28b81a7035a1aec28a8f5d04ea393443d46118b8a02b47ae924b1d1209d22fec51b0a321f3a1d9c0f51649087628d8519043a0eca097c8910d3e04ba222c2cf066e03d46bd8c1319de37bc2ab83c51ce201346b842cf879a0f1c6f784450bfa033c1678d111a2634640268fc8859f47946f38de10aae0b3a2fecc2b23ca2fca2f5c29321360a520cec15706b206722f4c5031eba189a2f3c5b5006a00e407341678de223540b344618b722d5a22dc24700ad1166230845b192a116402745c1814209b456b45bf8d6e1d2435745b7a3fa3344027447396a611cc02782ab012511ce1568c9c88b7118422d84731b5d03fe0898006815302a407f43f581520fd2173c0a905cd16d6054885a82f302a40bc44c38152130a11fc0a9047d06fe05481be8b5302a440545a381522932288c0a90a21095e05482568b1b02a42da457781521b5216ec0a905b915d6054858c8acf02a44b745278152245a290c0a9179513a60548cc289bb02a444244c7815230c211ac0a90469011e0548046841f02a4107444781521d9a218c0a90cf90ff60548ece830302a40c043f1815213721d8c0a90db50e5e0548566869b02a41a6428181520a02111c0a904450156054805480df02a40374379815217021bbc0a9146d0dce054889a86cb02a4484435f81522ba21a7c0a916090cae0548b3a861702a463a42f981522dda169c0a916c10b360548a6c858f02a447b42a981521baa153c0a90cc10a760548614851302a42bb4269815215d212fc0a92299041e0548106849302a4218423981520ff2118c0a907e1085e0548396842b02a418541cd81520732108d003086e4812102c3cf00ad080e66680448403081402b41af8152098c3b04177888e02a444185fc827b0ae4027412b94460d3a078c2a70552013a065c0a904bd02fe03388c880cb0e2c032830f062a23fc49680bf125e0b444858e3101e2221a05fc27b00cb493445880f5025602fc032838b025e2c7c065892f1162019c41d924d01ea183c309892d124a48346cd8ea711e62f0c88988c1098e006a065c0a9116202fc033883b00ca04ac1c5838906b604f40bb81a3130e208c06583c7084e2b446cd40bf871602fc097c0a919c21a5444840bf916204ac926838901ea014460081af017e23fc10088f1025e09a205fc8b10256493407a8c01163e06bc47f8201040623c405f8bd3183203d45f7855b18220b0c73c8be1183a3fe42f7832d0e8230320d7d24d116203d40958b1f17de0be44968c110586183c5f0892f020203e47fa412f815203d448b8c108257493417880f503fe160411d88b1035e3a4410a8f4d11fe38cc3d28217001e005410882310eae1dbc097892702560b4c815421184760e240d7924d0b023a4410a82390422198a10ac0a911620e2407a82d500a230440338215107506be0548e4504761604926838901ea19840d7824905aa3a442ed41af81523d343a88b4682ef09ec926835b01ea014448588b102ee06bc47f8289116906be5778d8282ef493407a83110cb623fc608828919da088469d413d86be09ec37e80f51d722d2409e80a906be2b1c80f827b06b61bf45a18ff5052619942a382f90f1104f605485db0d2a338207ac13d02ee06bc07a827b862a24b425c84b7125623e449240f582ee028409e82c701e906be13d892d125e0a7447f817705a20c6c48581af110e38c43818800835f0a740bb827b063624bc078c1af01e10b1e45e823b0fe90a760bb813d01ea0c3c10489f3117905de0bb827b8b3204f20a2c145125d05de09e80f502ee09ea0e2c1c5136105de0bb8800851712e4806427b917a0e5409e822f8b3220020ebc59503ad08162cc8626827b04f44f641c58a4e26ca09ec13d0c920c8409e882d00a203d48d884271d3905162748144827b46c4054892d01ea2d3c6948701247607ac0d186570726287c47040f5956a46d407a88870f623b747f1892f125a3f9c1ac890b05a223fc1878395100103d63d891b5206603d409e892f035f24b425c83351256471c494413da06624b40f584b906e224aa07ad1b50f622494819876481e30594091811310c6189c02740738df2187c054863900e6197a069c0a90a4102760548a4880fb11a4235804e80f73ed44e24079a11e394c79b400b8202227a003c007038a32da003c00b000e20645f3400b98fe002c6468c7100622a443a6879301a63b4c65f400b800e454c5f3400784f631c42b28c8d004a034c65f855514de29cc75e878b0f2a1e3c07887210fd2081461e80cf01ea002c04e8fb9204a0a74003807b00f232e46428c7f1f9216dc11b8581045e) (ReplayFast.packedGroup 6 0x33c28d81ab126212dc49b40d3878e19d2067c675059a093a037c0010a36145c28c8515090e120481f8e5301a500de24085f91171009e3638210803f00a411f801f14f2033c1ec803702b2009c0374105896e275a013c165004e145c28a89af09fa268422a8b8b020a13145c2406f847e0f6403783b5019e0564014801f006e29e428a8b8f22b61284233868880df05640678429003e08fc53c8b4f00dd0566014801f019e08fc1ec80370a36145c1938159132900de53c851b0a2e00dc1938899132a05b45c784f50232264201bc51b0a2a265c0008609006e1afc0d381ad0d761454211886b01ea22840b6816b171e2dac35589b30d1e050439243d9819e0ece83a82cd8a361464210899282b313e40ac81e9033508fe1e680ce846316a40d58622820b107c728908281a7274421089c0819f007c1e48b86803f00040678029078e000400f8f511701007e000801f019f3d445c3401f800204142b080690f421d3c00f8b9304622e142d5907915f21a4c34e80d31622110422183fb059901a629b85fd15ca2064501401f820a114c0828001003e01342fe87a10e322c4c067921300d22adc10d8f5284631e6c3d3841e820b3d4400040fb8be603ec21a40e58cc2108423a402981ea28b2000c001079a19d2000c3b3000200a45cb83df005308c4072800100520094237823f020a0f6401c91c2820b00040148231004a11bc072823f007204145e683af23862eba1ecc3b30ab20e843c887d10f161e5c08285170a2a11b42768bb30d0e295c5bd8e49160508fe0008029046200940a0810507662a4c2368a96805303940008029020a0ecc28b8515147a2e4c5c78683047e1f341ec84f0847f0ecc0828b9300022e3c3da8b85005228f4072823f0706457c0c884ba847f0ecc3848675020a2e4c0008b8f0f6a2e1434182310a36145c28a85fd17020fe424a89bb13720ef44df423181ca00040148105076608c451e8b93171e280c11f87b500662e1211fc23100021212118c3b308d20004118842b142508c633a810504620f4c50b4231876615643dc87d10f220e62072c0e50462117433a423180522d3c4ee40e5847e000433a8029020a0ecc28c8477147a2e4c5c78a7901ca037c3418039042e04941188e6b037e486c2d189468977154455b4485972e0eca23bc48508ed11b62ac846c890b0ecc2348675076645fc3c587910e121f442fe87b9078e2e8223bc10507662c848bf8795028e1d3c5af924d15a608ac72b445d81c61172237c3b30ab200a40828a4f149611b639187b8847f044400086750a36145410f8495084e108c4dd406f8282280a000c00100de08fc53c857b0ce908fe1d9806f058208fc5b5445387a6280a11fc06f00020ecc16182bb156e2d3433f823f1d7101be21580010cea114c2bd846d08de01bc5058141150511be012802f13c101be1d984690a3214543eb916f0f221f2425d864f08de05045468a6b210e278c0374453885600042368453141645c4237c9e1076611a401786750a32145472a87d70f161e4450787090f92131484384bb1d6a193c1fc89fb140e14dc4f5823b00dd114e33a83b3004a45fc0a0878b0fae1c242fe845308de2a0c5288a8c88df45c45ea446d876611a4082845d004a05041d787d70f6d117607a89f088a72e6c8b88a7e800300a451e80011442050421589dc875f0f5c3d18ef0800300a41d78a2500520004523847b07660afc8d98a3888570f4c33a4001805219d41d9842b00010ebe01483b3075e291c22e8ad90e1a1e448a9917f13b90ebe23d83af076600a40828a4f14721a1428b851507be267c4d28f9713410f6e28c85150d4211d21e4ca8707a20504506402987920ecc0828bbf00522eec1ed8ac30d0611bc0218b8687b7114c5dc84650f721f443f582bf16a20ab45ba8afd12222ce2014c3c9076604145df855300522e1c015846907421e443e4846d07b62b0a236c029012e19945d5845317720b0c54382ad08f6198a1edc4690a32145425d864f16aa454c3f18a0d02822a1a014c4531772146c28c8515002211dc5d585a107b61ea43cb87c90fce00a45618ed116ea0ebc543846d0d9d0ebe08190b68053146c1ed87ad0e42114c5dc80290586420c1d78a8688a7146428a8697170e286c5dd845315b21ef43e386b3090a2a1c1618ac30d9f050425d8a0d0c9e48ac5aa46b38d2e2e1c50d8bbb1e362b0c16182bf150e46cc5ba46a193420c9c4ce469780561d72344c9a10cc3145c28c8515135210dc4d743af82ca0eba29bc51b0a32214a1e4c3c9020a14dc1e68b928a6f0f241e683c70a3614645c083d3140601341d687a10e9e14dc5018147169914de9268ab724262c4a1e4c3b308d20f2428c851508ea1084925884f135111d628d85170a32264c4ca843713210f7e23483b287930ecc01587d7020a2f14769878b0e120e6c1e38b9e873717f410ec3d3141d000628d8519148e11743eb8ad9000200943de89dd0e160f241d68a3e820b0ecc23a81050d120e6c10e866102b628d428c85150abe3e842e18a2908d2193c2d584bb14861f143cb8a5687373a241d981050d12156456485c50cf211bc5d786ad16e20afc55f856b0736221c0b58aa6843b29142ac8ac91d122eaa082c3cd08ea29142b483b31d0e2eac03f869707be19243278b55078a40bc082909d173a08ec5618afd15d6)) (q (ReplayFast.packedGroup 6 0x187c76e90db01be028c05281e5079a0f1c1068e2f091a3fdc71b8377068d00ae014801f0012003406f80a3014a038c0f28edd0d6e44f41ae817f06ee014c0158b0b1dde3ae47af8543158245a2029c0e31c6e0b9a015c00d0012037c014801f0d6e0ddc1ae80331e46028c05281e51dba00ac2a585470a4238dc71784c708e500ae00680a30052029400480df03ca00cc01083cd09b900a60108059001200348798021003e028c0528edd0d520d944ae861f04ea0f340148e59037d00a60f28fad06ca00a43229130805341ac18d8e2f0419008600f8009001a037c07181e51dba179c13b802120d63f44879834d00520d941b78655143100a67d085db01423d7c10f873880430084004800d0146029406f801f0d6e0ddc2e48f5d095900867ae8801001200340718028803f002400680df014602947ae8507030217240b98f5d1dba002400680e3032e064c28380a50146037c0c085c91c6e007c01080298cb62862010c2e7142a29d40b9401f9f421a9c83590f300a601aa006c00d079a0022006cb4f231a02dc05c800d1eba101c5de400d801a2db45a7919c801b002420a8edd1eba136c2838b4f15b61aac07a8b4f23e22a744be400993aa0294051801f004240ec0de81c3017203740148faf001a00ac050800911da3d442b688eb08fa173c453810f10961aa434f869508c20a52004c0291dba00ac72d800d00420374004862b13c600cc0218a1c806706440e4402b801a0024015862b00d21adc0c8803280d3003428390768067010c788402b801a00a401080dd017206f4052801f2076028c4768f510ada23ac23e85cf0c3e212c354869f04e62412006c0291f5e008406e80b9014a002400f903b014603d40158033001a367c1f585b309fe10fc9118924801b002401080a5207606f40148faf01ea02e406e802b0066355c60d8d8f0176070c040800d021a359403490db19ed01a61558c92801b324c01280f31b46043c22f8f0319ee28bc15b878b1aea00344c5804b1a8500ce0c890f7064a242a015c0a3014a00ac64981910326101c5048103064a115c4b9402b9b52306c09f8d750586278c75c8cf68053008405d81bd014a002400f903b0cf23e8426490591c7a1514807835d020223742838e1301ea2a12010c1e5169e03ba00fc1e50fb100260f287d91eba482a002d27119ee43d4671400385aa084a000c0d3042200241d4801f012e00040018005177e0f545a7895d0b8a3e84015400580060f4c0028a170a3614543288009172617f4384878b0f361e9c00f80291766295c581919f167e00e45698021152d00a600f91c30072050454b4005800a000c00f8097000205647d080ed06f21714014802b8c2a184c05640298002146c28b85150846109c12789c9086e3dbc1df4005800600145e28029141e17f43cd87a702b22eb452b8fa115fd00a600283d31771000e014800900562e1c0018bab003e2d3c019402b87a600a60048005000200ac01480691716280c240814114f101a6226802b000a15541cc878b0e1203941cd402b80122e1c0158a0c805300a4004867c80530014001802b141e00a423183da805715542fe87090f163af2014c01f141e284c1fa8a0a8017008c29e40038a3614642aa83d700061e5c1d6878b2325002600f803d0002001400483cf11522ee2004c0010ada001400f8f511c2611f45468141141d0016002801f000200a4226844f08aa002401580fb00163d440548b8e80530014014802b00d22e1c53c814108a501a61e68029079200ae3de870b000a00047a880688053001428b85190f7e03ec21780f3005200ac53c83cd150d00ae0008489170e2ccc716806f21ed00a600f88730013007c000912514f1001628d85170a321144014842f085a001400440298a3614643de870d0e161e441d583ad0a6a44a2005c01f00022ce40058bba803f023406982110052007c015851b0a2e146422880cf085e10b4004c0090a720e7c1d640cf803e034c108808d08a200a4015851b0a321ef4386870b0f22430c1d5408d800219d40b581ad020a14a404680cf151a050410e408d898a02342bb4211819e29fc33a83d30282281a0d6c21102d6041433a851b0a3210844c88475035a264a108c0cf047e007a0b5c0cf003e08440b5823f88d6118c549416b805205ac20f87970f16477c00f416b8422033c00f80290a2e14545d78a8302d605b427787d10f221e1a108c105042213dc27a84db019e007c11f80f5059a11ac53042cd8052007c07a802b0002182436186bf075e169c4d2423f820a084427a86750a3605ac21089908423041433a851b0a2e10844ca416b819e007c2358a82819f033c082c5151255033e33a84210002033c243851b0a32496c0138992819f033c33a851b0a2e10844ca81050a36145c53b8994820b048c91a91d8819f04140b580cf0002239c7938122820b146c28a89970cea0fec0b58001020a2b74266823923a1041633a83f9019e41d40b585170a2a127c0d584a10da206ec26a8105139d05ae06786750002145c28a848102d606b410883f9093e128436881bb09aa26ba108c675019e0004240816b24c606b628d8517034e0fe44ca80278bfe1b2401341a7893e30fc250416b876619d20acc95d0001033e33a80cf0842146428a89a90cea033c1fc80011346121c0d591d0819f000424389a301a6) (ReplayFast.packedGroup 6 0x14010801f001a002476e803300761adc023804306ba1cd456b8f1d0cba1254179403b8042001401f8033003e003476e803b0e6a414c32e403b8042002430c4033800a00840048edd0066010c01f8ad7007500fe7d7835d2026068201dc005006615ac00f8edd20d63ef48ad8013007643b401f82990a9a2b14141403f9e3a18c4594865c8077208c72e82eb1c1618fc2d5803a80670014010801f001a002476e86b71e46011c021835d04aa2b5c5718032807709d422540339e3a05948ad85af16522a04175400580660014004800d003e011c0108edd15ae3d7421481cf0e3a35d2019c03b00660014004800d003e011c0108edd15ae086c1e8880480770014006801f008e3b7410d80430e3a014a019c0050d6e061c0be835d00660024006801f008e008476e8ad702ca00ec060803f00863e7412a85430a8e45a404a90f505120f8c72e90cb0e3a115c2d7403f8182073410d84e9048e0b84452880508fe0f141e685631ccd00ee00286b7030e05f41ae8f230042007c006803b007e01a4274403b830e05f40358f9d00760154274406b8a86151c8b490f51c020a22034c00d003e008400286b71e4600ec00480471dba2b5c10d80550082201202aca091c0100ee0c3817d007500162af8737000900ee2618ead09d10016002801f1d12104c06280c1080e09f2002c009000a19b41ae8202800b3d74004842900423b7456b81cf21e6432400240218042007c006803b0db21b2c89e85d711a601a402a8fdb04fe0824047893f05d1015601d801f014217740048edd1eba312c7179187039e35d201dc055007501a6336912680ab008400f800d1fba082479187fd06ba022a023c6f9155d00ee006859900760d7400f800d0436002476e8f5d1c5e011c7fc805300860f147328fe90852036a029c0f5070637ba023cedd1c5e00ec1ae80210012011c149829500322aec2a68e80808f007c07a865c80770084006800900a61ada010c04700aa103c0108507003e00247ae867902ca073c0e38f1b007601a44f390f3219215ac499406981ea367c6c78da70fde314a01dc03b212241ac59f8f3512e209b202ac4ff228a3f5c54a40478a0e13fc0048f5d008e1be421489f7076a0152023c009001a0084029804680ab3d740b940538b320112023c00d00421ac433386690691008600f800d1dba0d740ca86a5031e008402387c10b320824717826708e5011e2838f1b0042063c35281950a0e13fc00680091eba10a44238599102e472a010c19506ba007c0048f5d1fde073c07a8da919260aec6ba401f80123d74010805300d20d7402a80811fde007c352869b039e01bc050858d17fd007e02a806900d6007c0238021001a3b7489e8083036a311c1374083833608ec199408180aa00340048f5d085208ec7f8406f80a60084788405580123b7456b805300423d746fb8069008e3b7418d800915ae0d7402980211eba176c41182d905ae128c52a832b00aa1004214406b80d20d7402980210d461a6403586d90b1a176c034835d001a002476e823b04c901ae034800906be47e40ad40698012007c0108053120e011c0068edd00de0c1200fc02100123b74034835d032e01ac04180811046007c04685b7234d023652e8492803f01a41ae8081104601ac00f81971e46014c023802100123d7404690ed012e10a441181c307fe129c0b94097904611644328f10811b020c52e408180a600842ed806b00a600840048edd1eba2b5c06381cf0fc101ae0348053008e008400680091dba0ddc18d82d704d6176a034c01f0d6e486c029804700423b747ae831b00d6162442e401f808e0024034801f0d460112037c26b063501a6023800911dd007e004801f0ffa0aa4941815a803f011c0048edd0d32062c00f821502b6297416f82a6803f47e400f405384820032023c59900190086010800d00561da42ca858f0cae0654290402b9eba2002010c00902b600842b885690082002476e8f5d2202046c8fc90f31d0e427447d8bf91f5e17040e790f524e100a61568d648043003410d80091dba3d740b281c3003e15c402084a92202046c31b91f91d0e235c56b88fb039e36a467b8c531b3e156c04f401f8012056a006c25d001a007c0ca913d13da3b7418b84190641007e4f68edd0c820c82006c009003e003409485da801b00341ae8f5d104600842268ed90bd6394c2564021801a0d7441180211dba00a4418891880533d7476e8009001a0d141ae8287104638d4014802103be3d843be8775106200aa014c839108a20dc42187771eb500860238f5d0052008449e4047801a0d7422680471046176c0218ebf03f23c7400985470d89011e76e8ed900860c843c640299dba00a448c80218a0e00341ae8edd061a0c8401040299dba0c3400683451eb61df43ba802900560c8432e402b86ba243c1a282871046054471a893a805300341ae85071c9e010c5f685da80431e3432e80431501007e76e8d22801b3b740068f710012348c182400da4363d7432091d08013002400680df0146038c0f28edd004200ac86d861f003e05ec10b8c09008e0b1c559845a803f0084015861b0c3e00a400f8009001a037c05180a503ca3b7446f834d00a60c6c1908069039a0ddc0a98fab1812082c45540699dba0084015861f00a60c6c00680a3014a38da029c009001a0084015861b003e)))) (q (q (q (ReplayFast.packedGroup 6 0x6ac11b8e45003611cc07e8216803706ac11e82371c8a070c0d981bb0b02006c009801901fa04cc56088b7014209b40d7810b237202aa00dc1ab0b32158411e82370436017472281c30366087408288b7010a028410491670276006c01e820104063a4c1c686c90dfa026c0548f4f164e11e42f1813d08923452100c201000a222a101ce45035608dc45b80a1020a16640d980dd043e0014101421f8e0a0c2a10ec8730afa39ac7378513089a0e34839851d000a244a042c1bb0366160414481390356166411b805d1c8a070c04283950215021608288b704d63024042421788e639ac70c42138b020e5c4e141ab80a2391402b417d82fa061c0e6402f806226da016c02f005a3e120d3c157122503760d383c70a5a121c299901d01b9069e10981a7004e06aa109d155004e11e49148f4e8423221c0e88113125e24a437483571fd506ae23c915503563d3a06ec0270bca221c0898369000d009e01380dd04173d74101c113110d009e07a8371036604b428088f91eba009c193911307d6080c316820b09023d44834861f0e3a0c6c759420b86e206cc920850101063c8c91242038e5a490206ec37103663c8447c924101ba187c38e91a30209037628086fb01060374742402789ea009a0f8c6f922a1078674391f9081507260518e3706ed071e15e82bf009d06fe5a780570b32020c40041ad92f20c820cec2b90809063e0a080fa82db1bec353852a8107157c4c28f390106171484e8f5d015a063c800852f0a5606d41e683d30b5a170402b821b0b3205b4443827d033a3e74372419d808a41a429d418f930a3ce42e2808302b2140432b827c82db157c1ca86c91e7242740ac816d0a5e06d42e0416d8d923ce41ca81590b8a14ac1e6827d02d711340b1c71d102901e679b849d00f10576800831a82b305742e2415187a2015a0a5c0f51e62362209fc0a70836219a09ec3c7093d03660f080d88237079c0ce410581ea322a00ec01d00ca0412065c4951249007600e838f0e023cfc10d80f50cb604a410d80cb027a3d32065c21b00a22ab458f83051ff202c615f8c54803b1c041c981b1003a33fc1a0401d843603d41c781290236196c3808f3f003a02c4065401d843603d409f838f0252196c3808f3f0b6200747c380b1a2260c1200ec38f0e020e4c0d886d3067e086c094805101ea046c556865b03d63b847f8824d12d202c473c821b00a22c7c324859316c649a42f682910036007446782bf0d0a33ea09fc38f0252196c3808f3f027b230418240cb80a21c040658b310739046e1c786570e020e4c0d88f4d002a005c59a91ed046a2bca082c21b13d902c61e680b081f703ec04f86c081f72fcc8ae8bdc81e705bc44340ef83ca3eb460481a1023a1412072d1a5213103761d18a3a81b71cc435385c681af259c5ef8e7881a7040485740cf824607942f340c78d961b6404140a98042271a011c02323d5027e15b813c812f00e410581391cba0a9c504409589b2432a046c55923c5022e605816281070aa47cf406b84560894634406982260d44003405580923ecc002888703a20bc41438609110e24541a880688093022c04185fb0d561aa40028049052e240c00c805523120252024c0830d561a7c354804906b6450c02a85d9025e463a024c08b0092015c041861f0641012610d80050116020c30f86ab0d3e0d1403590db0092023401080a1012e020423e8e531209025e7ab81dd050e182404f406b81161aa40358055012b0f34075406b800a1aac34f83450c1202547ab81dd00d50256002836106464354041861f089a1aa404b82d91fb62b5c04a40978106025c354869f000a0d8419190d50c3e113434a84d10482025204bc00506c20c8c86a808b0106187c22686a9068a0a1c3048829011a008404b809f85e201a204bc0a1012b1c74739408d85b20b8c123408b8d522d3c355808300aa450c1ad8005068a18245a7882900d5020e2fd905d0bf6014c32d80511431020638e8dee80d701ac037c2ff122901ae143806981ea221c48a811306fe0b1202ac5fb00aa0a6400982951046394c1e6869f0ada1aac295904d074d015602a801311d601a401085fb10fe1aac02a810d1c960a3400c835b0ada0d14002861f079a49040358d01174e0ed4197406b8b0e191c2a483ef0816073c71783190ded01a62fd86ab00aa04041ad856d068a001444383cd014201aa02ac3cd0bf60a5c0028043065a221c2b68f5100d217ec40f835b10fe1aac34f8695068a2b5c035857316ae25841dc8e4b24823fa402a406b8296245441d89230836035c6d2816d192501a61ad83450bf607fc17180210b96028477f814b122a20ec478892304f2106c46d405586323692029c59920b9012600280ac808f0c4c123401fa3ca33ea002cedd000a007c028837d00ad00fe353861f090212242e0871d12ba3aca01dc5fb001100060008048806700043d5402b80021f92010c69f0d2a085200fc005003e187c015401f9eba16648e8400d84720ff2004c3e1092e10e463540058042002476e8ad7000a00340ca8507003e0f9c4a28126801b0014010801f00123b7456b800d0d5a2132006c02100660d740048edd15ae007c3c68255000a065c0068599003e1e342838f1b1dba05948f88b290b5d00ce004801f00423b740f840058066001400f800900423b7456b878c8067) (ReplayFast.packedGroup 6 0xe402f80ab032640dc18d8185054e04e46c1405f821e03bc0bd81850072028c16980e301be278c00280fd0b9238dc02f85b50cb63d3c18d8aa91711043e077817b0072043c0d782d31c6e3354458801d062d06be17b810f835e03bc0518193039a043c21441cd884220020d7c0f50322064c32d89690c8206ba077c029042e339c7f481910326061440d80ee811310f446b80891c6e073210bc217030a00e4111821f0439088e67384ac843f070c2da421d807241443454217807241446738217160108660028626842f339c0b981910072139c43a421380322802101c2c1191103c607882ae8403073c00541f186a2221a018c02500622fba0f0c6b7035f0ad449740b18162387a045c479011506ae30f81f08353012489640238062008a0ccc3730a9d023e0478198833b1b64194418f833a225a035c06b18f9063615182bb18d906060278093054211ca0b7c421248104f609e888682a709ec87041519ab22eda09ec12301fd04ee42a841d12d904ce2cc8150821f40041904009879a002407a80c9001604260418108801303d4004883a8213073c1e281e0801315a42e1909d0b8a2d3c0758ed50c56384c24486a90d3a436c00486431e1a135a083c363000a0d82081d04908d6041207bd15502150356937819d0bbe33f2057c6d10662111c17540a98bf22d6204ec5bf06d1021607a8c1280c3077c142804c80bb2f7c030902a80b3102c20686cb1f6d01363768385214900de80e83a6806b497c35e843b171900ce0da9252805303d4005401583420dd2005c00b002a3ac400a800b010a324a00ad1531836051c9268d748017005460d800b0fc6051c6ba4015a2a6002e01b8da30016114422780291b1d002e67b80151b4a002c6ba82b9053e0ac46d48d651b0a1584243825a801700cc5d180151b4a00dc1ea800b047600d475d848724e1002e6c78cf7145e1e543a7855d0016306a01ac23b0c021b9c75d82270806084c9384033802a00a68448da4802b00d45d18029006a33dc00a8d8f0aba00dc6d18c1b145e1e543a780331b0a0a946b290f1001500ce3c587bb00ba35942f990570866126c25e84c1006643e46ab90231b3d00ce3c787e90f16363c2ae8b15009a17146d38a8f0a821a04019404d8cf21aa45478da6806b33dc00a8d8f006a08b482440359aea00a42b080371b4633dc01a829f056235946c281010bf638b45ed850d059607041e58d4313fa06a46cc402999ee36a40548ba31b5233dc0148cf71b5200dc6d180151b1e306c8bf87910fe20afc6c285ef09b6122c58a804d1b4e1a0c88a912f0c9619342cf859d00650136080911d13aa056a00ac0371b4633dc00a87db1b520f442ad8c1b057235d40268d43078a36642f88b72809b16042b18041047617141348d41000a3b9c31a854f221a181a00ac041002a1d4c6d4401599ee369c2ab80371b4617bc1e88c1b057235d400a874d10064454324804d0017002c6a1404d84760bb200ac0371b4633dc1e88c1b057235d42f7879f0f860f146cc804d226612645b98d65085a0eb46a181010d9a12f425f83f315e2005407b8d9e806f33dc01b8d7505720a7c1588da91aca361424085f9009249aa01bc037013a33dc3e58da9245a36946d3868308ca363c517878f0fd20afc1568a8f1b0a35944888d56806f00dc3e581030b8a0014916815b169e03ac02c8e10806f35d467b82b91b520ac401b8d8481530ae46ba409d813a11ec67b8da9057e46cc6c2409d99ee02a47a8809d1b1d02a62fc847b154502764d18d9f1b4e168456e84bd22ee1e2c3cb83dd00fe47bc629408599ee04446718cf7022220941558d6500bb01243fb405b9116048c082405399f60ab46b4403f83c2073a009c03f002e3d3410d907123ea004c02d401b82820412009c053002622a40098bd10036014c1e28581002e08641e6901723ea41c4241805d021e06c476a852d039e1daa02ec0171e9a16642b08581043217ec0848349225a41b4750804921a5016e082805b028241246154053802e41c48fa818f020900fe02e8085007e1134709403f80a600fc02e80130eaa02740c68a8a813b006c04e4085802e165c7a6405d80a6113400b8f4d043647d48388013088a11cc0868f3b1129014e22681050036014c45381531115014e00b844d00a63d3201fc0170b02086400c8013003602ec01f805d015202140c080ae815315842c08017043202ec7a6821b23ea41c400d919d01d6229c77482ce810b041404288331bda228a042c0bb010a041a02ec44d14b500fe00b8581043247d402e803f010b0794563405d802e47d42c0821901761134082918d111500fe05d81071d360f3444a401b80ba06cc0e1801b04460b8472281ab046e06ec11e84e911020a5c73c821b144e0f145c88599078e212401f878d01f6263450e80d5107d00fe11182970c060a4c440803f1cd6149c13680a1053500fe02283410a26111200dc085035606cc11e81c3003608dc722858101521584073821b0b32111404d8b7901061a9c1c68005110e47445c4816f15ee00fa054c1ab036608f40e180e7046e086c7228599078e111419b809b16f2020c3538e1710a214944224085835608dc722926f014211cc07e8e19036608f400d821b037616042cb84450faa021414482e506be1712042c05d038606cc0dd82091dd2142c351834e8037)) (q (ReplayFast.packedGroup 6 0x3fdc03140cf9d720c7409a820c810f03a41e389c30272037c75c80cf12023fdc270831d010d04e607483c7084e2d3c7f288c5084e463c36487f281d32d3c098859701d104c602f89e281d30f1c8c786c901d2127c03140e993be463c36483c701d2408403140e9a31e1b245a790e108120f3421380e91c0e14447f28f2481d311348c786c921c210240f580ab079a109c5a7850f02ca0d640cb857510463f94175833901d104be9088ebd17b104b60a28914823b2d3c6098d6d0322006a08dc169000d043e1ac828e821348e491b40ff9daa3a6c27440338a5600cc29640fd89d6111207bc65d05760a8c64440e981ea16ba072c2511249038607a91f081bb00e473740d9871e02e618a8311003a22c2050c1a9216a44b2048c58f0cb2017c14081d6811f2ab40dc407b884e3e042128f33076e07b41ea88490d922cbc40d83c080c7109c085405f80be018c32d888700f60f1c04791d1124a14cc25b898306a204f2047c07b078e196c048810b0a660c8403d83c70cb602440858533011e11341e280f500be018c10d82410bca06e2048c08f0cb6158405080dd03660242050c07b076a0f1c07a820100f6023c1e383cb0cb615844248091825a1892047c07b078e15fc07a865b0ac2490408583b50b36080411d80e502a649ca03dc65b05e201ec047809102163e0447c882101c102467fb80a10639023e3b2892480f7196c2b0807b210208c4403407b8cb61584698807b089a1fdc07a805f00c6196c2b0899b1e9e455408590010b36179411d8ba880f7196c2b0807b02164554312407b8906196c243808f0a520374048807b13690246259807b1359023e5d183d480f7017c03180d9110d017e32d85610352018c178860900be023c34f86ab012202e4800852b0a5e05740978361105210541e381b1036606d47fb823b13ca0bbc1358dbf0c5e01ec4bf40b98122017c21480fe8123023c355869f0cb615840d4922f025e08ec04880a184f60c6a047c0630cb6158431283690bf217d4047882717e2042a047c5610cb618942fb806306d20e2c2fa82150142017c04784290401023e32d806306d2189c304900109ea084202fc0630cb615845a7812f0476017c1e38423084e023c312862706d22d0414e915506e60e2418781a3115a160c5638b2c811f017c213812f0476196c2b081a9011e0c6c048caef0215023e13d812e80bf04bc2c8823b169e196c2b081a900c63b5442480911f02017c1a4808f0c3a482c014408f81d6407c76a831b06c22794577825302be16c48c481ca80bf158432d8063169e04bc2c88ed5109202447c0869f035215342fc861b053a017c047831a812306a4312836706d217d41a1838907163a7412b408f8142002c0478e9d0bba105a047c19d02e501ee77188bb02ce0242031c65b00c617a4400406380c604bc031807b0cb600141c5830b01420d640f390010ac2189431381a9061e023c01c80f7078e002c7bd828b0389023e11d865b000a0c2c05085610c4a17e465786271336123404783cd074a24e40058199180e3fa203dc5610cb6018c00286250bf232bc31381a906360c8402f81bb0366070c098874300f612348ad83c5079a00dc0e4808901fd01ee32d8063000a189c1908caf0ac206a418d805f0c4a070c85d8ba305e2122401c807b078e4074085407ba31a0f54433810b12fe434421080a680c7196c2b08063064208ec0028579021238a2031c65b000a189c2b0865b0172166c00286250bf208ec12281e701d206847e78aab091a0f14031807a81d3079c32d83930d92400408e8039033e055407e40b983ce196c2c8858101d20c7405c8fad21be18cc107810980723f3a07fc1cf005101ee01e807a805b00b463940e580aa1fda062c3c513b1030606282fb0182101a071c0e301ca00a2076cf691ede0d82072c13901560424071c3cd0271036e0b083ec81b30d5c07f40c78246290408240c383de3a4a015c5e10cf600aa00ac0150b3202ac5bc80d90b0a001404d80ed015a00ee38e80c2802b00542cc8b7901b2161434e821b20d203d4063816b07f900562cc80ab16f203b41e6816d1ea22de400280ad00860f141e68e87013600546079159014200ea06cc65b02b6038c09c80ab079a00fc5bc80db01421a7400283f1015a0052040c05101b20f4c1e88243048a166410d853301ea020206cc3d3169e03640e783cb202e07041f980f507a201442cc8243048a403446182fd01ca04ea06cc0f507a6002a05ac0b50ba2036205cc1e70236043c78540b783ca06f405b80b9080e066a0adc139079a002c01fc3c5079a02ac041803e827302ac0ad40f38cde19cc93440ef969e05e2061c1a101e502ae0df80ab0186038e3548aec815706fc2af8fa10186196c5bc80ab0d3a001402a821b047609047968fb3115a038c21183cd0ace3cc422680f50371038e0df80c30cb62de405580551f660c6c7d08f2d047600142af8b4f109203ac02f854d0b5619c4798901f11d203d42d240c3965606fa055cb7f037d021e23981810572063202fc23b0b2e353201cc10f047603bc01c805f2386043c055830f062a06440c99001030a00e400283930b8a1b1c36580e3010e04e40618ff3078e084c2694139810e06440bd8ad5243e096207ec10b0ec64742071c5b9021647446fc83488157043c055859901de017c4e5831a8157) (ReplayFast.packedGroup 6 0x308200fc0b5028e35ec0678c57006a365400f81471af602d49268cfb22ee1e5402f8db50e4208846a380250166014c6ad81010d9a419c00790ee806b02d42b18f55079a002c1e28db1006a03145a2803301d900d61e683c5016a158c916800b0a4a367405a80411b5a113c24c80bb241600d44d440bb939a497c8fb40b5993202040a08c20803f05040a38c991af61f8c00f40b380be49346da8cfb003e0afc16182211b16326402980d31a8d015607a8054815f46a47df80da813733ec678868519f901a6041806881330204042402b8c9600aa03cc2c3020901c619688e504aa01c40fc82db020d01de37a81d280e7017c40b403b8076166463c403b807601e44c080f500ee01cc05a897a80e7260403983b50e5d01ce4c0807312a61ae425c89830e5e12d49188639234a249409b902120463d34138407380e6260403c872f01361ecc04c407380f2045c63c80b30e563f54039409987ee25ec1da809881370ea404cc11700f2260463c872f1fee258c0ec80738b322322034c02f0211017673d80730b2611a458f404d85fe0dec0b2804d0132016a026c2ff02ca07c40ea837b005e026c1b4805d00d202ec30480af009902ee0b2837b005e026c1b4806905fe1bfc02e80bb0cbe312c1c1863b02e102be91481b1090203cc26a404d81ea24a449780af00990176089816503e2136c27a8929029e05d47fe8ea300ba1dfc91e40bb82ca038c04c809b01ea0da407181e0815f1394497409b8dfe020c05d409982ca038c091806906d2020c1de80f505e224940fd8928812b020c0844089810600bc320408380be294a022c05f13d900f636386d3015d00ee05f807880730264063402f81060026071802f089a097410d80390b8a00ec00480f5007a16140b1403d8072171407a80090076097410d802f089a038c02286a3007a02540448814812b157c2e185ab0e6e046a044c1b500fd00f601780090072039c24a848b13ce43cc07a800b2416157c8ac8e8908260c7c0de80948077010c2e2803901c600f4834809b0b0a1a9c835803a807b171401c80bd137a00ba01cc59904b900be2e280e304f9005e1498295002e4232016c65300c5008e0178023005900de07a8097007200dc0cb805f1e3a032a01bc09702fe065c01c818b007a446402f90770ac60f341e2848f006e002c2ed920b021a022473c411d9c3a262a00fc01f1b290086010830282370084284411780422b8207fc0212275031e01080c681df0084417406d804201b2076c021027d03ae01081fc81cf00840ac40df804220a205ec02111dd02de0108fe880ef008403b404580420112056c02110cd02ae0109184814b00848d340998042218204bc02101590236010883e810f0084436407b804210a203cc02110b1018e010883a80bb0084437403f90d2008602e802103ca01ea010c03f169e04c401f8079064202345a7807901ea018c5a480870042179408d4021807e038c01086f9012e06b493287150cd6132c2e640978c2e25c2046c021169e00fc03c83171daa018c1b083690cda1be40d6808705ba17543fc815124d101ee04c8b4f004201ea03cc079010f0174905809880bb0084299920d007e017c077403f807e017404c8b4f004207ac03dc8491daa097c905403f807e294c38e403f80f6010c03d8133169e27b403d8563004203ac04c803f109201741e2810b094a3fdc36886d9174e03fc0f28f59161e16e203dc0ab010e27b410d809900f6479468c85e31bdd01ee05b8098806300c40464079817a2d3c0108e8280bb2d3c01080eb15c6037c076858b169e07b401080e71d36423c0318395109210941e28599054e3cdc03c85971f82017404b807b014a0da415940ed80423ccc3658bb50d9207b403180df169e21244a484a501da41dc28f40ed804207b40318b4f203a0be401e851e81d3045c49240e781be07b45a780211daa0cec1d840df969e116a01ac3b5006903667e985ae819303d460a40bb8a0216fa05bcde70bc635ba051c2ff05ea259204cc0210051021e01085651dde275203ec07d209101fe749871c80e7017c7a983ba80df0d2c0034063969e03ac010c427100201bc010807301ea01fc03180ab082a1be404c881109b6021a04cc427125501568f88924804301fc1f2861f00c6109c4928021096a215a010c07f07ca0014443861f124a01cc07a8063084e105402d89d300aa19540f881fb027a26bc34a86ab06c200840768cdd0ced021e00285be80e7018c213891d00c6021c25c891f00fe018c25884b51236246431c80731dad021e03184b10e5a246a03fc0f500fe01be031806e80ff018c213807f068a179404380a3084e2d3c2578bbc80ff018c05583cd169e032405b8d7b1ade304c3e98d6d004a15540b281e5023a0d8c09780e7189a0c8c3ca80bb0e361c846a8809911c601fc6b940b780c6109c06c80df06c6055c05b80a3814a028c16985c91b3502de2138063169e10548c686f7177a136c05b40df884e2d3c49584b50236249401c84ae81b3018c2138415110e04b449540cf80722d22043c1a70bc9018e0f580631d2e0074031923b00be40cc0438eb901b214441e3842701ea443c27085da810f018c0f58b4f078e3f9491890331d2e109c00e910e80c72d3c07483c7010e3f94067831d231e1b242528062819f0f1c06f408781d20f1c04380cf01bf))) (q (q (ReplayFast.packedGroup 6 0x7cc10d80f5102a0ae42cb81a9129900de01b805f0075012604081f311620eec022c56114a63caa020c081008900ee0198037807600dc02040459d9602140a18be880870204021403b83e602040118041008a01f407a821b01c60a1c04081f3003e00ec0278183187202d40358c83065a005a022c1f301ea3c4a020c041010207cc03e80fb04561e32021c22b04520212020c1f3013e01e47c44039a3ca358a019c0490bf6294c7a7402983e6231a00ec2b1007100660a080988023007418889ec800700a403183cd01ea002c20d8003203a2f3c7b98923099e201a001c055079a03d4005841b078a0f4400c892d0b321bfc5a29217143206d44918045110e010c07a83cd0a6600341e2856307a2010402c84111f62004436988cb1ab222c41b4800302562ab200cc41b1246221c0ef800d00660c9c493892f0956006449284f5125101561e685331229013680080e30dfe40dc04e4041879a405a00dc147003500fe8da801e807b0c240c7833c80730adc003402b8c1e182c88a40279a6a071c0374019850a3e443bd83550dea0dac272869100560182006c03f003214a44a580190082003404186ab00710036006820b0082041437d865f00990036020803d003200fc1e684f70a52009c37d86d10db2003440b84310c2201c2020c03f079a00f402f80e0807b009c49240398722082c38e8104803300bc00c80271eba3e5c7d48ee109c6052a00cc02f00d2400401c801904760c8200cc069200200e401f86fb0842009c43c831b0a5e06cc00c86af0cda1ebc403401992c21a540248aef05de353436c856d007a0fa471e83ed015e3b1c00c8176807b02a40724039807e0f3403680270df600e404186110082249201cc06d00aa009c37d805b007201048008b2880731bec02a803917be00f202dc0550072012437d80c3188638ba02ac0271eba016a01cc0950df600e40138f5d00b600f60618e2e80731bec8ee80270df600e417580490d5e0ef43348667007a302c1a4803f004e08142388924807318ec01c80271eba016c37d80c3061900e631d81ff068a009c7ae820900aa019401c80df0f3a46d42e982611d561df47b0891480cb1bec06140558df6030c79180550ade08240138f5d00da0414032873902321cfa036c02710f1019617188b680ab3c8c31d863f0c52009e036808311f21c7447c802702de01b40418915014e434405640418d5e2274238403f8df63d7429992410c1a203472384db0362015401f80830ada1aac31485fb12ee019201fd2411eba048c40684db0c1a14cc040802f110e03d448a8925008200fc0398089121a019201fc0f5007e0bfc0fd407380160d1426d8be101a2051c0d28fbb0701015603992411eba048c02a4073a4823d74091880d09b6183429980830e3a0194492805b011601ca038cf5d0df601fc02d4065924a221c08a80f5122a3cc425b8087029a01da026c3950e39010628080e88003001402f8001024500ee161804e804b009407a8305006b00240914025806a03d40124035800a24ba012c30507ce007c04d8685004a002408090a7024a18840208d9723ca1b3458f400981ea000401d8915009a00d44968301001100d602680010076245401a903905fe1f4a026c03b122a00d4032892d207201344434065800200ec48a8035125e0d4c30780651b1a140c1b44065800200d401d892f0c1e013c178802f122a018c91e87810eda0d4c08882c903e61a341438649089a0ad41b4923f03d2086c18d90490966358c29683c3124d00ee000892f006a0e5405c892d0e06183c02781111cfe400444384f503a21cec4944035800200d4014803b0172200201dc0b701ea24ac17889151022136c24a80cf016e00bc49589151022136c0f186f3070e002c03d81e100c624bc1b48783018223c478080b712560d141b48877125e1bdc6cd84df22ca24a201aca53006900a61e680b7005100d607a8001125a0c1c004c9591af9000607a806d006a000403484db14a60bc41a280b700ca1bda000c06d000a000401a8345001204444968887063202dc377800b00f60f1c4fb892b02423b942e988f4800300ec02180f5000100ee07a806d007602dc005403b8f1a0f34036803b092101b600286fb0a0200bc80085be80770024002803b00da0c649268d668077002423d803b00db3b0c73c84e1076a03bc049403b8166176a01ac005005e1adc08f84db00da03d401d80710d6a11ec411803480e301b401786b709b6285408f8089000a00ec76d81b3016e002c03d8951021500ee17881dd0076479c3c287dd110e02dc7b1892a80db00bc08f8089000a42d4038806d07ce3be40934071909a01b605584b900d9002627d866b00e21b7c00486b680e300bc1de81ab00e210dc08540718cd613ec81f84d5020e06c437e8e9301c64542000d15301660a1c926884d15c601c40948237017a02c45ae804f0b7602ec1b680010576323c5f08c39016a320a05ec44d01ae3b62000c085020a35bc6268d510002036205dce730576323c61c875f190502d6908878f0fd21e54390878b0f32154c72f8f170496419c2de80cd0ee102ce027924d01ed02c6017801e809f02046118141009d014e58f85930742014c3c8853f21b9005e16a80168127482c00540538aaa39847784035855e03c41018092804b07cc0589141054a024a00fc01f0102) (ReplayFast.packedGroup 5 0x4c0039049089a025c5298218800f001c1528522800f00046e182b11b710016002821b001e000c003801519a6004e0018017053e479404080010026309a00bc561010207cc52980fc8027051c6dc4005801e006c002400f8006086c02f80f5000207cc01c4007800207cc8f2803c800b00140008081010a0adc5f14005853e0aac08240018006003c02f800f01c600140008287010207cc003801303ea007408880f5019e007c0118025189e44d400b80c91b1a35fc05a8cff0492098c6a94023803a020402e802e803b02040f981c7060a08ac06440139162001e00780e3000207cc11d8025000e39e403a80f5005d001e00081f3001e038c10d823b000e033c0128101062600ac2268a7b00ea47447e38c0a800f07cc43880810046071c01481f70192001c550874c801f020402b81f3000200140408247041200cc7168e2b003a004a002c001010207cc002802701ea00c4007805f060a01744584031804e03d4002800100be18f4017c08103e600bc15f8d97163e4122017c08103e6023a013c00501c600040f9821b00be03d401291e51afd003e226860505aa29f4017802702023f14007811c805f402404481888057412407181f300be21c404080c90372353c40e80dd0ee5001600081f3006200bc00081f304360014782802b236a0f9c2fd8f4f21ee49ac41e815701223e62017c00103e600bc018c0f500920f9a017c00103e600bc1c78031006703d41f340318ac20282017c001043600ac8da812303e6113440a82b1029100ae00e81030081000601b80011c5a3fe473c832d00563f5c01782f100620654087848b1082023449890d1123100be01b80011ff20cb473c8e2d005e00c40b28191032a043c2458841014a028c2d7402b806e00047fc832d1cf238b41a288f100560bc40188005032a043c24588410e72246418d8941011a0e040268783127900c601b80011c5a00d2015c03700023f0c316808103e600c42748187005500c652980f8805700dc000862d0a9602040f98999048d000601b802f03e600ac02f887105aa000404080f5003e00cc0b28191032a22c4566895517f6164c58f80310d061e4402987d1097213ca019c02b006e017c01a402b93da000601b808103e6086c000800500560b6c1048247008e017c16b817d21b218dc07585308057020401b800103222b340ca800502ca086c01781f30066017c187887103ee1d2c3f8803f236a43644aa8b6520921f7c0158d55036e3142019c0370002061c01983951d2e0d6490c810a806700dc0ca8191000a0594017803321b2294c8da871d12aa16ba000c03700760c3c0008368807700dc0918599089a)) (q (ReplayFast.packedGroup 3 0x400888b08007000418a8a5280030004094800101ea236400a805f0026000c00d891503b6479c3c0875911620074234800901fd000607a821b000a000c926805f0476091400d8013117e003c00b804b08d245fc5ad878b00321c9c06780010016166418d82cb078e081c00340058b321c7400a83830009006600c8141002d00060008b1c803b0004119401b800233ca00cc00118d5005e0008bee802b00046774013800233f2007c00119b1001e0008cf4800b00640824001800a22c40038005000202040f980430776011406a400781ea0014000808103e6017c0168c10800b086c00081f3001e000c0028e19002a) (ReplayFast.packedGroup 2 0x31800d0002014400488b080030004003892e80030034001800b000200141879001125a23fc16884b7121624941ac84f5110e0cd4494400d800a0e54000400b800a3b840004007801a001600380210007000c0024007845e014445880070013019c07a924d002d001e11789ec800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27575 : (runProg 6 (evenMask 217) (s27575,get4 s27575 0) p27575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h22 h38 h44 h76 h86 h88 h90 h100 h102 h108 h116 h120
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4277 u22 22) u38 38) u86 86) u102 102)
  have u81 := (R (R (R (R Z4278 u22 22) u38 38) u86 86) u102 102)
  have u33 := (R (R (R (R Z4279 u22 22) u38 38) u86 86) u102 102)
  have u97 := (R (R (R (R Z4280 u22 22) u38 38) u86 86) u102 102)
  have u12 := (R (R (R (R (R Z4943 u22 22) u38 38) u76 76) u86 86) u102 102)
  have u26 := (R (R (R (R (R Z5331 u22 22) u38 38) u86 86) u90 90) u102 102)
  have u56 := (R (R (R (R (R Z5387 u22 22) u38 38) u86 86) u102 102) u120 120)
  have good : Claims4 f s27575 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z922,Z5990,Z922,Z922⟩,⟨Z2013,(R Z6765 u88 88),Z2013,Z2013⟩,⟨(R u113 Z2955 113),Z7758,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z5073 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u56 Z1200 56),Z6136,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2172,Z7067,Z2172,Z2172⟩,Z3191⟩,⟨⟨(R u65 Z440 65),(R (R Z5345 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1407 26),Z6336,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2386,Z7216,Z2386,Z2386⟩,(R u127 Z3297 127)⟩,⟨⟨Z706,(R (R Z5721 u38 38) u102 102),Z706,Z706⟩,⟨Z1628,Z6535,Z1628,Z1628⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z7513 u88 88),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,Z6031,Z973,Z973⟩,⟨(R u100 Z2061 100),(R Z6804 u88 88),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3005⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5161 u38 38) u102 102),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1291 26),Z6172,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2237 u108 108),Z7097,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3217⟩,⟨⟨(R Z507 u76 76),(R (R Z5372 u22 22) u86 86),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z6395 u88 88),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7244,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3380⟩,⟨⟨Z722,(R (R Z5798 u38 38) u102 102),Z722,Z722⟩,⟨(R (R Z1737 u33 33) u38 38),Z6587,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u49 Z2706 49),(R Z7542 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4793 u22 22) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 Z1011 116),Z6068,(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z2121,Z6900,Z2121,Z2121⟩,(R u127 Z3061 127)⟩,⟨⟨(R u79 Z341 79),(R (R Z5238 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1307 26),Z6204,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2301,Z7127,Z2301,Z2301⟩,(R u63 Z3242 63)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z5402 u22 22) u86 86),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1497,Z6436,Z1497,Z1497⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7310 u88 88),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3465⟩,⟨⟨(R u79 Z750 79),Z5823,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1817 u97 97),Z6652,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R Z2801 u86 86) u120 120),Z7577,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4857,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1154,(R Z6115 u88 88),Z1154,Z1154⟩,⟨Z2146,Z6978,Z2146,Z2146⟩,(R u63 Z3127 63)⟩,⟨⟨Z390,Z5294,Z390,Z390⟩,⟨Z1381,Z6248,Z1381,Z1381⟩,⟨Z2352,Z7181,Z2352,Z2352⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z659 79),Z5504,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6488,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z7490 u88 88),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3519⟩,⟨⟨(R u15 Z767 15),Z5959,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1911,(R Z6734 u88 88),Z1911,Z1911⟩,⟨(R u56 Z2862 56),Z7643,(R u56 Z2862 56),(R u56 Z2862 56)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z948,Z5996,Z948,Z948⟩,⟨Z2022,Z6775,Z2022,Z2022⟩,⟨Z2965,Z7839,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5080 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1236 26),Z6144,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2182,(R Z7082 u88 88),Z2182,Z2182⟩,Z3197⟩,⟨⟨(R u65 Z449 65),(R (R Z5352 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u12 Z1411 12),(R Z6354 u88 88),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R Z2395 u102 102),Z7223,(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3318⟩,⟨⟨Z710,Z5736,Z710,Z710⟩,⟨Z1644,Z6546,Z1644,Z1644⟩,⟨(R u113 Z2635 113),(R Z7518 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4757,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z981,Z6043,Z981,Z981⟩,⟨(R (R Z2080 u102 102) u120 120),Z6817,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,(R Z3015 u90 90)⟩,⟨⟨(R Z295 u102 102),(R (R Z5193 u22 22) u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u26 Z1295 26),Z6182,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u44 Z2243 44),Z7107,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3221⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R (R Z5385 u22 22) u38 38) u86 86) u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1470,Z6402,Z1470,Z1470⟩,⟨Z2495,Z7255,Z2495,Z2495⟩,Z3397⟩,⟨⟨(R u15 Z731 15),(R (R Z5803 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,Z6600,Z1765,Z1765⟩,⟨(R u113 Z2731 113),(R Z7551 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4798 u22 22) u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1046 u17 17) u22 22),Z6080,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2134 u97 97),Z6910,(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3071⟩,⟨⟨Z353,(R (R Z5259 u38 38) u102 102),Z353,Z353⟩,⟨(R u26 Z1314 26),Z6211,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2328,Z7144,Z2328,Z2328⟩,(R u127 Z3249 127)⟩,⟨⟨(R u12 Z586 12),(R (R Z5408 u22 22) u86 86),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1503,Z6452,Z1503,Z1503⟩,⟨(R u113 Z2530 113),(R Z7319 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3491⟩,⟨⟨(R u79 Z754 79),Z5828,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1851 100),Z6671,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z7587,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩,Z3729⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4871 u38 38) u102 102),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1176 u88 88),Z6122,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2150 44),Z7037,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u127 Z3152 127)⟩,⟨⟨Z401,Z5309,Z401,Z401⟩,⟨Z1389,Z6260,Z1389,Z1389⟩,⟨Z2364,Z7195,Z2364,Z2364⟩,(R u63 (R u56 Z3266 56) 63)⟩,⟨⟨Z682,Z5607,Z682,Z682⟩,⟨(R (R Z1552 u86 86) u90 90),Z6494,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2573 113),(R Z7499 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3553⟩,⟨⟨(R u79 Z788 79),Z5964,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6738,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u56 Z2883 56),Z7651,(R u56 Z2883 56),(R u56 Z2883 56)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u81 81),Z6008,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2028,(R Z6793 u88 88),Z2028,Z2028⟩,(R u26 Z2981 26)⟩,⟨⟨(R u65 Z238 65),Z5094,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1280,Z6154,Z1280,Z1280⟩,⟨(R Z2186 u108 108),(R Z7087 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3201⟩,⟨⟨Z459,(R (R Z5359 u22 22) u86 86),Z459,Z459⟩,⟨Z1427,(R Z6362 u88 88),Z1427,Z1427⟩,⟨(R Z2400 u102 102),Z7228,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3351⟩,⟨⟨Z714,(R (R Z5789 u38 38) u102 102),Z714,Z714⟩,⟨Z1655,Z6556,Z1655,Z1655⟩,⟨(R u116 (R u100 Z2683 100) 116),(R Z7525 u88 88),(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4780,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z995 u52 52),Z6052,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R Z2107 u33 33),Z6827,(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u63 Z3025 63)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R (R (R Z5199 u22 22) u38 38) u86 86) u102 102),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u26 Z1299 26),Z6190,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z7114,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,Z3225⟩,⟨⟨(R u79 Z550 79),(R (R Z5390 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1480,Z6410,Z1480,Z1480⟩,⟨Z2504,Z7276,Z2504,Z2504⟩,Z3434⟩,⟨⟨(R u79 Z742 79),(R (R Z5812 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6616,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u113 Z2739 113),(R Z7562 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4811,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1065,Z6098,Z1065,Z1065⟩,⟨(R u44 Z2138 44),(R Z6949 u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R Z3093 u52 52)⟩,⟨⟨Z366,Z5266,Z366,Z366⟩,⟨Z1364,Z6226,Z1364,Z1364⟩,⟨Z2342,Z7159,Z2342,Z2342⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z634 15),Z5432,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1512 26),Z6458,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2541,(R Z7399 u88 88),Z2541,Z2541⟩,Z3498⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5853,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6699,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u63 (R u56 Z2814 56) 63),Z7617,(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,Z3746⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4876,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1181,Z6126,Z1181,Z1181⟩,⟨Z2154,Z7042,Z2154,Z2154⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z405 u88 88),(R (R (R (R Z5318 u22 22) u38 38) u86 86) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1394,Z6290,Z1394,Z1394⟩,⟨Z2371,(R Z7204 u88 88),Z2371,Z2371⟩,(R u63 Z3271 63)⟩,⟨⟨Z691,(R (R Z5654 u38 38) u102 102),Z691,Z691⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6503,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2577 113),(R Z7503 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3575⟩,⟨⟨(R Z810 u76 76),(R Z5975 u88 88),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1923 u97 97),Z6751,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u49 Z2921 49),Z7684,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u81 81),Z6026,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2039,(R Z6798 u88 88),Z2039,Z2039⟩,Z2994⟩,⟨⟨(R Z269 u38 38),(R (R Z5157 u38 38) u102 102),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6166,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u44 Z2191 44),(R Z7093 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3212⟩,⟨⟨(R u26 Z478 26),(R (R Z5366 u22 22) u86 86),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R Z1442 u90 90),(R Z6375 u88 88),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7236,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3359⟩,⟨⟨Z718,(R (R Z5794 u38 38) u102 102),Z718,Z718⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z6568,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u116 (R u100 Z2693 100) 116),(R Z7532 u88 88),(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4788 u22 22) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1004,Z6059,Z1004,Z1004⟩,⟨Z2112,(R Z6887 u88 88),Z2112,Z2112⟩,(R u127 Z3050 127)⟩,⟨⟨(R u79 Z331 79),(R (R Z5204 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1303 26),Z6196,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z7120,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,Z3229⟩,⟨⟨(R u79 Z557 79),(R (R Z5397 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,Z6423,Z1491,Z1491⟩,⟨(R u49 Z2511 49),Z7292,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3456⟩,⟨⟨(R u79 Z746 79),Z5818,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1798 100),Z6631,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2750,Z7568,Z2750,Z2750⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4850 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z6104,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2142,Z6970,Z2142,Z2142⟩,(R u116 Z3108 116)⟩,⟨⟨Z378,(R (R Z5283 u38 38) u102 102),Z378,Z378⟩,⟨Z1371,Z6231,Z1371,Z1371⟩,⟨Z2347,(R Z7174 u88 88),Z2347,Z2347⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z648 79),Z5462,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1529,Z6472,Z1529,Z1529⟩,⟨(R u49 Z2549 49),(R Z7407 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3510⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5890,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R (R Z1893 u33 33) u38 38),Z6719,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u127 Z2849 127),Z7633,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4890,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1190,Z6131,Z1190,Z1190⟩,⟨Z2168,Z7051,Z2168,Z2168⟩,Z3177⟩,⟨⟨(R u1 Z424 1),(R (R Z5325 u22 22) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u12 Z1400 12),Z6310,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2378,(R Z7211 u88 88),Z2378,Z2378⟩,(R u127 Z3291 127)⟩,⟨⟨Z697,Z5700,Z697,Z697⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6512,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),(R Z7508 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3595⟩,⟨⟨(R (R (R Z912 u81 81) u86 86) u90 90),Z5982,(R (R (R Z912 u81 81) u86 86) u90 90),(R (R (R Z912 u81 81) u86 86) u90 90)⟩,⟨Z2004,Z6757,Z2004,Z2004⟩,⟨(R u113 Z2946 113),Z7717,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3848,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z926,Z5991,Z926,Z926⟩,⟨Z2015,Z6767,Z2015,Z2015⟩,⟨(R u113 Z2956 113),Z7765,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z5076 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 Z1201 56),Z6139,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2179,(R Z7068 u88 88),Z2179,Z2179⟩,Z3194⟩,⟨⟨(R u65 Z441 65),(R (R Z5346 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 (R u12 Z1408 12) 26),Z6343,(R u26 (R u12 Z1408 12) 26),(R u26 (R u12 Z1408 12) 26)⟩,⟨Z2387,Z7217,Z2387,Z2387⟩,(R u127 Z3300 127)⟩,⟨⟨Z707,(R (R Z5723 u38 38) u102 102),Z707,Z707⟩,⟨Z1629,Z6536,Z1629,Z1629⟩,⟨(R u113 Z2632 113),(R Z7514 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z975,Z6034,Z975,Z975⟩,⟨(R u100 Z2063 100),(R Z6805 u88 88),(R u100 Z2063 100),(R u100 Z2063 100)⟩,Z3012⟩,⟨⟨Z275,(R (R Z5163 u38 38) u102 102),Z275,Z275⟩,⟨(R u26 Z1292 26),Z6174,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2238 u108 108),Z7098,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3218⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R (R Z5382 u22 22) u38 38) u86 86) u102 102),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1447,(R Z6398 u88 88),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7246,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3392⟩,⟨⟨Z723,(R (R Z5800 u38 38) u102 102),Z723,Z723⟩,⟨(R u100 Z1752 100),Z6588,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2707 49),(R Z7546 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4794 u22 22) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1012 116),Z6071,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R Z2130 u97 97),(R Z6903 u88 88),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u79 Z343 79),Z5239,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1308 26),Z6207,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2319,Z7131,Z2319,Z2319⟩,(R u63 Z3244 63)⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R (R Z5403 u22 22) u86 86),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1499,Z6446,Z1499,Z1499⟩,⟨(R u113 Z2525 113),(R Z7313 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3467⟩,⟨⟨(R u79 Z751 79),Z5824,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1845 100),Z6660,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z7578,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,Z3704⟩⟩,⟨⟨⟨Z139,(R (R Z4868 u38 38) u102 102),Z139,Z139⟩,⟨Z1168,(R Z6116 u88 88),Z1168,Z1168⟩,⟨(R u44 Z2147 44),Z6982,(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u63 Z3128 63)⟩,⟨⟨Z392,Z5299,Z392,Z392⟩,⟨Z1382,Z6252,Z1382,Z1382⟩,⟨Z2355,Z7184,Z2355,Z2355⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z660 79),(R (R Z5599 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6490,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z7491 u88 88),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3524⟩,⟨⟨(R u15 Z768 15),Z5960,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1912,Z6735,Z1912,Z1912⟩,⟨(R u56 Z2875 56),Z7646,(R u56 Z2875 56),(R u56 Z2875 56)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z951,Z5999,Z951,Z951⟩,⟨Z2024,Z6778,Z2024,Z2024⟩,(R u26 Z2972 26)⟩,⟨⟨(R u65 Z232 65),(R (R Z5081 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1261 u17 17),Z6146,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R Z2183 u108 108),(R Z7083 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3198⟩,⟨⟨(R u65 Z450 65),(R (R (R (R Z5354 u22 22) u38 38) u86 86) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u12 Z1413 12),(R Z6356 u88 88),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R Z2396 u102 102),Z7225,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3320⟩,⟨⟨Z711,Z5739,Z711,Z711⟩,⟨Z1645,Z6547,Z1645,Z1645⟩,⟨(R u113 Z2636 113),(R Z7520 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4761,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z982,(R Z6046 u88 88),Z982,Z982⟩,⟨Z2083,Z6819,Z2083,Z2083⟩,(R Z3016 u90 90)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5195 u22 22) u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u26 Z1296 26),Z6184,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u44 Z2245 44),Z7108,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3222⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R (R (R Z5386 u22 22) u38 38) u86 86) u102 102),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1471,Z6404,Z1471,Z1471⟩,⟨(R Z2501 u108 108),Z7256,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3399⟩,⟨⟨(R u15 Z734 15),(R (R Z5805 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6603,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2732 113),(R Z7553 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4800,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1048 u17 17) u22 22),Z6087,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2135 u97 97),Z6916,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u44 Z3074 44)⟩,⟨⟨Z354,Z5260,Z354,Z354⟩,⟨Z1341,Z6212,Z1341,Z1341⟩,⟨Z2329,Z7151,Z2329,Z2329⟩,(R u127 Z3250 127)⟩,⟨⟨Z618,(R (R Z5413 u22 22) u86 86),Z618,Z618⟩,⟨Z1504,Z6454,Z1504,Z1504⟩,⟨(R u113 Z2531 113),Z7331,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3493⟩,⟨⟨(R u79 Z755 79),Z5833,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6672,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2806,Z7596,Z2806,Z2806⟩,Z3735⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4872 u38 38) u102 102),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1177 u88 88),Z6123,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2151 44),(R Z7039 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z402 u88 88),(R (R Z5314 u22 22) u86 86),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1390,Z6267,Z1390,Z1390⟩,⟨Z2367,Z7200,Z2367,Z2367⟩,(R u63 Z3267 63)⟩,⟨⟨Z688,(R (R Z5619 u38 38) u102 102),Z688,Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6495,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2574 113),(R Z7500 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3564⟩,⟨⟨(R u79 Z792 79),Z5967,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6747,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u56 (R Z2884 u52 52) 56),Z7672,(R u56 (R Z2884 u52 52) 56),(R u56 (R Z2884 u52 52) 56)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z965 u81 81),Z6015,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2029,(R Z6794 u88 88),Z2029,Z2029⟩,(R u26 Z2984 26)⟩,⟨⟨(R u65 Z239 65),Z5141,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6155,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2187,(R Z7088 u88 88),Z2187,Z2187⟩,Z3208⟩,⟨⟨(R u26 (R u12 Z471 12) 26),(R (R Z5362 u22 22) u86 86),(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,⟨Z1429,(R Z6363 u88 88),Z1429,Z1429⟩,⟨Z2401,Z7229,Z2401,Z2401⟩,Z3352⟩,⟨⟨Z715,(R (R Z5790 u38 38) u102 102),Z715,Z715⟩,⟨(R Z1656 u88 88),Z6563,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 (R u100 Z2687 100) 116),(R Z7527 u88 88),(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4784 u22 22) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z996 u52 52),Z6054,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R Z2108 u33 33),Z6828,(R Z2108 u33 33),(R Z2108 u33 33)⟩,(R u63 Z3037 63)⟩,⟨⟨(R u15 Z308 15),(R (R Z5200 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1300 26),Z6192,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z7116,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,Z3226⟩,⟨⟨(R u79 Z551 79),(R (R Z5391 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1481,Z6411,Z1481,Z1481⟩,⟨(R Z2505 u108 108),Z7277,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3451⟩,⟨⟨(R u79 Z743 79),(R (R Z5813 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1791 u33 33),Z6623,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2743 113),(R Z7563 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4827,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1069,Z6099,Z1069,Z1069⟩,⟨(R u44 Z2139 44),(R Z6952 u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u116 Z3099 116)⟩,⟨⟨Z369,Z5267,Z369,Z369⟩,⟨Z1366,Z6227,Z1366,Z1366⟩,⟨Z2343,Z7162,Z2343,Z2343⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z5455 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1513 26),Z6460,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2546 49),(R Z7400 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3500⟩,⟨⟨(R u15 Z760 15),Z5858,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6700,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u63 (R u56 Z2815 56) 63),Z7622,(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,Z3756⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4881,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1187,Z6127,Z1187,Z1187⟩,⟨Z2155,Z7043,Z2155,Z2155⟩,(R u127 Z3164 127)⟩,⟨⟨Z406,(R (R Z5320 u22 22) u86 86),Z406,Z406⟩,⟨(R u26 Z1395 26),Z6291,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2374 u38 38),(R Z7205 u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,(R u63 (R u56 Z3272 56) 63)⟩,⟨⟨Z692,(R (R Z5673 u38 38) u102 102),Z692,Z692⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6504,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,(R Z7504 u88 88),Z2594,Z2594⟩,Z3577⟩,⟨⟨Z864,(R Z5976 u88 88),Z864,Z864⟩,⟨Z1977,Z6752,Z1977,Z1977⟩,⟨(R u49 Z2932 49),Z7691,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3879,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z970,Z6027,Z970,Z970⟩,⟨(R u56 Z2040 56),(R Z6799 u88 88),(R u56 Z2040 56),(R u56 Z2040 56)⟩,Z2997⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5158 u38 38) u102 102),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1287 u81 81),Z6167,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u44 Z2192 44),(R Z7094 u88 88),(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z3213⟩,⟨⟨Z492,(R (R Z5367 u22 22) u86 86),Z492,Z492⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6386 u88 88),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7237,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3372⟩,⟨⟨Z719,(R (R Z5795 u38 38) u102 102),Z719,Z719⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z6571,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R (R u116 Z2695 116) u120 120),(R Z7535 u88 88),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z4790 u22 22) u38 38) u86 86) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1005 116),Z6060,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2113,Z6889,Z2113,Z2113⟩,(R u127 Z3051 127)⟩,⟨⟨(R u79 Z334 79),(R (R Z5206 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1304 26),Z6200,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z7121,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,(R u63 Z3235 63)⟩,⟨⟨(R Z562 u76 76),(R (R Z5398 u22 22) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1494,Z6424,Z1494,Z1494⟩,⟨(R u49 Z2514 49),(R Z7307 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3458⟩,⟨⟨(R u79 Z747 79),Z5819,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1799 100),Z6639,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2753,Z7571,Z2753,Z2753⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4852,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z6106,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2143,Z6971,Z2143,Z2143⟩,(R u116 Z3112 116)⟩,⟨⟨Z379,Z5285,Z379,Z379⟩,⟨Z1375,Z6232,Z1375,Z1375⟩,⟨Z2348,Z7176,Z2348,Z2348⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z656 79),Z5486,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1530,Z6478,Z1530,Z1530⟩,⟨(R u49 Z2550 49),(R Z7409 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3512⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z5902,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6721,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u127 Z2850 127),Z7636,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4894,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u56 Z1191 56),Z6132,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2169,Z7052,Z2169,Z2169⟩,Z3182⟩,⟨⟨(R u1 Z426 1),(R (R Z5326 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u12 Z1402 12),Z6311,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2380,(R Z7213 u88 88),Z2380,Z2380⟩,(R u127 Z3293 127)⟩,⟨⟨Z702,(R (R Z5717 u38 38) u102 102),Z702,Z702⟩,⟨Z1606,Z6527,Z1606,Z1606⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7510 u88 88),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3613⟩,⟨⟨(R (R Z914 u81 81) u90 90),Z5983,(R (R Z914 u81 81) u90 90),(R (R Z914 u81 81) u90 90)⟩,⟨Z2006,Z6760,Z2006,Z2006⟩,⟨(R u113 Z2947 113),Z7722,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z940 u17 17),Z5992,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2016,Z6769,Z2016,Z2016⟩,⟨(R u113 Z2958 113),Z7768,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z5077 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u56 Z1202 56),Z6140,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2180,Z7071,Z2180,Z2180⟩,Z3195⟩,⟨⟨(R u65 Z446 65),(R (R Z5348 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1409 26),Z6348,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2390,Z7218,Z2390,Z2390⟩,(R Z3316 u120 120)⟩,⟨⟨Z708,Z5726,Z708,Z708⟩,⟨Z1630,Z6539,Z1630,Z1630⟩,⟨(R u113 Z2633 113),(R Z7515 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z976,Z6035,Z976,Z976⟩,⟨Z2065,Z6806,Z2065,Z2065⟩,(R Z3013 u90 90)⟩,⟨⟨Z284,Z5165,Z284,Z284⟩,⟨(R u26 Z1293 26),(R Z6178 u88 88),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2240 u108 108),Z7100,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3219⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R (R Z5383 u22 22) u38 38) u86 86) u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1452,(R Z6399 u88 88),Z1452,Z1452⟩,⟨(R u44 Z2465 44),Z7247,(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3393⟩,⟨⟨(R u15 Z726 15),(R (R Z5801 u38 38) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1753 100),Z6595,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2719 49),(R Z7548 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3663⟩⟩,⟨⟨⟨Z87,(R (R Z4795 u22 22) u86 86),Z87,Z87⟩,⟨(R u116 Z1016 116),Z6075,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R Z2131 u97 97),Z6905,(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u79 Z344 79),Z5245,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1311 26),Z6208,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2326,Z7133,Z2326,Z2326⟩,(R u63 Z3247 63)⟩,⟨⟨(R u44 (R u12 Z583 12) 44),(R (R Z5404 u22 22) u86 86),(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,⟨Z1500,Z6447,Z1500,Z1500⟩,⟨(R u113 Z2526 113),(R Z7316 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3488⟩,⟨⟨(R u79 Z752 79),Z5826,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6667,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z7581,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,Z3725⟩⟩,⟨⟨⟨Z141,(R (R Z4869 u38 38) u102 102),Z141,Z141⟩,⟨Z1171,Z6118,Z1171,Z1171⟩,⟨(R u44 Z2148 44),Z6985,(R u44 Z2148 44),(R u44 Z2148 44)⟩,(R u63 Z3140 63)⟩,⟨⟨Z394,Z5301,Z394,Z394⟩,⟨Z1387,Z6255,Z1387,Z1387⟩,⟨Z2358,Z7186,Z2358,Z2358⟩,(R u127 Z3263 127)⟩,⟨⟨Z671,Z5601,Z671,Z671⟩,⟨(R Z1549 u90 90),Z6491,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z7494 u88 88),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3525⟩,⟨⟨(R u79 Z786 79),Z5962,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1913,Z6736,Z1913,Z1913⟩,⟨(R u56 (R Z2880 u52 52) 56),Z7648,(R u56 (R Z2880 u52 52) 56),(R u56 (R Z2880 u52 52) 56)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3862,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z961,Z6003,Z961,Z961⟩,⟨Z2025,(R Z6779 u88 88),Z2025,Z2025⟩,Z2977⟩,⟨⟨(R u65 Z233 65),(R (R Z5084 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1273,Z6147,Z1273,Z1273⟩,⟨(R Z2184 u108 108),(R Z7084 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3199⟩,⟨⟨(R u65 Z452 65),(R (R Z5355 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u12 Z1414 12),(R Z6358 u88 88),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2397,Z7226,Z2397,Z2397⟩,Z3324⟩,⟨⟨Z712,Z5741,Z712,Z712⟩,⟨(R Z1653 u88 88),Z6548,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u116 (R u100 Z2681 100) 116),(R Z7521 u88 88),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4768 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z984,(R Z6047 u88 88),Z984,Z984⟩,⟨(R Z2104 u33 33),Z6821,(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R Z3017 u90 90)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5196 u22 22) u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u26 Z1297 26),Z6186,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z7111,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,Z3223⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R (R (R Z5388 u22 22) u38 38) u86 86) u102 102),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1478,Z6406,Z1478,Z1478⟩,⟨(R Z2502 u108 108),Z7264,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3432⟩,⟨⟨(R u15 Z739 15),(R (R Z5806 u38 38) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6607,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u113 Z2733 113),(R Z7555 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4806,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1063,Z6088,Z1063,Z1063⟩,⟨Z2136,(R Z6947 u88 88),Z2136,Z2136⟩,(R u44 Z3083 44)⟩,⟨⟨Z364,Z5262,Z364,Z364⟩,⟨Z1343,Z6218,Z1343,Z1343⟩,⟨Z2338,Z7154,Z2338,Z2338⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z5414 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1507 26),Z6455,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2534 113),Z7336,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3495⟩,⟨⟨(R u79 Z757 79),Z5839,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6695,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u63 (R u56 Z2808 56) 63),Z7604,(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩,Z3742⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z4874 u38 38) u102 102),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1179 u88 88),Z6124,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2152 44),Z7040,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z403 u88 88),(R (R Z5315 u22 22) u86 86),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1392,Z6272,Z1392,Z1392⟩,⟨(R Z2369 u38 38),(R Z7202 u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u63 Z3268 63)⟩,⟨⟨Z689,(R (R Z5621 u38 38) u102 102),Z689,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6496,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),(R Z7501 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3566⟩,⟨⟨(R u79 Z793 79),Z5968,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6748,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨Z2912,Z7674,Z2912,Z2912⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z966 u81 81),Z6016,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2030,(R Z6795 u88 88),Z2030,Z2030⟩,Z2986⟩,⟨⟨Z244,Z5142,Z244,Z244⟩,⟨(R (R Z1283 u81 81) u90 90),Z6156,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2188 u108 108),(R Z7089 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3210⟩,⟨⟨(R u12 Z472 12),(R (R (R (R Z5364 u22 22) u38 38) u86 86) u102 102),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1438,(R Z6373 u88 88),Z1438,Z1438⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7231,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3353⟩,⟨⟨Z716,(R (R Z5791 u38 38) u102 102),Z716,Z716⟩,⟨(R Z1657 u88 88),Z6566,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u116 Z2688 116),(R Z7529 u88 88),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4786 u22 22) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z998,Z6055,Z998,Z998⟩,⟨(R Z2109 u33 33),Z6829,(R Z2109 u33 33),(R Z2109 u33 33)⟩,(R u127 Z3045 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z5201 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1301 26),Z6194,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z7117,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,Z3227⟩,⟨⟨(R u79 Z555 79),(R (R Z5393 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1482,Z6412,Z1482,Z1482⟩,⟨(R u49 Z2509 49),Z7282,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3452⟩,⟨⟨(R u79 Z744 79),(R (R Z5816 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1796 100),Z6627,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2744 113),(R Z7566 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4829 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z6100,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u44 Z2140 44),(R Z6955 u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3101⟩,⟨⟨Z372,(R (R Z5277 u38 38) u102 102),Z372,Z372⟩,⟨Z1369,Z6228,Z1369,Z1369⟩,⟨Z2344,Z7169,Z2344,Z2344⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z646 79),Z5457,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,Z6467,Z1516,Z1516⟩,⟨(R u49 Z2547 49),(R Z7401 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3505⟩,⟨⟨(R u15 Z761 15),Z5859,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u100 Z1866 100) u108 108),Z6711,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u127 Z2846 127),Z7629,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3758⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4883,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1188,Z6128,Z1188,Z1188⟩,⟨Z2156,Z7044,Z2156,Z2156⟩,(R u127 Z3165 127)⟩,⟨⟨(R u1 Z408 1),(R (R Z5322 u22 22) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 (R u12 Z1397 12) 26),Z6292,(R u26 (R u12 Z1397 12) 26),(R u26 (R u12 Z1397 12) 26)⟩,⟨Z2375,(R Z7206 u88 88),Z2375,Z2375⟩,(R u63 (R u56 Z3273 56) 63)⟩,⟨⟨Z694,(R (R Z5674 u38 38) u102 102),Z694,Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6507,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2606 49),(R Z7505 u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3589⟩,⟨⟨(R u26 Z878 26),Z5978,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1978,Z6753,Z1978,Z1978⟩,⟨(R u113 Z2940 113),Z7696,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z971,Z6028,Z971,Z971⟩,⟨(R u56 Z2050 56),(R Z6800 u88 88),(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3002⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5159 u38 38) u102 102),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u26 Z1289 26),Z6168,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2229,Z7095,Z2229,Z2229⟩,Z3214⟩,⟨⟨Z503,(R (R Z5369 u22 22) u86 86),Z503,Z503⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6387 u88 88),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7238,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3375⟩,⟨⟨Z720,(R (R Z5796 u38 38) u102 102),Z720,Z720⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6575,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u49 Z2701 49),(R Z7537 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4791 u22 22) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1006 116),Z6063,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2115,Z6890,Z2115,Z2115⟩,(R u127 Z3056 127)⟩,⟨⟨(R u79 Z335 79),(R (R Z5207 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1305 26),Z6202,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2295,Z7124,Z2295,Z2295⟩,(R u63 Z3237 63)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R Z5399 u22 22) u86 86),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1495,Z6426,Z1495,Z1495⟩,⟨(R u49 Z2515 49),(R Z7308 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3460⟩,⟨⟨(R u79 Z748 79),Z5821,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1800 100),Z6640,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7574,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4853,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1129,Z6108,Z1129,Z1129⟩,⟨Z2144,Z6972,Z2144,Z2144⟩,(R u116 Z3115 116)⟩,⟨⟨Z380,Z5288,Z380,Z380⟩,⟨Z1376,Z6242,Z1376,Z1376⟩,⟨Z2349,Z7177,Z2349,Z2349⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z657 79),Z5495,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1536,Z6480,Z1536,Z1536⟩,⟨(R u49 Z2551 49),Z7422,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3515⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z5955,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6731,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u127 Z2852 127),Z7639,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4899,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u56 Z1192 56),Z6134,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2170,(R Z7054 u88 88),Z2170,Z2170⟩,Z3188⟩,⟨⟨(R u65 Z434 65),(R (R Z5341 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u12 Z1404 12),Z6323,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2381,(R Z7214 u88 88),Z2381,Z2381⟩,(R u127 Z3294 127)⟩,⟨⟨Z703,(R (R Z5718 u38 38) u102 102),Z703,Z703⟩,⟨Z1617,Z6530,Z1617,Z1617⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7511 u88 88),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3614⟩,⟨⟨(R (R (R Z915 u81 81) u86 86) u90 90),Z5984,(R (R (R Z915 u81 81) u86 86) u90 90),(R (R (R Z915 u81 81) u86 86) u90 90)⟩,⟨Z2007,Z6762,Z2007,Z2007⟩,⟨(R u113 Z2952 113),Z7729,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z941 u17 17),Z5995,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2019,Z6772,Z2019,Z2019⟩,⟨Z2961,Z7829,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z5079 u22 22) u38 38) u86 86) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1235,Z6143,Z1235,Z1235⟩,⟨Z2181,Z7081,Z2181,Z2181⟩,Z3196⟩,⟨⟨(R u65 Z447 65),(R (R Z5350 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 (R u12 Z1410 12) 26),(R Z6350 u88 88),(R u26 (R u12 Z1410 12) 26),(R u26 (R u12 Z1410 12) 26)⟩,⟨Z2393,Z7220,Z2393,Z2393⟩,Z3317⟩,⟨⟨Z709,Z5734,Z709,Z709⟩,⟨Z1631,Z6543,Z1631,Z1631⟩,⟨(R u113 Z2634 113),(R Z7516 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4752 u22 22) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z978,Z6036,Z978,Z978⟩,⟨(R u100 Z2074 100),Z6808,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R Z3014 u90 90)⟩,⟨⟨(R Z294 u86 86),Z5168,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u26 Z1294 26),(R Z6179 u88 88),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2241,Z7106,Z2241,Z2241⟩,Z3220⟩,⟨⟨(R Z510 u90 90),(R (R (R (R Z5384 u22 22) u38 38) u86 86) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1466,(R Z6400 u88 88),Z1466,Z1466⟩,⟨Z2478,Z7250,Z2478,Z2478⟩,Z3395⟩,⟨⟨(R u15 Z730 15),(R (R Z5802 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6599,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u113 Z2727 113),(R Z7550 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3665⟩⟩,⟨⟨⟨Z88,(R (R Z4797 u22 22) u86 86),Z88,Z88⟩,⟨(R Z1017 u88 88),Z6079,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R Z2133 u97 97),Z6906,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3068⟩,⟨⟨(R u79 Z346 79),Z5246,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1313 26),Z6210,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2327,Z7136,Z2327,Z2327⟩,(R u127 Z3248 127)⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R Z5407 u22 22) u86 86),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u26 Z1501 26),Z6448,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2527 113),(R Z7318 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3489⟩,⟨⟨(R u79 Z753 79),Z5827,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6670,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7584,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3726⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4870 u38 38) u102 102),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1174,Z6120,Z1174,Z1174⟩,⟨(R u44 Z2149 44),Z7018,(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R u127 Z3151 127)⟩,⟨⟨(R Z400 u88 88),Z5302,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1388,Z6256,Z1388,Z1388⟩,⟨Z2361,Z7187,Z2361,Z2361⟩,(R u63 Z3265 63)⟩,⟨⟨Z676,Z5606,Z676,Z676⟩,⟨(R (R Z1551 u86 86) u90 90),Z6492,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2572 113),(R Z7497 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3536⟩,⟨⟨(R u79 Z787 79),Z5963,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1917,Z6737,Z1917,Z1917⟩,⟨(R u56 (R Z2881 u52 52) 56),Z7650,(R u56 (R Z2881 u52 52) 56),(R u56 (R Z2881 u52 52) 56)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z963,Z6007,Z963,Z963⟩,⟨Z2027,Z6781,Z2027,Z2027⟩,(R u26 Z2978 26)⟩,⟨⟨(R u65 Z237 65),(R (R Z5087 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1274,Z6148,Z1274,Z1274⟩,⟨(R Z2185 u108 108),(R Z7085 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3200⟩,⟨⟨Z455,(R (R Z5356 u22 22) u86 86),Z455,Z455⟩,⟨Z1425,(R Z6360 u88 88),Z1425,Z1425⟩,⟨(R Z2398 u102 102),Z7227,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3326⟩,⟨⟨Z713,Z5748,Z713,Z713⟩,⟨(R Z1654 u88 88),Z6555,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u116 Z2682 116),(R Z7524 u88 88),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4775 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z987,Z6050,Z987,Z987⟩,⟨(R Z2105 u33 33),Z6822,(R Z2105 u33 33),(R Z2105 u33 33)⟩,Z3018⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z5197 u22 22) u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u26 Z1298 26),Z6188,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u44 Z2248 44),Z7112,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3224⟩,⟨⟨(R u15 Z531 15),(R (R (R (R Z5389 u22 22) u38 38) u86 86) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1479,Z6408,Z1479,Z1479⟩,⟨(R Z2503 u108 108),Z7270,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3433⟩,⟨⟨(R u15 Z741 15),(R (R Z5807 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6615,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u113 Z2738 113),(R Z7556 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4807,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1064,Z6095,Z1064,Z1064⟩,⟨(R u44 Z2137 44),(R Z6948 u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u44 Z3087 44)⟩,⟨⟨Z365,Z5264,Z365,Z365⟩,⟨Z1362,Z6220,Z1362,Z1362⟩,⟨Z2339,Z7157,Z2339,Z2339⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z622 15),(R (R Z5417 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1510,Z6456,Z1510,Z1510⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7343,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3496⟩,⟨⟨Z758,Z5843,Z758,Z758⟩,⟨(R u100 Z1857 100),Z6696,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u63 (R u56 Z2811 56) 63),Z7611,(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩,Z3745⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4875 u38 38) u102 102),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1180 u88 88),Z6125,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2153,Z7041,Z2153,Z2153⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z404 u88 88),(R (R Z5316 u22 22) u86 86),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1393,Z6280,Z1393,Z1393⟩,⟨(R Z2370 u38 38),(R Z7203 u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u63 (R u56 Z3269 56) 63)⟩,⟨⟨Z690,Z5636,Z690,Z690⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6500,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2576 113),(R Z7502 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3572⟩,⟨⟨(R u79 Z794 79),(R Z5974 u88 88),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6750 u88 88),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u49 Z2920 49),Z7677,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u81 81),Z6023,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u56 Z2038 56),(R Z6796 u88 88),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z2992⟩,⟨⟨Z247,Z5144,Z247,Z247⟩,⟨(R (R Z1285 u81 81) u90 90),Z6163,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2189,(R Z7091 u88 88),Z2189,Z2189⟩,Z3211⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R (R Z5365 u22 22) u86 86),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6374 u88 88),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7234,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3357⟩,⟨⟨Z717,(R (R Z5792 u38 38) u102 102),Z717,Z717⟩,⟨Z1712,Z6567,Z1712,Z1712⟩,⟨(R u116 (R u100 Z2689 100) 116),(R Z7530 u88 88),(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4787 u22 22) u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1000 116),Z6056,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2110,Z6880,Z2110,Z2110⟩,(R u127 Z3049 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z5202 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1302 26),Z6195,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z7118,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,Z3228⟩,⟨⟨(R u79 Z556 79),(R (R Z5395 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,Z6416,Z1490,Z1490⟩,⟨(R u49 Z2510 49),Z7289,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3454⟩,⟨⟨(R u79 Z745 79),Z5817,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1797 100),Z6628,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2745 113),Z7567,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4840 u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z6102,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2141,(R Z6957 u88 88),Z2141,Z2141⟩,(R u116 Z3106 116)⟩,⟨⟨Z377,(R (R Z5281 u38 38) u102 102),Z377,Z377⟩,⟨Z1370,Z6230,Z1370,Z1370⟩,⟨Z2345,Z7172,Z2345,Z2345⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z647 79),Z5458,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1519 26),Z6468,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2548 49),(R Z7404 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3508⟩,⟨⟨(R u15 Z762 15),Z5864,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1892 u33 33) u38 38),Z6712,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u127 Z2847 127),Z7632,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3759⟩⟩,⟨⟨⟨Z194,Z4885,Z194,Z194⟩,⟨(R u56 Z1189 56),Z6130,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2167,Z7046,Z2167,Z2167⟩,(R u127 Z3166 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5323 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1398 26),Z6304,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2377,(R Z7208 u88 88),Z2377,Z2377⟩,(R u63 Z3274 63)⟩,⟨⟨Z696,(R (R Z5678 u38 38) u102 102),Z696,Z696⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6508,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2608 49),(R Z7506 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3591⟩,⟨⟨(R (R Z887 u17 17) u22 22),Z5980,(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨Z2002,Z6754,Z2002,Z2002⟩,⟨(R u113 Z2943 113),Z7714,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z972,Z6030,Z972,Z972⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6802 u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,Z3003⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5160 u38 38) u102 102),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 Z1290 26),Z6170,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2236 u108 108),Z7096,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3216⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5371 u22 22) u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1445 u76 76),(R Z6388 u88 88),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7241,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3378⟩,⟨⟨Z721,(R (R Z5797 u38 38) u102 102),Z721,Z721⟩,⟨(R (R Z1736 u33 33) u36 36),Z6579,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u49 Z2705 49),(R Z7539 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4792 u22 22) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1010,Z6067,Z1010,Z1010⟩,⟨Z2116,Z6894,Z2116,Z2116⟩,(R u127 Z3057 127)⟩,⟨⟨(R u79 Z340 79),Z5236,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1306 26),Z6203,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2300,Z7126,Z2300,Z2300⟩,(R u63 Z3239 63)⟩,⟨⟨(R u12 Z579 12),(R (R Z5401 u22 22) u86 86),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1496,Z6428,Z1496,Z1496⟩,⟨(R u49 Z2518 49),(R Z7309 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3463⟩,⟨⟨(R u79 Z749 79),Z5822,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,Z6647,Z1808,Z1808⟩,⟨(R (R Z2800 u102 102) u120 120),Z7576,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4855,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1130,(R Z6114 u88 88),Z1130,Z1130⟩,⟨Z2145,Z6975,Z2145,Z2145⟩,(R Z3120 u108 108)⟩,⟨⟨Z383,Z5292,Z383,Z383⟩,⟨Z1377,Z6246,Z1377,Z1377⟩,⟨Z2351,Z7178,Z2351,Z2351⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z658 79),Z5497,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1542,Z6487,Z1542,Z1542⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z7489 u88 88),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3517⟩,⟨⟨(R u15 Z766 15),Z5958,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1897 u33 33),Z6732,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R Z2855 u120 120),Z7642,(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5057 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1199,Z6135,Z1199,Z1199⟩,⟨Z2171,Z7057,Z2171,Z2171⟩,Z3190⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5343 u22 22) u38 38) u86 86) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 (R u12 Z1406 12) 26),Z6327,(R u26 (R u12 Z1406 12) 26),(R u26 (R u12 Z1406 12) 26)⟩,⟨Z2384,Z7215,Z2384,Z2384⟩,(R u127 Z3296 127)⟩,⟨⟨Z705,(R (R Z5719 u38 38) u102 102),Z705,Z705⟩,⟨Z1627,Z6532,Z1627,Z1627⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7512 u88 88),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3615⟩,⟨⟨Z917,Z5988,Z917,Z917⟩,⟨Z2010,Z6763,Z2010,Z2010⟩,⟨(R u113 Z2953 113),Z7755,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3843⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27575 ok27575)
