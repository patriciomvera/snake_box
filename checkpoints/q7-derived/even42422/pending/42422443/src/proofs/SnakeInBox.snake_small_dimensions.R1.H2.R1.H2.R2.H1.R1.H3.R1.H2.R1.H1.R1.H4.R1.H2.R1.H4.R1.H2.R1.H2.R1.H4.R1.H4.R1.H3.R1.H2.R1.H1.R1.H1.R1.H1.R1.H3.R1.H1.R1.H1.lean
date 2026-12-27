import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s25334 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342673) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 8855446071655795523656) (lf 1351717) (lf 1351717)) (node (lf 113813078204559) (lf 9395896332) (lf 113813078204559) (lf 113813078204559)) (lf 1135039063399416036)) (node (node (lf 900799099506311300) (lf 6862945479326081286160) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1342130966160039946) (lf 11006631972) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 134704470319253) (lf 7453367401470543560740) (lf 134704470319253) (lf 134704470319253)) (lf 13724936101522781798484)) (node (node (lf 720655664502898824) (lf 9298140883638609985564) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 67623924949019) (lf 1044950569250971730) (lf 67623924949019) (lf 67623924949019)) (node (lf 1008927827197329564) (lf 1062960569982206000) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 2072701)) (node (node (lf 1286173) (lf 116561655005256) (lf 1286173) (lf 1286173)) (node (lf 44535120453641) (lf 107761266884616) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 990902974870585418) (lf 16040911047) (lf 16040911047)) (lf 3277077))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912192706764806) (lf 666607518017028104) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 53331750412305) (lf 990873288056373268) (lf 53331750412305) (lf 53331750412305)) (lf 16040943823)) (node (node (lf 13624369291) (lf 123154966773776) (lf 13624369291) (lf 13624369291)) (node (lf 131403384938639) (lf 122608834625584) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116164759) (lf 91264834207782) (lf 135804116164759) (lf 135804116164759)) (lf 8121147495)) (node (node (lf 12013756563) (lf 100066832859176) (lf 12013756563) (lf 12013756563)) (node (lf 12685107357) (lf 5460866824533992112136) (lf 12685107357) (lf 12685107357)) (node (lf 12987084341976450695200) (lf 101167015591986) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 139104664395965)) (node (node (lf 103914386186381) (lf 138553095848026) (lf 103914386186381) (lf 103914386186381)) (node (lf 1044945627757707400) (lf 8707854069482969071624) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 108807456308923179341512744) (lf 134154512400466) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3227941))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 738667311078342668) (lf 26940786663433) (lf 26940786663433)) (node (lf 12470512453668972429395) (lf 1044916484390387732) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 111225344864161882050265136)) (node (node (lf 1140973575) (lf 8265042144118633463824) (lf 1140973575) (lf 1140973575)) (node (lf 133603213631667) (lf 14966882372) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410684874907) (lf 127554489745446) (lf 120410684874907) (lf 120410684874907)) (lf 66528440295481)) (node (node (lf 1237015) (lf 8855446054063609479208) (lf 1237015) (lf 1237015)) (node (lf 117111478853765) (lf 6272631650169745866760) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 129754720993336) (lf 1990887) (lf 1990887)) (lf 2056415)) (node (node (lf 270351) (lf 119859250413626) (lf 270351) (lf 270351)) (node (lf 119860593516682) (lf 8560027917512914272268) (lf 119860593516682) (lf 119860593516682)) (lf 136905372803273) (lf 3309873))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 738671709124853780) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132995625029) (lf 8560036937906308562980) (lf 51132995625029) (lf 51132995625029)) (lf 16577896691)) (node (node (lf 7600842263877932630150) (lf 92369446043676) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135801968418983) (lf 1004418179181199434) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389402717) (lf 12616958000) (lf 8389402717) (lf 8389402717)) (lf 136905574121656)) (node (node (lf 1261038684136980488) (lf 1785946) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 12027736550504451858438) (lf 8707628889501600137224) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638241445) (lf 1044942872669454404) (lf 15638241445) (lf 15638241445)) (lf 3285391)) (node (node (lf 1826967) (lf 123159932829786) (lf 1826967) (lf 1826967)) (node (lf 5436383245) (lf 1062926485121531916) (lf 5436383245) (lf 5436383245)) (lf 16040960235) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 1106053) (lf 1106053)) (node (lf 1315106069458231300) (lf 8265123242996786741326) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 999912930287337614) (lf 120955675049996) (lf 999912930287337614) (lf 999912930287337614)) (lf 138554573168868)) (node (node (lf 1138699) (lf 8264898028930557345808) (lf 1138699) (lf 1138699)) (node (lf 128655344124075) (lf 1044925280483532836) (lf 128655344124075) (lf 128655344124075)) (node (lf 134704470204565) (lf 909817290051633188) (lf 134704470204565) (lf 134704470204565)) (lf 139104664576213)) (node (node (lf 1204243) (lf 109962437656616) (lf 1204243) (lf 1204243)) (node (lf 103916399648923) (lf 14764728412) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 129749620490288) (lf 1826911) (lf 1826911)) (lf 114852675792889672658288700)) (node (node (lf 33537050976269) (lf 131954818023496) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729259970569) (lf 108860778528776) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 129755928952906) (lf 15503777959) (lf 15503777959)) (lf 3424537))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 100617059360903) (lf 74773166424072) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436416017) (lf 101165002326036) (lf 5436416017) (lf 5436416017)) (lf 16040714415)) (node (node (lf 15944059559941) (lf 95667175669776) (lf 15944059559941) (lf 15944059559941)) (node (lf 130853629116558) (lf 115455096930352) (lf 130853629116558) (lf 130853629116558)) (node (lf 1108007568553951382) (lf 101166210285606) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 7986667575)) (node (node (lf 1220629) (lf 117659019165736) (lf 1220629) (lf 1220629)) (node (lf 516155) (lf 7231754255613330292744) (lf 516155) (lf 516155)) (node (lf 123709958095008) (lf 103366441533496) (lf 123709958095008) (lf 123709958095008)) (lf 1139548161054572732)) (node (node (lf 121506840682645) (lf 136355548954736) (lf 121506840682645) (lf 121506840682645)) (node (lf 6107553867) (lf 666609713886167052) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803303) (lf 134155988795496) (lf 136905372803303) (lf 136905372803303)) (lf 3162407))) (node (node (node (lf 4764803079) (lf 3506545) (lf 4764803079) (lf 4764803079)) (node (lf 57727112241161) (lf 891789698409218060) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410953392339) (lf 120956211920916) (lf 120410953392339) (lf 120410953392339)) (lf 132507192107241)) (node (node (lf 3154239495) (lf 8265069165716397735952) (lf 3154239495) (lf 3154239495)) (node (lf 133053122240658) (lf 1062972120760156228) (lf 133053122240658) (lf 133053122240658)) (node (lf 9224371956933029609626) (lf 107763548586026) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 13872528070710259515448)) (node (node (lf 5838921751) (lf 109962840309806) (lf 5838921751) (lf 5838921751)) (node (lf 116561655931012) (lf 738665111048454152) (lf 116561655931012) (lf 116561655931012)) (node (lf 7315726437) (lf 1044938474622943292) (lf 7315726437) (lf 7315726437)) (lf 137455464202462)) (node (node (lf 188431) (lf 138551887888456) (lf 188431) (lf 188431)) (node (lf 5436432453) (lf 8707610877302113878028) (lf 5436432453) (lf 5436432453)) (lf 9150666052579048063176) (lf 3359031))) (node (node (node (lf 2751602697) (lf 3416479) (lf 2751602697) (lf 2751602697)) (node (lf 128104447402121) (lf 945837291984273428) (lf 128104447402121) (lf 128104447402121)) (node (lf 46734814781461) (lf 882795691481890852) (lf 46734814781461) (lf 46734814781461)) (lf 16577880275)) (node (node (lf 44531361882121) (lf 113260167282716) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107986675685179542) (lf 1044946171204460618) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8389369885) (lf 107757508788272) (lf 8389369885) (lf 8389369885)) (lf 8389615675)) (node (node (lf 3959660571) (lf 2064508) (lf 3959660571) (lf 3959660571)) (node (lf 127008023060679) (lf 945830694041813000) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 120959433146436) (lf 16443547845) (lf 16443547845)) (lf 3350935)) (node (node (lf 270365) (lf 7896134315027861192776) (lf 270365) (lf 270365)) (node (lf 7315628101) (lf 101164465455116) (lf 7315628101) (lf 7315628101)) (lf 16040943819) (lf 3293511)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 15302197413) (lf 8265123246295321624660) (lf 15302197413) (lf 15302197413)) (node (lf 5436465225) (lf 8707908114877520871436) (lf 5436465225) (lf 5436465225)) (lf 7584211023)) (node (node (lf 5033517067) (lf 95667175669776) (lf 5033517067) (lf 5033517067)) (node (lf 1433647) (lf 1004413778718703654) (lf 1433647) (lf 1433647)) (node (lf 1098995421161226388) (lf 1062939679261327396) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 139104664461525)) (node (node (lf 5570256915) (lf 119858042454056) (lf 5570256915) (lf 5570256915)) (node (lf 138001394393243) (lf 15838576735) (lf 138001394393243) (lf 138001394393243)) (node (lf 778319) (lf 15570108464) (lf 778319) (lf 778319)) (lf 139105067245805)) (node (node (lf 85837127537679366701088780) (lf 123159127523406) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12101532530700077006856) (lf 9127460872) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 66527500754985) (lf 15570108496) (lf 66527500754985) (lf 66527500754985)) (lf 3391773))) (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981128999046) (lf 1004413776705437704) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 62128917192777) (lf 107762072190996) (lf 62128917192777) (lf 62128917192777)) (lf 62129722695761)) (node (node (lf 702640716170477700) (lf 113259361976336) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62125695639569) (lf 122610311200816) (lf 62125695639569) (lf 62125695639569)) (node (lf 51133398278219) (lf 8560172046994641551398) (lf 51133398278219) (lf 51133398278219)) (lf 16712130743)) (node (node (lf 10182981046450943836164) (lf 8855256902879259574312) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12617973920) (lf 6051198663690790535176) (lf 12617973920) (lf 12617973920)) (node (lf 876645) (lf 108863999754296) (lf 876645) (lf 876645)) (lf 1056887)) (node (node (lf 121506572181645) (lf 116559910174766) (lf 121506572181645) (lf 121506572181645)) (node (lf 58829979639883) (lf 81373255860236) (lf 58829979639883) (lf 58829979639883)) (lf 136904835915945) (lf 3162411))) (node (node (node (lf 10134560903) (lf 3309941) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 9396019212) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410819158163) (lf 8707908119275567382548) (lf 120410819158163) (lf 120410819158163)) (lf 16175186152)) (node (node (lf 9731956871) (lf 8265123208911926280208) (lf 9731956871) (lf 9731956871)) (node (lf 31339772796967) (lf 945864779774967878) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 120957688315946) (lf 68725987057755) (lf 68725987057755)) (lf 136905775554793)) (node (node (lf 14429642887) (lf 136351119769646) (lf 14429642887) (lf 14429642887)) (node (lf 1630279) (lf 747672308155727880) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 8560181070686570725444) (lf 7852630117) (lf 7852630117)) (lf 8658034801)) (node (node (lf 1319067) (lf 123159127523406) (lf 1319067) (lf 1319067)) (node (lf 6241738821) (lf 828739301008605196) (lf 6241738821) (lf 6241738821)) (lf 9150666052579047833768) (lf 3391803))) (node (node (node (lf 92918464454791) (lf 3408255) (lf 92918464454791) (lf 92918464454791)) (node (lf 128105521160329) (lf 1062930883168428052) (lf 128105521160329) (lf 128105521160329)) (node (lf 64327672045589) (lf 1044925280483147812) (lf 64327672045589) (lf 64327672045589)) (lf 16309182643)) (node (node (lf 82209907356971112272592904) (lf 138548935098396) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8120639543) (lf 778320) (lf 8120639543) (lf 8120639543)) (node (lf 139103053766869) (lf 1062957271447273520) (lf 139103053766869) (lf 139103053766869)) (lf 16980599003)) (node (node (lf 10537361547) (lf 117659958689846) (lf 10537361547) (lf 10537361547)) (node (lf 1035941177416278150) (lf 1062924286098276360) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7047274567) (lf 8707854102468317904964) (lf 7047274567) (lf 7047274567)) (lf 3293449)) (node (node (lf 794657) (lf 9298086864632337252424) (lf 794657) (lf 794657)) (node (lf 12249124504285802479628) (lf 8117450174931155845132) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 15772246187) (lf 3244363)))) (node (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 30239724216359) (lf 8855446081551400173658) (lf 30239724216359) (lf 30239724216359)) (node (lf 53331750412361) (lf 846758097833033748) (lf 53331750412361) (lf 53331750412361)) (lf 16175194347)) (node (node (lf 13624254603) (lf 109960827043856) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122137102) (lf 11409285162) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12618104422856248672278) (lf 134151425392676) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1117027414004498644)) (node (node (lf 12013707411) (lf 138549740404776) (lf 12013707411) (lf 12013707411)) (node (lf 1126003273486385306) (lf 1044956066809110620) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1827023) (lf 1062970465587003440) (lf 1827023) (lf 1827023)) (lf 139105067180221)) (node (node (lf 85837127663781805736230924) (lf 123159664394326) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 128106595131529) (lf 120955406614536) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 1098999263142838352) (lf 66528037642313) (lf 66528037642313)) (lf 3490079))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174565) (lf 1062924286098661384) (lf 31338833174565) (lf 31338833174565)) (node (lf 101553901350691461298454544) (lf 111060607123476) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 70926084153393)) (node (node (lf 85771370446980) (lf 131951059927056) (lf 85771370446980) (lf 85771370446980)) (node (lf 1369155862660448272) (lf 1004411581708681284) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 121510733439131) (lf 11140726822) (lf 121510733439131) (lf 121510733439131)) (lf 16577781943)) (node (node (lf 954848892909928580) (lf 8265042157312772997160) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1507488) (lf 7453151213295266594824) (lf 1507488) (lf 1507488)) (node (lf 1892581) (lf 1062950674377605176) (lf 1892581) (lf 1892581)) (lf 974959)) (node (node (lf 8117288054694580748428) (lf 8265069182209072152622) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129207314800843) (lf 738667307924226060) (lf 129207314800843) (lf 129207314800843)) (lf 132506789388457) (lf 3359023))) (node (node (node (lf 13355835527) (lf 3424633) (lf 13355835527) (lf 13355835527)) (node (lf 57728186064937) (lf 1044912086343999500) (lf 57728186064937) (lf 57728186064937)) (node (lf 1089988771796639890) (lf 7231871364596804927524) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 7852679219)) (node (node (lf 13892706443) (lf 9150593946049359642640) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 1004423676470984774) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241869853) (lf 12348489776) (lf 6241869853) (lf 6241869853)) (lf 136905708437736)) (node (node (lf 3825393673) (lf 1638472) (lf 3825393673) (lf 3825393673)) (node (lf 56630687883271) (lf 8560036922513145774088) (lf 56630687883271) (lf 56630687883271)) (node (lf 6778560549) (lf 8117477227315245695044) (lf 6778560549) (lf 6778560549)) (lf 3187075)) (node (node (lf 1269911) (lf 131955623329876) (lf 1269911) (lf 1269911)) (node (lf 6241738765) (lf 76971183046668) (lf 6241738765) (lf 6241738765)) (lf 7315742795) (lf 3195205))) (node (node (node (lf 110510650499205) (lf 85771570872336) (lf 110510650499205) (lf 110510650499205)) (node (lf 8560118005452542083208) (lf 891802892548751396) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 134705007206611) (lf 101166076067876) (lf 134705007206611) (lf 134705007206611)) (lf 68727597867109)) (node (node (lf 82209907429036952849055752) (lf 138548935098396) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622825) (lf 129757338239056) (lf 16711622825) (lf 16711622825)) (node (lf 123709890928797) (lf 1044943972181000240) (lf 123709890928797) (lf 123709890928797)) (lf 16846250203)) (node (node (lf 14698111123) (lf 116560715481146) (lf 14698111123) (lf 14698111123)) (node (lf 44535120453701) (lf 8560117987306438590472) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 1062958370958999622) (lf 16040927463) (lf 16040927463)) (lf 3440913)) (node (node (lf 15100813469) (lf 8855401035659521736776) (lf 15100813469) (lf 15100813469)) (node (lf 44535523106831) (lf 111060070252556) (lf 44535523106831) (lf 44535523106831)) (lf 13429788193594314408036) (lf 3457359))))) (node (node (node (node (node (lf 155653) (lf 3162451) (lf 155653) (lf 155653)) (node (lf 160531382312964) (lf 9298167929425630068808) (lf 160531382312964) (lf 160531382312964)) (node (lf 131405532717199) (lf 990868890010124300) (lf 131405532717199) (lf 131405532717199)) (lf 131957302051044)) (node (node (lf 900812293645844612) (lf 7379454313390888255504) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1342130966965346314) (lf 14966620196) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 134705007206597) (lf 882795692287361060) (lf 134705007206597) (lf 134705007206597)) (lf 13724936103172250566740)) (node (node (lf 87970662170764) (lf 95668786282536) (lf 87970662170764) (lf 87970662170764)) (node (lf 94905178124558541550665754) (lf 1062964968028889170) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520860) (lf 655408) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 68727329366109)) (node (node (lf 15944730714125) (lf 117661166649416) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259986953) (lf 8560172030501967134728) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 1044946171204337738) (lf 16040911015) (lf 16040911015)) (lf 3293461))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 100617059377319) (lf 1004384089891045384) (lf 100617059377319) (lf 100617059377319)) (node (lf 62127843434513) (lf 1062930883168043028) (lf 62127843434513) (lf 62127843434513)) (lf 16040943791)) (node (node (lf 13624500363) (lf 131951059927056) (lf 13624500363) (lf 13624500363)) (node (lf 96218677297294) (lf 111057050353712) (lf 96218677297294) (lf 96218677297294)) (node (lf 135804116066455) (lf 11140464678) (lf 135804116066455) (lf 135804116066455)) (lf 8121147479)) (node (node (lf 14161240211) (lf 109962437656616) (lf 14161240211) (lf 14161240211)) (node (lf 16980091067) (lf 6051162634893771505672) (lf 16980091067) (lf 16980091067)) (node (lf 106390194929471084095471648) (lf 107764085456946) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 139104127525053)) (node (node (lf 121506572230797) (lf 131956428636256) (lf 121506572230797) (lf 121506572230797)) (node (lf 127556839325832) (lf 8707908112678497615880) (lf 127556839325832) (lf 127556839325832)) (node (lf 108807751456828358694338600) (lf 129757136912476) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3260709))) (node (node (node (lf 1105927) (lf 3441009) (lf 1105927) (lf 1105927)) (node (lf 57727649128487) (lf 1004392886252634124) (lf 57727649128487) (lf 57727649128487)) (node (lf 12470512451469814947858) (lf 1062930883168305172) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 111225898279995991998988336)) (node (node (lf 3154255887) (lf 8855337954478412857360) (lf 3154255887) (lf 3154255887)) (node (lf 133602945163411) (lf 990899676537126980) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029675210) (lf 129753513033766) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 70926621122665)) (node (node (lf 450583) (lf 1425454) (lf 450583) (lf 450583)) (node (lf 125907571875973) (lf 738665108900970504) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990891) (lf 134152767569976) (lf 1990891) (lf 1990891)) (lf 2023663)) (node (node (lf 778273) (lf 116561655005256) (lf 778273) (lf 778273)) (node (lf 128656686538890) (lf 747674507178983436) (lf 128656686538890) (lf 128656686538890)) (lf 136905372803241) (lf 3162419))) (node (node (node (lf 1140924423) (lf 3219847) (lf 1140924423) (lf 1140924423)) (node (lf 128104447402149) (lf 1004410478975811604) (lf 128104447402149) (lf 128104447402149)) (node (lf 64327672045651) (lf 8707610890496253411364) (lf 64327672045651) (lf 64327672045651)) (lf 16846332147)) (node (node (lf 1187857) (lf 95667980976156) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 13556768842) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321693) (lf 990895278289027120) (lf 6510321693) (lf 6510321693)) (lf 8389615731)) (node (node (lf 1261038684136964104) (lf 1835104) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 118211393167559) (lf 828737101985349640) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443613413) (lf 1062957271447371844) (lf 16443613413) (lf 16443613413)) (lf 3293443)) (node (node (lf 1826959) (lf 131956025983066) (lf 1826959) (lf 1826959)) (node (lf 7315628113) (lf 7231952416195958210572) (lf 7315628113) (lf 7315628113)) (lf 16846266603) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 1138821) (lf 1138821)) (node (lf 160535408844804) (lf 9298167932724164952142) (lf 160535408844804) (lf 160535408844804)) (node (lf 1071978770998050958) (lf 129751768203276) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1957999)) (node (node (lf 1812045835) (lf 8855193839290336739344) (lf 1812045835) (lf 1812045835)) (node (lf 128654538793098) (lf 1062939679261450276) (lf 128654538793098) (lf 128654538793098)) (node (lf 1098999269653364932) (lf 8560199067492894195748) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 139104933028069)) (node (node (lf 1812111379) (lf 113260972589096) (lf 1812111379) (lf 1812111379)) (node (lf 138001394393267) (lf 14967079004) (lf 138001394393267) (lf 138001394393267)) (node (lf 794719) (lf 134148203872304) (lf 794719) (lf 794719)) (lf 114852675792889672121417788)) (node (node (lf 51129237020685) (lf 136352864600136) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729796874249) (lf 8560181037701221892104) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 8707854105766852788298) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473689))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 819750800968704134) (lf 882780300131205128) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7584096337) (lf 103364025614356) (lf 7584096337) (lf 7584096337)) (lf 8855513644349823500462)) (node (node (lf 1946296333) (lf 7600842263873569800208) (lf 1946296333) (lf 1946296333)) (node (lf 26941189333009) (lf 778288) (lf 26941189333009) (lf 26941189333009)) (node (lf 1108007568553853078) (lf 8560118003799113007142) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16712130803)) (node (node (lf 1946329107) (lf 123156577386536) (lf 1946329107) (lf 1946329107)) (node (lf 516151) (lf 76974940848136) (lf 516151) (lf 516151)) (node (lf 123709958095008) (lf 7453367412465659838520) (lf 123709958095008) (lf 123709958095008)) (lf 1139548160517701820)) (node (node (lf 103914654638221) (lf 138554572243056) (lf 103914654638221) (lf 103914654638221)) (node (lf 7181295691) (lf 7231790286609372577804) (lf 7181295691) (lf 7181295691)) (node (lf 132506789404873) (lf 134156257230956) (lf 132506789404873) (lf 132506789404873)) (lf 3211559))) (node (node (node (lf 4765048839) (lf 3539313) (lf 4765048839) (lf 4765048839)) (node (lf 31339370061861) (lf 909804096918732812) (lf 31339370061861) (lf 31339370061861)) (node (lf 133605092925651) (lf 127553281785876) (lf 133605092925651) (lf 133605092925651)) (lf 132507124990184)) (node (node (lf 5301723143) (lf 8855364976076177129488) (lf 5301723143) (lf 5301723143)) (node (lf 133053390676114) (lf 1099000917779185732) (lf 133053390676114) (lf 133053390676114)) (node (lf 9224371956382669815962) (lf 11409162282) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 13872496543863466164280)) (node (node (lf 12282159251) (lf 116559910174766) (lf 12282159251) (lf 12282159251)) (node (lf 125357748953220) (lf 90169080578056) (lf 125357748953220) (lf 125357748953220)) (node (lf 7852597349) (lf 1062952873400860732) (lf 7852597349) (lf 7852597349)) (lf 8658067577)) (node (node (lf 778263) (lf 116562057658446) (lf 778263) (lf 778263)) (node (lf 6241787979) (lf 93467883945996) (lf 6241787979) (lf 6241787979)) (lf 9150666052579048063144) (lf 3424567))) (node (node (node (lf 4899086345) (lf 3506557) (lf 4899086345) (lf 4899086345)) (node (lf 101716168319113) (lf 9932890132) (lf 101716168319113) (lf 101716168319113)) (node (lf 64327135158293) (lf 90165322580004) (lf 64327135158293) (lf 64327135158293)) (lf 16577880243)) (node (node (lf 44533509398541) (lf 123155772080156) (lf 44533509398541) (lf 44533509398541)) (node (lf 1107986125593821334) (lf 1062960569982378058) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709890978005) (lf 13153894448) (lf 123709890978005) (lf 123709890978005)) (lf 8255135803)) (node (node (lf 6107144219) (lf 109963377180726) (lf 6107144219) (lf 6107144219)) (node (lf 127008023109831) (lf 9127198728) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443547813) (lf 127556503011396) (lf 16443547813) (lf 16443547813)) (lf 3457287)) (node (node (lf 2214830097) (lf 8265069196502723313736) (lf 2214830097) (lf 2214830097)) (node (lf 6241689613) (lf 7453367388276404027404) (lf 6241689613) (lf 6241689613)) (lf 16040943787) (lf 3342663)))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 125355601207428) (lf 8855446078252865290324) (lf 125355601207428) (lf 125355601207428)) (node (lf 6510223439) (lf 9003056020057410568204) (lf 6510223439) (lf 6510223439)) (lf 7584210991)) (node (node (lf 9597722763) (lf 1179664) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349415) (lf 14966636582) (lf 26941189349415) (lf 26941189349415)) (node (lf 1098999269653250196) (lf 1098968476817162276) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 9298276040563618513108)) (node (node (lf 5570453523) (lf 123156577386536) (lf 5570453523) (lf 5570453523)) (node (lf 138001260109995) (lf 15839518828) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 15838576688) (lf 1843423) (lf 1843423)) (lf 139105067245789)) (node (node (lf 85837127663781805736280084) (lf 136353267253326) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 128106595147973) (lf 1044909887320621064) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731273269289) (lf 15838576720) (lf 57731273269289) (lf 57731273269289)) (lf 3473693))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981531652230) (lf 1004418174752014344) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 53331750363153) (lf 8707745989688981749780) (lf 53331750363153) (lf 53331750363153)) (lf 62129722695729)) (node (node (lf 702640716170477700) (lf 116557896908816) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1369121227842846736) (lf 129749620613168) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 67626072629275) (lf 8707745999584586399782) (lf 67626072629275) (lf 67626072629275)) (lf 16577880279)) (node (node (lf 117108525670547) (lf 7379535391378320605224) (lf 117108525670547) (lf 117108525670547)) (node (lf 1540280) (lf 6272559592575707807752) (lf 1540280) (lf 1540280)) (node (lf 876647) (lf 111063023042616) (lf 876647) (lf 876647)) (lf 1056879)) (node (node (lf 121508719730837) (lf 119858445107246) (lf 121508719730837) (lf 121508719730837)) (node (lf 50033081278475) (lf 8559955859918876213260) (lf 50033081278475) (lf 50033081278475)) (lf 128108608430249) (lf 3195179))) (node (node (node (lf 11208302727) (lf 3342709) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999397) (lf 14966423564) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605361377491) (lf 9003074038853966594068) (lf 133605361377491) (lf 133605361377491)) (lf 16175169768)) (node (node (lf 11745239183) (lf 8855419019271705673744) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 13288333382) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 97861903990832) (lf 53332555816989) (lf 53332555816989)) (lf 136905775554745)) (node (node (lf 14429905047) (lf 138550143057966) (lf 14429905047) (lf 14429905047)) (node (lf 47834058006599) (lf 6789149491433807593480) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693605) (lf 8707755023276515573828) (lf 7315693605) (lf 7315693605)) (lf 8658034785)) (node (node (lf 1319063) (lf 131955220676686) (lf 1319063) (lf 1319063)) (node (lf 7315480645) (lf 846753699786522636) (lf 7315480645) (lf 7315480645)) (lf 9150666052578913616040) (lf 3350935))) (node (node (node (lf 110510650499207) (lf 3473791) (lf 110510650499207) (lf 110510650499207)) (node (lf 828755251310133384) (lf 1062972117538930708) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 64327135043605) (lf 1062939679261065252) (lf 64327135043605) (lf 64327135043605)) (lf 9224480056519836713138)) (node (node (lf 82209907429028706310520840) (lf 116558702215196) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 8120639529) (lf 1826896) (lf 8120639529) (lf 8120639529)) (node (lf 121510733455517) (lf 1098986069003108400) (lf 121510733455517) (lf 121510733455517)) (lf 16980598971)) (node (node (lf 12550643867) (lf 123157516910646) (lf 12550643867) (lf 12550643867)) (node (lf 1035945575462789254) (lf 97865662087176) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7047274535) (lf 8707908145663846449220) (lf 7047274535) (lf 7047274535)) (lf 3326217)) (node (node (lf 6509830161) (lf 8265096218100487585864) (lf 6509830161) (lf 6509830161)) (node (lf 12249124504285802430476) (lf 8560172032700990390284) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 1941613) (lf 3391821)))) (node (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 56628540203047) (lf 9150593986731289870426) (lf 56628540203047) (lf 56628540203047)) (node (lf 62127843434569) (lf 882786895388868628) (lf 62127843434569) (lf 62127843434569)) (lf 16175194343)) (node (node (lf 11476787339) (lf 113259361976336) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 14966669354) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248573974) (lf 8707908128071660404772) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1135041812513980628)) (node (node (lf 14161191059) (lf 6715398561528040243240) (lf 14161191059) (lf 14161191059)) (node (lf 1126002723126591642) (lf 1062970465587028060) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843297) (lf 1098999263142838320) (lf 1843297) (lf 1843297)) (lf 139105067049149)) (node (node (lf 86322065875085) (lf 136353804124246) (lf 86322065875085) (lf 86322065875085)) (node (lf 127556839325892) (lf 127552476479496) (lf 127556839325892) (lf 127556839325892)) (node (lf 66528037642281) (lf 1062977062656868432) (lf 66528037642281) (lf 66528037642281)) (lf 3522847))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 1099000913752653832) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728595) (lf 8707773011286746021908) (lf 1728595) (lf 1728595)) (lf 62129454063665)) (node (node (lf 85771571798148) (lf 138548129792016) (lf 85771571798148) (lf 85771571798148)) (node (lf 1466419) (lf 909834883244310596) (lf 1466419) (lf 1466419)) (node (lf 138003542139083) (lf 1044926379995037734) (lf 138003542139083) (lf 138003542139083)) (lf 16577650871)) (node (node (lf 116558702747794) (lf 8265069178910537269288) (lf 116558702747794) (lf 116558702747794)) (node (lf 1613893) (lf 81372987424776) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 115461069619256) (lf 1925349) (lf 1925349)) (lf 115457138689183988937637950)) (node (node (lf 8117414155484147122316) (lf 8265105211006091182126) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 120410416439435) (lf 7231862344203410636812) (lf 120410416439435) (lf 120410416439435)) (lf 136904835899593) (lf 3178801))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128457) (lf 1062926485121916940) (lf 57727649128457) (lf 57727649128457)) (node (lf 1089990970819895442) (lf 7453232293481722200100) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 8255332435)) (node (node (lf 11745222791) (lf 9298167898639304491024) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 1062958370959122502) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321749) (lf 1044936275599491120) (lf 6510321749) (lf 6510321749)) (lf 1121531563521933496)) (node (node (lf 3825377289) (lf 1687630) (lf 3825377289) (lf 3825377289)) (node (lf 12027736550504854519879) (lf 8707610875103090622472) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 15906709733) (lf 8707773037675025088580) (lf 15906709733) (lf 15906709733)) (lf 3195139)) (node (node (lf 1269903) (lf 138552693194836) (lf 1269903) (lf 1269903)) (node (lf 7315480589) (lf 9395634188) (lf 7315480589) (lf 7315480589)) (lf 7315742763) (lf 3260741))) (node (node (node (lf 110512261111941) (lf 92368640737296) (lf 110512261111941) (lf 110512261111941)) (node (lf 1044936279962468488) (lf 909817291058266148) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121510330785941) (lf 8560118002699601379364) (lf 121510330785941) (lf 121510330785941)) (lf 68727597867093)) (node (node (lf 79724190736521) (lf 7896107269240841109532) (lf 79724190736521) (lf 79724190736521)) (node (lf 136351858475176) (lf 14093639762) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103322218653) (lf 111056043720752) (lf 139103322218653) (lf 139103322218653)) (lf 16846250171)) (node (node (lf 12550627467) (lf 131953878499386) (lf 12550627467) (lf 12550627467)) (node (lf 57729259987013) (lf 103363220307976) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 1098987168514834502) (lf 16577798375) (lf 16577798375)) (lf 3457297)) (node (node (lf 1319057) (lf 9150548940839411433544) (lf 1319057) (lf 1319057)) (node (lf 100949364644900102929465358) (lf 8117477196528920117260) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104396091627) (lf 3490127))))) (node (node (node (node (node (lf 155655) (lf 3195219) (lf 155655) (lf 155655)) (node (lf 160535408869413) (lf 9150666034429723279432) (lf 160535408869413) (lf 160535408869413)) (node (lf 131405532684431) (lf 1044912086343876620) (lf 131405532684431) (lf 131405532684431)) (lf 138554573168874)) (node (node (lf 900812294115631238) (lf 7600815242275805528080) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 129205167055019) (lf 990882084351082532) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510330671253) (lf 107763145932836) (lf 121510330671253) (lf 121510330671253)) (lf 139104933028083)) (node (node (lf 87970662170760) (lf 1376296) (lf 87970662170760) (lf 87970662170760)) (node (lf 94905178124558541550600218) (lf 1062972121699680338) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135028616763703452) (lf 120952453726256) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 68727329366077)) (node (node (lf 33537051025421) (lf 119860189937736) (lf 33537051025421) (lf 33537051025421)) (node (lf 57729796874309) (lf 8707745983091911983112) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 1062960569982255178) (lf 16577781959) (lf 16577781959)) (lf 3326229))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 96218610196615) (lf 738665112055087112) (lf 96218610196615) (lf 96218610196615)) (node (lf 6510223433) (lf 1098959680723877908) (lf 6510223433) (lf 6510223433)) (lf 16040911055)) (node (node (lf 1155085) (lf 136349106503696) (lf 1155085) (lf 1155085)) (node (lf 130853629149350) (lf 122609103093808) (lf 130853629149350) (lf 130853629149350)) (node (lf 1108007568553951430) (lf 1044926379994775590) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8121147447)) (node (node (lf 14161436819) (lf 113260972589096) (lf 14161436819) (lf 14161436819)) (node (lf 16980091037) (lf 630578717843881992) (lf 16980091037) (lf 16980091037)) (node (lf 12987084341976450596896) (lf 11946033202) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 1139548161054703836)) (node (node (lf 88521223348365) (lf 136354475212896) (lf 88521223348365) (lf 88521223348365)) (node (lf 127556839309448) (lf 9003056017858387312648) (lf 127556839309448) (lf 127556839309448)) (node (lf 108807751488355205487591464) (lf 134155183489116) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3309861))) (node (node (node (lf 1006706695) (lf 3457393) (lf 1006706695) (lf 1006706695)) (node (lf 31338833174537) (lf 76972189679628) (lf 31338833174537) (lf 31338833174537)) (node (lf 12470512453668838203410) (lf 115458653700116) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 111225898279995991730552880)) (node (node (lf 5301739535) (lf 9150485859658302554128) (lf 5301739535) (lf 5301739535)) (node (lf 102266796662930) (lf 1044942872669577284) (lf 102266796662930) (lf 102266796662930)) (node (lf 8191345281055680184474) (lf 8707908129171172032550) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 66528306077753)) (node (node (lf 712727) (lf 100067235512366) (lf 712727) (lf 712727)) (node (lf 125908377182341) (lf 6789140484234552836104) (lf 125908377182341) (lf 125908377182341)) (node (lf 133056612319460) (lf 8707908139066776682552) (lf 133056612319460) (lf 133056612319460)) (lf 2023647)) (node (node (lf 221207) (lf 123158724870216) (lf 221207) (lf 221207)) (node (lf 128657491845258) (lf 91268860657676) (lf 128657491845258) (lf 128657491845258)) (lf 132506789159081) (lf 3227955))) (node (node (node (lf 22541129293831) (lf 3375485) (lf 22541129293831) (lf 22541129293831)) (node (lf 101716168335497) (lf 909808494965243924) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132995624981) (lf 8707628904894762926116) (lf 51132995624981) (lf 51132995624981)) (lf 16443662547)) (node (node (lf 26939175854093) (lf 1277980) (lf 26939175854093) (lf 26939175854093)) (node (lf 1107986675685277862) (lf 14966931530) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725987057693) (lf 891820483057057840) (lf 68725987057693) (lf 68725987057693)) (lf 8389615723)) (node (node (lf 1269787) (lf 1966192) (lf 1269787) (lf 1269787)) (node (lf 127007486189767) (lf 882780298319101960) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676933) (lf 1098986069003206724) (lf 15906676933) (lf 15906676933)) (lf 3318163)) (node (node (lf 999887088542466190) (lf 131956428636256) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 6241787917) (lf 7453313345080875483148) (lf 6241787917) (lf 6241787917)) (lf 15906726091) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 125905424130181) (lf 9150666037728258162766) (lf 125905424130181) (lf 125905424130181)) (node (lf 1071978770998018190) (lf 134149814779916) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 7584211051)) (node (node (lf 2885787659) (lf 9150341744470226436112) (lf 2885787659) (lf 2885787659)) (node (lf 128655344099466) (lf 122606686961702) (lf 128655344099466) (lf 128655344099466)) (node (lf 990909030104334484) (lf 11006509092) (lf 990909030104334484) (lf 990909030104334484)) (lf 139104933028053)) (node (node (lf 3422724115) (lf 116559507521576) (lf 3422724115) (lf 3422724115)) (node (lf 103916399583387) (lf 15570108511) (lf 103916399583387) (lf 103916399583387)) (node (lf 778331) (lf 14093533232) (lf 778331) (lf 778331)) (lf 114852565098911132447113276)) (node (node (lf 51131384569877) (lf 116562057658446) (lf 51131384569877) (lf 51131384569877)) (node (lf 12101532530700077023300) (lf 8707754990291166740488) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1908841) (lf 14093533264) (lf 1908841) (lf 1908841)) (lf 3490073))) (node (node (node (lf 9463472261) (lf 3228003) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531660455) (lf 1004410478170505224) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 6510223377) (lf 7453367392674450538516) (lf 6510223377) (lf 6510223377)) (lf 1974385)) (node (node (lf 86321394720907) (lf 8264925050528321617936) (lf 86321394720907) (lf 86321394720907)) (node (lf 62125695688745) (lf 1826864) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798001593970114710) (lf 882796791798988838) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712130791)) (node (node (lf 5704425491) (lf 131952670539816) (lf 5704425491) (lf 5704425491)) (node (lf 516143) (lf 8559919828922833928200) (lf 516143) (lf 516143)) (node (lf 15101313184) (lf 882806687403638840) (lf 15101313184) (lf 15101313184)) (lf 1139544861982818492)) (node (node (lf 121506840682637) (lf 138555109113976) (lf 121506840682637) (lf 121506840682637)) (node (lf 5302214667) (lf 7453151215494289850380) (lf 5302214667) (lf 5302214667)) (node (lf 132506789404841) (lf 9003074078436385194076) (lf 132506789404841) (lf 132506789404841)) (lf 3227943))) (node (node (node (lf 79187223900077411688054791) (lf 3178869) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 26940786647049) (lf 945832893937762316) (lf 26940786647049) (lf 26940786647049)) (node (lf 118211795902611) (lf 129752305074196) (lf 118211795902611) (lf 118211795902611)) (lf 132507124990184)) (node (node (lf 5301985295) (lf 9150512881256066826256) (lf 5301985295) (lf 5301985295)) (node (lf 1089973376620322962) (lf 909835982755938374) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1810525) (lf 1044928579018293290) (lf 1810525) (lf 1810525)) (lf 13872528070710259417144)) (node (node (lf 14429642899) (lf 123156980039726) (lf 14429642899) (lf 14429642899)) (node (lf 1026937276696404100) (lf 8560027915313891016712) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7047258181) (lf 891820483728162884) (lf 7047258181) (lf 7047258181)) (lf 8658067569)) (node (node (lf 778255) (lf 117661569302606) (lf 778255) (lf 778255)) (node (lf 7315529803) (lf 8560054939110678544396) (lf 7315529803) (lf 7315529803)) (lf 8855486620552901755048) (lf 3522871))) (node (node (node (lf 4899282953) (lf 3359103) (lf 4899282953) (lf 4899282953)) (node (lf 128105521160357) (lf 14966489108) (lf 128105521160357) (lf 128105521160357)) (node (lf 64327672045637) (lf 11006246948) (lf 64327672045637) (lf 64327672045637)) (lf 16846315731)) (node (node (lf 44533509398537) (lf 131951865233436) (lf 44533509398537) (lf 44533509398537)) (node (lf 1515577) (lf 1062972121162809418) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 990899676335603760) (lf 139103322218715) (lf 139103322218715)) (lf 16980599027)) (node (node (lf 6107389979) (lf 113261912113206) (lf 6107389979) (lf 6107389979)) (node (lf 1035945575865450695) (lf 990866690986606600) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15369543845) (lf 129755526299716) (lf 15369543845) (lf 15369543845)) (lf 3178761)) (node (node (lf 6509830173) (lf 8855365006862502707272) (lf 6509830173) (lf 6509830173)) (node (lf 7315431437) (lf 882782498147827724) (lf 7315431437) (lf 7315431437)) (lf 16846250187) (lf 3424585)))) (node (node (node (node (lf 80273610948740) (lf 3391835) (lf 80273610948740) (lf 80273610948740)) (node (lf 15302172804) (lf 8855446079352376918102) (lf 15302172804) (lf 15302172804)) (node (lf 7583965263) (lf 738671708118220820) (lf 7583965263) (lf 7583965263)) (lf 7449927727)) (node (node (lf 10403029131) (lf 100065222246416) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 1004423674323501094) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 127554355527716) (lf 1761367) (lf 1761367)) (lf 1135043461982863588)) (node (node (lf 10134659219) (lf 131952670539816) (lf 10134659219) (lf 10134659219)) (node (lf 1126003273486450858) (lf 16375513183) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1827035) (lf 16375513136) (lf 1827035) (lf 1827035)) (lf 139105067245757)) (node (node (lf 85837127663781805736280076) (lf 138552290541646) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 110514274869385) (lf 1062924286098538504) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642341) (lf 16375513168) (lf 66528037642341) (lf 66528037642341)) (lf 3522845))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 1384489) (lf 9127583752) (lf 1384489) (lf 1384489)) (node (lf 62127843385361) (lf 108861583835156) (lf 62127843385361) (lf 62127843385361)) (lf 70926084186161)) (node (node (lf 79174300680324) (lf 119856431841296) (lf 79174300680324) (lf 79174300680324)) (node (lf 1369155862660497448) (lf 14966784056) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 104576584825608357357895706) (lf 891803991053746214) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16577880247)) (node (node (lf 117108525670533) (lf 7600959370658021179432) (lf 117108525670533) (lf 117108525670533)) (node (lf 12617973920) (lf 6567707497755597504520) (lf 12617973920) (lf 12617973920)) (node (lf 942183) (lf 12348686392) (lf 942183) (lf 942183)) (lf 1007735)) (node (node (lf 121508719730829) (lf 123156980039726) (lf 121508719730829) (lf 121508719730829)) (node (lf 58829979607051) (lf 8707529812508821061644) (lf 58829979607051) (lf 58829979607051)) (lf 136905372803301) (lf 3244331))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 990868890211549196) (lf 57727112224777) (lf 57727112224777)) (node (lf 1089990970954121427) (lf 747687701318516772) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 1990771)) (node (node (lf 13892722831) (lf 9298140877041540218896) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 14966898758) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398294557) (lf 882806686598234160) (lf 51133398294557) (lf 51133398294557)) (lf 136905775456441)) (node (node (lf 963870385950048390) (lf 1490998) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 56630687948871) (lf 747672310303211528) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564549) (lf 909834882237677636) (lf 7852564549) (lf 7852564549)) (lf 8657969249)) (node (node (lf 1319055) (lf 119860995244116) (lf 1319055) (lf 1319055)) (node (lf 5033730061) (lf 882782497342357516) (lf 5033730061) (lf 5033730061)) (lf 1925227) (lf 3547567))) (node (node (node (lf 110512261111943) (lf 3506559) (lf 110512261111943) (lf 110512261111943)) (node (lf 1044936279962468516) (lf 1099000914557960212) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12544308438262509764628) (lf 8707664933691781955620) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 2007157)) (node (node (lf 82209907429036952849072140) (lf 119857237147676) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639145) (lf 129749620490303) (lf 12416639145) (lf 12416639145)) (node (lf 139103053766813) (lf 108857020432432) (lf 139103053766813) (lf 139103053766813)) (lf 16846315739)) (node (node (lf 14698127515) (lf 136351656640566) (lf 14698127515) (lf 14698127515)) (node (lf 1035945575865442438) (lf 828737103596027912) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7449927719) (lf 13288210502) (lf 7449927719) (lf 7449927719)) (lf 3375377)) (node (node (lf 10805813393) (lf 8043744296414825070664) (lf 10805813393) (lf 10805813393)) (node (lf 1695823) (lf 8707745985290935238668) (lf 1695823) (lf 1695823)) (lf 7584194661) (lf 3359055)))) (node (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 56628003266567) (lf 1826879) (lf 56628003266567) (lf 56628003266567)) (node (lf 44535523123217) (lf 81369229557780) (lf 44535523123217) (lf 44535523123217)) (lf 16175194319)) (node (node (lf 13624270987) (lf 116557896908816) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 1099000916034355242) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116164807) (lf 828753594659766310) (lf 135804116164807) (lf 135804116164807)) (lf 1135043461982748884)) (node (node (lf 12013723795) (lf 7379481348182792060968) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 1062972122370768988) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450695248) (lf 1062977062656868400) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 139104664527069)) (node (node (lf 103914386186389) (lf 123159932829786) (lf 103914386186389) (lf 103914386186389)) (node (lf 110514207752328) (lf 129751499767816) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129453998121) (lf 1099008059235991632) (lf 62129453998121) (lf 62129453998121)) (lf 3178789))) (node (node (node (lf 13221666949) (lf 3195245) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241189) (lf 666609717040283660) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033618231379) (lf 9932767252) (lf 50033618231379) (lf 50033618231379)) (lf 70926083956785)) (node (node (lf 1171471) (lf 7600959357463881646096) (lf 1171471) (lf 1171471)) (node (lf 1378164161762451474) (lf 1004413780731969604) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 121510733373595) (lf 1062940778772955174) (lf 121510733373595) (lf 121510733373595)) (lf 9150697582724241866934)) (node (node (lf 116558232961156) (lf 8855364989270316662824) (lf 116558232961156) (lf 116558232961156)) (node (lf 11953940565910847266820) (lf 8707529810309797806088) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1990885) (lf 120958627840056) (lf 1990885) (lf 1990885)) (lf 2056439)) (node (node (lf 8117414157133615890572) (lf 123157516910646) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 129207314768011) (lf 7453223273088327909388) (lf 129207314768011) (lf 129207314768011)) (lf 136904835899561) (lf 3211569))) (node (node (node (lf 13355901063) (lf 3473785) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999369) (lf 1062972117002059788) (lf 57728185999369) (lf 57728185999369)) (node (lf 1089990970954113170) (lf 747687703466000420) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 8255332403)) (node (node (lf 13892706439) (lf 9150666003643397701648) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 122609103142986) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057749) (lf 1062950674377408560) (lf 68725987057749) (lf 68725987057749)) (lf 136905708437688)) (node (node (lf 1261025489326342152) (lf 1736788) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 12027664488512367419398) (lf 93467615510536) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16443580645) (lf 13153992772) (lf 16443580645) (lf 16443580645)) (lf 3219847)) (node (node (lf 1826971) (lf 123159664394326) (lf 1826971) (lf 1826971)) (node (lf 6241787973) (lf 990868890009862156) (lf 6241787973) (lf 6241787973)) (lf 8255266859) (lf 3293509))) (node (node (node (lf 110512261177481) (lf 92368640737296) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044936279962452104) (lf 1004413778584485924) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 134704470319301) (lf 103365099356196) (lf 134704470319301) (lf 134704470319301)) (lf 112434676557187077582389332)) (node (node (lf 88520417976457) (lf 8855337961075482624028) (lf 88520417976457) (lf 88520417976457)) (node (lf 1531963) (lf 14966997074) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 13556596784) (lf 139103053717661) (lf 139103053717661)) (lf 16846119099)) (node (node (lf 14698373275) (lf 136351925076026) (lf 14698373275) (lf 14698373275)) (node (lf 40136939708425) (lf 7305793433487435923464) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 127556637229126) (lf 15638257863) (lf 15638257863)) (lf 3522833)) (node (node (lf 15100813457) (lf 8265123239698251857992) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929432590) (lf 8560199054298754662412) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104396091621) (lf 3211601))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3277139) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1315106069458231300) (lf 8265105228598277226574) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 1071978770998051014) (lf 1062926485121794060) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 138554371817700)) (node (node (lf 900812294115631236) (lf 7895963147455695224848) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 129204361715851) (lf 1004423674189283364) (lf 129204361715851) (lf 129204361715851)) (node (lf 134705007206549) (lf 8560172045895129923620) (lf 134705007206549) (lf 134705007206549)) (lf 136905641320661)) (node (node (lf 87970662154376) (lf 100066832859176) (lf 87970662154376) (lf 87970662154376)) (node (lf 103916399648939) (lf 1099000918718709842) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266232471708) (lf 127550328799280) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 114852675792889672658419804)) (node (node (lf 18143888187405) (lf 123158724870216) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120437257) (lf 891787498379329544) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 120959835799626) (lf 16577781927) (lf 16577781927)) (lf 3375385))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 127005338443943) (lf 1004396184519131144) (lf 127005338443943) (lf 127005338443943)) (node (lf 7583965257) (lf 97866467393556) (lf 7583965257) (lf 7583965257)) (lf 16040911023)) (node (node (lf 1946263563) (lf 138548129792016) (lf 1946263563) (lf 1946263563)) (node (lf 130853629149326) (lf 14965932080) (lf 130853629149326) (lf 130853629149326)) (node (lf 999917328870719638) (lf 1062940778772693030) (lf 999917328870719638) (lf 999917328870719638)) (lf 7986798679)) (node (node (lf 7748434236364146507923) (lf 116559507521576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138551150198940) (lf 6789032397843495747592) (lf 138551150198940) (lf 138551150198940)) (node (lf 15101313244) (lf 990889780731052082) (lf 15101313244) (lf 15101313244)) (lf 1139548161054703804)) (node (node (lf 103914654638229) (lf 138553498501216) (lf 103914654638229) (lf 103914654638229)) (node (lf 1663051) (lf 6051198665889813790732) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 129757942218856) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3326245))) (node (node (node (lf 2617319431) (lf 3482023) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999399) (lf 1004410478438940684) (lf 57728185999399) (lf 57728185999399)) (node (lf 12470512453668972421138) (lf 8117513229723985657876) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 111225898279994892218925104)) (node (node (lf 5301723147) (lf 7896134284241535614992) (lf 5301723147) (lf 5301723147)) (node (lf 133053390700723) (lf 1062957271447494724) (lf 133053390700723) (lf 133053390700723)) (node (lf 9224371956933029675162) (lf 101166478721066) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 13872528070710259515496)) (node (node (lf 5838659591) (lf 102266258800686) (lf 5838659591) (lf 5838659591)) (node (lf 125358554284229) (lf 7305649318299359805448) (lf 125358554284229) (lf 125358554284229)) (node (lf 1876069) (lf 12617121852) (lf 1876069) (lf 1876069)) (lf 1958111)) (node (node (lf 221199) (lf 131954818023496) (lf 221199) (lf 221199)) (node (lf 1053962173398212746) (lf 8560036924712169029644) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 136904835670185) (lf 3326259))) (node (node (node (lf 1140924421) (lf 3391869) (lf 1140924421) (lf 1140924421)) (node (lf 128105521160359) (lf 1004413777510744084) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327135158341) (lf 828752495148138532) (lf 64327135158341) (lf 64327135158341)) (lf 16443662515)) (node (node (lf 26939175837705) (lf 109961632350236) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107986675685277846) (lf 1004423676739420234) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8389369941) (lf 909834881834975280) (lf 8389369941) (lf 8389369941)) (lf 8389615707)) (node (node (lf 1946378251) (lf 2031736) (lf 1946378251) (lf 1946378251)) (node (lf 113812943986823) (lf 74772159791112) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906676901) (lf 115461874925636) (lf 15906676901) (lf 15906676901)) (lf 3326211)) (node (node (lf 1318945) (lf 138553498501216) (lf 1318945) (lf 1318945)) (node (lf 7315529741) (lf 828739302619283468) (lf 7315529741) (lf 7315529741)) (lf 15906726059) (lf 3260743)))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1138823) (lf 1138823)) (node (lf 11275640964) (lf 8265105231896812109908) (lf 11275640964) (lf 11275640964)) (node (lf 8781650092016033906830) (lf 8707854071681992327180) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7584211047)) (node (node (lf 5033271307) (lf 9297915697060171284496) (lf 5033271307) (lf 5033271307)) (node (lf 1053944579064422538) (lf 1004410480183771174) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1098999269653364884) (lf 1044925280483409956) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 136905641205973)) (node (node (lf 5570207763) (lf 117659019165736) (lf 5570207763) (lf 5570207763)) (node (lf 138001394393259) (lf 15571083368) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 14764703792) (lf 778327) (lf 778327)) (lf 114852675792886373586534460)) (node (node (lf 51131384569869) (lf 117661569302606) (lf 51131384569869) (lf 51131384569869)) (node (lf 12101532530700077023240) (lf 111059801817096) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 66527500755017) (lf 14764703824) (lf 66527500755017) (lf 66527500755017)) (lf 3375389))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583082487942) (lf 909801897895477256) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7583965201) (lf 882786896194338836) (lf 7583965201) (lf 7583965201)) (lf 62129856913457)) (node (node (lf 86321394720901) (lf 100065222246416) (lf 86321394720901) (lf 86321394720901)) (node (lf 62125695688721) (lf 120952655151152) (lf 62125695688721) (lf 62125695688721)) (node (lf 1794139) (lf 107763280150566) (lf 1794139) (lf 1794139)) (lf 16712130775)) (node (node (lf 5704491029) (lf 138549740404776) (lf 5704491029) (lf 5704491029)) (node (lf 12685090977) (lf 8707493781512778776584) (lf 12685090977) (lf 12685090977)) (node (lf 843877) (lf 107764488110136) (lf 843877) (lf 843877)) (lf 1056891)) (node (node (lf 103914386137229) (lf 113261375242286) (lf 103914386137229) (lf 103914386137229)) (node (lf 7181393995) (lf 666609716033650700) (lf 7181393995) (lf 7181393995)) (lf 136904835915977) (lf 3309863))) (node (node (node (lf 9597689991) (lf 3277173) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128485) (lf 1004418175020449804) (lf 57727649128485) (lf 57727649128485)) (node (lf 133605361361107) (lf 134150351650836) (lf 133605361361107) (lf 133605361361107)) (lf 16175186156)) (node (node (lf 9731956875) (lf 8265105194513416765456) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 1004413780866187334) (lf 1499191) (lf 1499191)) (node (lf 6510321755) (lf 1062942977796210730) (lf 6510321755) (lf 6510321755)) (lf 13872528070710125199416)) (node (node (lf 12282159239) (lf 131953073193006) (lf 12282159239) (lf 12282159239)) (node (lf 125358554259588) (lf 8707601867903835865096) (lf 125358554259588) (lf 125358554259588)) (node (lf 7047258149) (lf 108864805060676) (lf 7047258149) (lf 7047258149)) (lf 8658067553)) (node (node (lf 86441664369572614215221262) (lf 119860592590926) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5436432397) (lf 8707628891700623392780) (lf 5436432397) (lf 5436432397)) (lf 9150634525732254580904) (lf 3359035))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447385737) (lf 1004423673115541524) (lf 128104447385737) (lf 128104447385737)) (node (lf 51132995510293) (lf 990882084149395492) (lf 51132995510293) (lf 51132995510293)) (lf 16846315699)) (node (node (lf 82208726765350394861289480) (lf 136349911810076) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825655849) (lf 1099000918181838922) (lf 3825655849) (lf 3825655849)) (node (lf 123709890977949) (lf 1044942872669356080) (lf 123709890977949) (lf 123709890977949)) (lf 16980599019)) (node (node (lf 10537361555) (lf 116560447045686) (lf 10537361555) (lf 10537361555)) (node (lf 963883583378350214) (lf 1044909887320358920) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 9003074085041038983332) (lf 134153572876356) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211529)) (node (node (lf 270353) (lf 9150512912042392404040) (lf 270353) (lf 270353)) (node (lf 7315628045) (lf 107761535320076) (lf 7315628045) (lf 7315628045)) (lf 16846250155) (lf 3457353)))) (node (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 9298167937122211463254) (lf 1368103) (lf 1368103)) (node (lf 5436465169) (lf 8707601874500905631764) (lf 5436465169) (lf 5436465169)) (lf 7449731119)) (node (node (lf 11476770955) (lf 102264245534736) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 1004410480452206634) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 47834326425623) (lf 129753378816036) (lf 47834326425623) (lf 47834326425623)) (lf 1135043461982863572)) (node (node (lf 10403094675) (lf 136350717116456) (lf 10403094675) (lf 10403094675)) (node (lf 1126003273486450842) (lf 16376389748) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1827031) (lf 1044956066809086000) (lf 1827031) (lf 1827031)) (lf 139105067180253)) (node (node (lf 85837127663780156267462668) (lf 119860995244116) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 128106595147913) (lf 1098953083654373384) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129454227497) (lf 1062970465587003472) (lf 62129454227497) (lf 62129454227497)) (lf 3359007))) (node (node (node (lf 11074117765) (lf 3228009) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 14966390792) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192721) (lf 8707754996888236507156) (lf 62128917192721) (lf 62128917192721)) (lf 62129722499121)) (node (node (lf 85771571798154) (lf 123154966773776) (lf 85771571798154) (lf 85771571798154)) (node (lf 11216124826914795094032) (lf 12617244732) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510733439179) (lf 8560199068592405823526) (lf 121510733439179) (lf 121510733439179)) (lf 16577781975)) (node (node (lf 85771907383428) (lf 8043681228427855724584) (lf 85771907383428) (lf 85771907383428)) (node (lf 1540256) (lf 7305577260705321746440) (lf 1540256) (lf 1540256)) (node (lf 1594336947366314084) (lf 1044936275599687736) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 1007727)) (node (node (lf 6936696433977169445004) (lf 131953073193006) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175328519692063694858) (lf 6125057699778824273932) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 132506789388489) (lf 3309867))) (node (node (node (lf 11208351879) (lf 3375481) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061833) (lf 1004423672578670604) (lf 31339370061833) (lf 31339370061833)) (node (lf 981902380739747986) (lf 6789149506826970382372) (lf 981902380739747986) (lf 981902380739747986)) (lf 7852679251)) (node (node (lf 11745222795) (lf 8855446040869469945872) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 990900776048754758) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369947) (lf 101160438923312) (lf 8389369947) (lf 8389369947)) (lf 136905641238713)) (node (node (lf 3825393685) (lf 1523770) (lf 3825393685) (lf 3825393685)) (node (lf 47834057990151) (lf 91268592222216) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564517) (lf 111063828348996) (lf 7852564517) (lf 7852564517)) (lf 3162371)) (node (node (lf 1826977) (lf 123159530176596) (lf 1826977) (lf 1826977)) (node (lf 7315628107) (lf 909804095509233676) (lf 7315628107) (lf 7315628107)) (lf 8255283307) (lf 3178821))) (node (node (node (lf 92918464454789) (lf 6198808649475800924176) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044928033423917192) (lf 1004410480049553444) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510330785989) (lf 828752496758816804) (lf 121510330785989) (lf 121510330785989)) (lf 68727597867123)) (node (node (lf 82209907429036952849072136) (lf 123155772080156) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622839) (lf 129749620613200) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218709) (lf 13288128560) (lf 139103322218709) (lf 139103322218709)) (lf 16846315707)) (node (node (lf 12550627475) (lf 138550679928886) (lf 12550627475) (lf 12550627475)) (node (lf 1646665) (lf 101164197019656) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1044943972181082182) (lf 6912794663) (lf 6912794663)) (lf 3408145)) (node (node (lf 1319069) (lf 8265105225299742343240) (lf 1319069) (lf 1319069)) (node (lf 44535523139655) (lf 909804095912099852) (lf 44535523139655) (lf 44535523139655)) (lf 8389533805) (lf 3408207)))) (node (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794660253702) (lf 666607515869544456) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 62128917192783) (lf 9932505108) (lf 62128917192783) (lf 62128917192783)) (lf 16175194287)) (node (node (lf 11476885643) (lf 117657408552976) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971407) (lf 122608700391472) (lf 131403384971407) (lf 131403384971407)) (node (lf 118211661586583) (lf 882796790993518630) (lf 118211661586583) (lf 118211661586583)) (lf 2023543)) (node (node (lf 14161207443) (lf 8264925063722461151272) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860061) (lf 1062977062656868447) (lf 68723570860061) (lf 68723570860061)) (node (lf 12986944728738600452128) (lf 1099008059235991600) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 139104664527037)) (node (node (lf 121506572230805) (lf 136354072559706) (lf 121506572230805) (lf 121506572230805)) (node (lf 1044945627757707400) (lf 134149546344456) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66527500509225) (lf 120960372670546) (lf 66527500509225) (lf 66527500509225)) (lf 3195173))) (node (node (node (lf 13221798021) (lf 3244397) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061863) (lf 1004384090159480844) (lf 31339370061863) (lf 31339370061863)) (node (lf 50033618214931) (lf 990873288056635412) (lf 50033618214931) (lf 50033618214931)) (lf 111225898279995991999184976)) (node (node (lf 1140973579) (lf 8043681215233716191248) (lf 1140973579) (lf 1140973579)) (node (lf 1378164162030886930) (lf 13154115652) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 138003407855819) (lf 120957419880486) (lf 138003407855819) (lf 138003407855819)) (lf 2039929)) (node (node (lf 116558702747780) (lf 8265105207707556298792) (lf 116558702747780) (lf 116558702747780)) (node (lf 125908377215173) (lf 6125057697579801018376) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 127555697705016) (lf 1925351) (lf 1925351)) (lf 2056431)) (node (node (lf 270363) (lf 138550679928886) (lf 270363) (lf 270363)) (node (lf 128657491869899) (lf 738667310071709708) (lf 128657491869899) (lf 128657491869899)) (lf 128108474212521) (lf 3244337))) (node (node (node (lf 13356032135) (lf 3506553) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335525) (lf 1099000914021089292) (lf 101716168335525) (lf 101716168335525)) (node (lf 1744981) (lf 91270471270436) (lf 1744981) (lf 1744981)) (lf 7718199347)) (node (node (lf 13892968591) (lf 92369446043676) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 945866978798223434) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555767837) (lf 103359462211632) (lf 53332555767837) (lf 53332555767837)) (lf 136905708339384)) (node (node (lf 1261038684136980500) (lf 1753174) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 12027736546106405347334) (lf 8560054936911655288840) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15638241477) (lf 990899676335702084) (lf 15638241477) (lf 15638241477)) (lf 3252619)) (node (node (lf 1237135) (lf 131955757547606) (lf 1237135) (lf 1237135)) (node (lf 7315529797) (lf 1044912086343614476) (lf 7315529797) (lf 7315529797)) (lf 7181262891) (lf 3342661))) (node (node (node (lf 756683911430455428) (lf 6715371526736136437776) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1400875) (lf 945846088077295652) (lf 1400875) (lf 1400875)) (node (lf 117112149942421) (lf 8707709969688055742500) (lf 117112149942421) (lf 117112149942421)) (lf 13724918087124272316500)) (node (node (lf 720655664502898824) (lf 8265105201110486532124) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33539064487979) (lf 990907373118521426) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520916) (lf 1044946171204288560) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 9298289549712696230074)) (node (node (lf 8043618171440365453450) (lf 113263120072776) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729796874311) (lf 882780299124572168) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 13556645962) (lf 15638257831) (lf 15638257831)) (lf 3178773)) (node (node (lf 1843361) (lf 8855419050058031251528) (lf 1843361) (lf 1843361)) (node (lf 131405532717255) (lf 8707773006888699510796) (lf 131405532717255) (lf 131405532717255)) (lf 1135039063399416036) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p25334 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e743d187590ec220a43c088078bb214da34ece331a8600040018c79033634bc01980150f6238dc34e47818f0234ca3d8c6570cb234ec0928d208d3b000c63c829b1852009c7198d430002151c104879d0eb220a43d887a30ec2066c6978033002a15946a08539156a1a7466385db100e34cc0488537050215c41488d3104660e541b98349089a385a403c5470a761e0640383c48d3b000c63c829b1852009c2a382090f3e1d743de819b1a5e00cc34e8e331a8600040018c79033634bc2b28d4117d20a6c61480270a8e08243d187610f021e7c3ae87bd0f3a1d643e18033002a336431981090a760a3414582fd05220afc15b8d21024a34ec0558e1a8d3b15946a0853b016a0a2c66c80e3052218cc15b429b800238cc6a1800318f2066c6978033002a04242b28d410a8e14ec55a81191a42196441982050f3a1e7c3ac875d0f861ef415f82fd1a52331c147869d19520a6c6ee8deb17d203f40d280b28d3b14ec7198d430002000c63c819b1a5e00cc00a81191a42042432c85470aca350441982050f3a1d643e182bf05fa34a4663828f0522046c69d869d0f52117c2b9821f009620f26eec29119b218cc15b80eb1a6934a60018c791c66350c000819b1a5e00cc00a81191a42196408485470aca350441982050f3a1d6408d8d3b0d3a20a422f85db0a6e15c441ecd31072a0d22419c0031c6e31e234ec79d0f461d643b08803109e11143408e3f095e1c043818d291a7a12140d98504833738cc6a1853b03361e743ac88030d3a00b40178be918520f541f584731a6634f470983c48d3b066c3d287650fba000c63c802b000238cc6a18547002a009461484731c4a0cf2166c3d51a65009608487a50eca1f743ce8759100638cc6a185470232046c6908d3b0cb2119c221833d092a00920cdc0031c7231e2012c53906ee0dec1b98d308007159c6a0856d1c61000600480111c82000c6a080011a52066c2b68d2f004a00a45f48c29035e02c434e820e833739040018d41000234a429d8ab518f2008c5f4819b198e392c146419b9c8231e40298ca9047a000c6a080551a6215c40218cd905261ecc6ee40038ace159463c802b1a5d00060298ca90002090c66c40018a8e38cc6a1804300a632a402a8d310ae20044720819b198e0b3463c856d1a5e0dec000875910663882000c5db000214f400142cd8bb600047198d430a8e14f411e82050f3a1d64001c7a90f621f0c110828300060b3c17e82cd1a41066e72080531952151c0cd8c79047a00ac69785651a8238ec102419b9c82014c65480551a62014402780091c66350c29d8ab50ada159c6978d4106f600940148be918520a2c148883d0162066c0d281e4907b038c66c82431079392e028804f0012392c721c30d03c9390672080531952391c6978e4318f2159c728ce2f1a81393e42a883e9c9b0fb45f44e4b8356392607e80b09c87014c65485471c85391e2a3856d18f2390e11e82089c83015469880430022390c6978e411c8b15b463c4e4180860154698879d0eb21ea40298ca90ae208f410f8e41198e0a4c66c4e438f4a1d943ee879d0eb21f842b88e331a86151c29e837b06c20cf424a845f08ce116469d4e4180aa34c42b8805319521e743ac87a9008608f410f82910a760a2a71dc0551a62014c654823d0a8e38ec1bf8d349c7f1c143404e3d8592348271dc79f0eba20d402a8d310ae2388671085a09c67158c7198d409c7300ac2a382071c6f093c66c4e359a6602645f44e338ad238c66978e2f87be34d2403c80708e211ac716cd3d096e34ea403c807109e384c34087031a7938ae1c28d3e9c5334ec713c4b708b538961c28d349c47008c1054e218c66336270fc00f0016020270ec6490e91386e235810f026138662ab820a9c2f1aec0a984a89c2b07b40e785210f2e21bc40d4e13895e12dc69d8e118cae383e08784449c1b04c43d18e0b90821e02704c6d10e91381e01c834a9c0b051435181611c071b343c6882510bd380630e864e9bff07540e982a90e860ba26fec61f055137ee19581430d4a0b5436687c910de215a6fcc6f1098d04fe2b08210827704fc006813a810f025c0584085810e00240424df78a2614b26fac57f04ce37ce16e805b046137c66f581369bdf17c405183c29bdb1bec18a483d8c66152438282b70f7a1efc3ae875f107a20dc2fc85330b4137ae08b811503c937a612f820e881718a42054de78a3218a42074de58a32102a3f4c8190fd1378e3ac87e09ba715cc10f40038006374a6f0c7e110c220ca6efc8610f6137760008ddb8bb60a026ecc761100d375e2b8835e9bab1d7441a4dd385fe196415f47e38eba1f8a6e8c56d04291ece3d9821e8f57218c3d54dcf8ad212241a747b38f56218c3d94dcb9b962eec2af8bc09b9b21843d447c58f8a1ed642a87b49b9715842b68bf29b9320843bdc8470ef518260a6815100291816304853b0c09371e0a7814b002937163788175098d370e327855b0ca1370602f82309b7f0c846dec1f7066d36ee08c82c88d3b01c403b80148d2f1a7429e86969a8b18ec31b8d449b73046433382c89b6b36d46db88c3940210b44614db7884a10a420888c89b6b109c6d9c42b082a27aa6d8c05700b60792591c039069d2c865918b21003200745d34b2196462cc40118b209647006c0108027164536be60583eb1b45) (q (ReplayFast.packedGroup 6 0xbc75681369ddf157434a4eed8c3e19423c8c10500ae08ba05ec50b0a4220744348791065205a470a8195017a029407f4eeb83f60ce2774c15f1dcf207c3c4c85b0f113b9611582310b060a9a771c61f054d3b8615180db01a601fa76fc55d0b963b762a086948f97216c3e54edb80ae079276cc61f0c993b5e33f8ed5867a1f744284ed38aca0d3a768c5fb0bfa1512767c05300be0e82150c74905420792766c05f0b120dd2765c0db01ae0052764ce451d7914a627b852899c73084671818917b93116622846b08ce30c2622cc4508e6359a763c55b0b9d1e563a984df1d7a07b441381930faa1e52762c6f30629149628585249d8715fc2e74ec18c3618642a24ebf903e216642d88589d7b142c0f684df0a413aee2bf85ca9d7300bc03f4acb8e7a1c9253aca75160e11a45654eb78be2151275ac03100a601fa759c03f069d3ac608d845a9d5f3a9c7554ead802201fa755c05304613aa628a851708a93a9e2c385830e913a9608d84589d471bcc18b483990721dc640c87709d4315fc1164e9f81860a6274ec5f101460a3274dc1f706613a662b582149d2f0a9474ac6270c461512141c08d05053a461c4837d1af9303e5f4815b17612fee5fd8e9117e20f4c6074e9197f63a441e88bf49d270e242a6833c9d230f5c5fdcbff17f60fa45f54b27964e2d8c0748bd0964f03ac0768b269d1f00ec09b4b7196b62dc41218ba29d1b0f641ea8d709d17024414147dd90321f72741c56d1d051e0e40c87829d1300dc1074e87806e0852742c5630e3e1a523c2c7df0fa61e12741c03f04251bfe29f85410dfd37062c48dc09d03156c2bf8e3c83ff07fc19a4e7f83fe0cda14bc613065a0abc06182969cfb034c0814e7b864a0cda73cc50b0eaa10dc2914e7783f60cda73ac5530bb6023471182811bbe1e72739ce3d0e9139c628c851706e938e60fe8e389cdf1b543a44e6d81220a023e1c8610f8539ae2fb89a69cd300ec109452d8a2607fc2964e6781aa0402732c5450d0a17fa731c12508b90b4e19582d29cc315841094e5f85ae370272ecd5d07d2363a72dcd5d07da300272cc5611caf00dc1094e5581320f02729c17502e20f02725c5170c1200540b781e48f7321bc3dc4e478a16148c0c88e45903a390643487909c7b1bbc376c6ed0a8938ee0fd8e3981a6041205dcc6b194208ec5b340b7816e002c05d4e3781320f0a71acd0907a633ea719c2f706712fde5fb8d6317da35525fbcbf707aa0f4c6034bf79b0a0fb45fb4e318bda0efc37a85449c5b157436b85ca820f07ec0834e2982d612d25f6c3db07a62fb2205c51901be102a712c099078938867108d6307d6301a710c3e907de2fb2709cc031b2e0fb46af4ddd8ab6375e2f28602904720944114d2983f60412690c6eb02da0c0a41fc6fb106b18643a448078a2613e429447e18a2a1bf43a447b1807a0d2a3d4c1ff06711dbe3388125059106f606981fb01fd06ee0dd81d103791da6239810d02611d962a782088ebf15dc02583608ebb08ec3acc2070cef01bc3cf829b90c61dba012c61f0c9d000e01a81368003000469f855f1a5e156c72840018a8e00045bb829b0ed231e412a80251952000c6978d290eb21ea410483890f3e1d743b788351a41000e2b28d4100022ddc0128ca9008e15cc3b48c7904aa38cc14d80031a66350c2a3853d040e1e743ac87a91052088440382cf0cb21ec471e45d983fa37da012c00116ee1da463c82550536151c01285651a82081c3d0875f107e1e743ac8829000634cc2ec858d1c661b846a18cd904fa18cc48b85f90cf619dc4868807067e163c4844505830212bc3808504804b00045bb876918f2095414d8547004a082209cc035035e04da012c00116ee34bc1c48e330536000c6998d430a8e1e943b287dd067a0f541e8845f08e61f845f48d3d1852017c01a81b1004a04e23f0c00116ee1da463c82550536151c69487590fc134a63ce82088fc300045bb8d31009234bc1c4829b000634cc3f08dd707ee34d2690c5730492011c10f806f0b420abc66c47698ace35040008b770ada34bc14d80030d3b0f4c699429b803e00747228d2e800700045bb85470d3a34bc2b6856518f2350412a800317d200e410487a70ed2202c69a863100022ddc1c5853b05360f142578e331a86151c3cf875d106a168429a85710ae634c4654805f002a04241f18d3d096e34ec222846b185206c405c4833901e21bc3c3469d8d3a34f41ee8d348d3b38cc6a18833053600045bb83890d3a1f643ae876f0fae1d644018d21095e12dc7098d3b1852195c22280051a6a0f841ef8be91a8200d40d880b30ace038c63c825500dd348614d853b078920ce239846d08ce30a469e8d3b023620ca34ec5470a760cf423684671c5a0f1214dc00116ee38cc6a18547002602645f480191a4234bc1c4829b067a1a744198d3c853700045bb809917d200642a387dd0eca1e9414d8d410ace31e412a82069a4302645f485650006350234ec3eb07a238d2000c69d1a82159469780011a4234cc04c8be907c234d2690c69d1a821594697883d879234d2419c53d08be119c71447818e4618123b0c24f040d1a7634e83cd1a691a760008d33053702640cdcbe900070f9c69a40019c66350c2a3853b0002000c63c819b1a5e15940198d41002a0a6c61480270f621a7465485731c8e) (ReplayFast.packedGroup 6 0x3f8e3738efc9fc307c40b04fdf8d461b227eec143028a25c26c5c1431fa935665fd88551ab20fb46c541238246047c0f24fdb828a3f52480c4e109c6133c4804fd9889212927ebc75502c53f563a98f5983e23d627e9c009001e02e27c3c0e3016d27be17a87a882e705cc0f248dd81ba18747c348cd82e60c62462c8c5119a281421189ee919b107421a8a0c918b2374466841b11893f4637b86fb1b86151240ac06b10293f3e31480df08193ebe0a48fae9f9b025c7c04fcb80fa04127c0c5e7051522f6209842d084a22f22e9c1eb0e9a02ac7c045d18ba214e42e94fc99b9203d27a4c1f31e9203da7e3c02d01613efe22484a89d1b142c0a28e8d0a4905e67df817905893f162b186949f6318a47d84fbf8ede3efc1634fc38bde0a327b1c1ed08563d8a7e0c2af0c853efe33784c69f7b00bc0404fbb87f61fe63fc88208e1313740f887089f7304641624fb782a612aa77dc2b1122d1c2677a8efb0e113bf63a78efc9f6b0aa4112822905f53ece76582a89f63037c1544faf8d520b4a7d6c81b0a453eae00881369f53076c6f24fa785ea0ce27d2c613042e211a7d1c1db09913c1606f8f049f43018410b858d04f53e7e03980149f3b00e47694f9b805e399400a4f99805e3e5e732807e9f2b3bec77a4f9383b604127c8c03306913e3e1b3840882c707b409781631d7938d671a8ce89f1b14ec2a186989f1715ac1084f899022207a7c3c36708193e1609781909f07031407a4f4b9e960cf27c0c5f70ef93dfe1538f7d83aa37da7bdc1d5066d3de6407881b0a49392e0578e4a9eef05bc0b88014902b050c0b047f7902a1fda0b1cee702c53dd639e872a9ee71acc3a44f718752185e30b83fa8cd719ac3a44f6f807608527b6c5a31ed737543cf4f698eae3d9e3ce820a8efb030c309877c9ecb198434c4f6389ca1d3c291430582d21ba41824f5f8c3e034c3288f5f02093d863f788209ebf09a46fe4f5d83f214ac0da8e7c9e1f3c3c3214f5b83e601ac7acc5251dce05827abc061042e09da7aac2a30552188c1464f538e46149a3bcc1610f121de27a8c169032a3d3e720881d0a3d3d361048f4b8f4e1f7a7a4cdc90a493d1e3dc87749e8b13b429546eb8dd60ea425a4f43819a0ff27a0c6fd09953cfe03e8f309e7b132c26484490a0d3cee1a986a90292126a79cc0d102093cde1e18bf69e4317dc3a684e902d61b9c1d4870b1e4212d279ac5c51bf53cce0fe8f3181aa04123c9c79301e93cbe029822e9e5b0a2c18d4efd9dfa148a795c57f045d3ca62b283469e07187406a86511b863c0c2064f278ace0842792c58906e53c8e37384b49e431f4c435473382fa1bf426446478e8612aa320c6470e66190278fc0d3054d13ee27d8f0c9e3b00c41094f1b81a63b8a78ccced07c22f7278bc09901713c561ef8bd49c8b065472285229e271bc42644f1180623982787cf090a493c360fc852a9e17148c784c82310913c1e3fa87749e0b18a41534f038afa173a780c55f068d1e4e3bd87928fb737643ed4eff87aa320a77ec70b1df7210440e4ef99cf2372407b4e9f849231c2749c03b1cc13a363b3881a9cdb07dc19c4e65809e01440f24e478ec61e5a425c57d0ab6172a3bec0f50c861df44254e298c3a1032710c00f00fd385630e864a9c270d8c2554dfb8c3a19425f6c031041d21d60348b6a90e7187c1524871824a19c4165486f814a041a05ec1ed017921b62b18e6490d3142c70a486783da391a3aec01d0eb914863a9852090c7155c71f486185e237ea42dce211c2514a6289852890ab0f6c746484f803e3a4a41ac6ef1069211e1968e9e904b177c73648198a1a38a240bc0271c311f561e68bec8ed300a43b447618a9e1d82291c50b0a450b5619582d485330cb414c44b58a1a12d21fdc51107f51dae3ea876a8f9b1f543e6477d8faa1df20e7c825039d1fee41287fa8fa7209440b478d904a1e32003c7d3000d1e9e3e987a68ee71f4c3b947c78fa61f1a3b1c8190ec5202640c8808809b211c0264845908e21123fcc8470ff11fbe42387ee9023216c40847ed90b61fb2420c86910cd20564348814901b21a440647f390d21fca3e8c8690fa120ae437882a8ecf21bc3b3481390de204a407c86f101d1fd643787f48f9f21bc3e747c990de1f22418c841109d1ffe42a87fe8fe321543f847bf90aa1efa3fec8630ff91ef643187bc8f3721843cd475790c21d5a401c86110051cee439873a905f21c439d482d90ea1cea415c86d0e7514de4168536905320ac29b479b905214da3ccc8310a6d1e5e4178536839f1e640e7476b8f36073a3b3c797039d01363b5804c800f1d9c00347638ec6001a3adc75b000d1d5e3ab80069def00f4242834e86070ca4181430586520c1224cc50f0931126e287849a87fb14441fe4ef58a16148228ec50b0a39147e285851e9bf314546fc4eb584c23ad272fc5891cbd39e60f98e789d17177c7454e7d83f639f2731c6711cc5388e2a98e22900f07e44034d21865234826e2c4f51b8937a601d8de8881f146420744c38a2a130a204c5190811101e28c8406881b146420644ad8a2e12b2255c517095512a628b84a8894b145c25244a78a2e129a265c5150995131e28a84c6898b145426244c98a2a1322293c5130a4d14ae289852a9de7159c72b4e7b83ee39ea70bc5171c2d373e01e8dce9de3))) (q (ReplayFast.packedGroup 6 0xf041df80130a8611723dac5130a2a13fa3ccc5150a32028c2f883c68ec7199c165473b8e02140a065c5150a320f041df800b0a760d3a063c0c701961d5a373c8590d991a9e2b58e868d43145c28a8e628c2b00ec74c45758a0a148a29bc10f0cae391a290c5130a2e146429088cf0826231a290c42d0a26145c28c8417140d1416784864489bb0e241c18ac115aa0dbc1b680090a720d2a25ac11b08b90c1628b85150609111622f847308d2297c52783438cca3aa2194c1b70a010c1608d84568607159c78e42bd8b4241c403742958ace3dba141c5150a3208762f283be841701541b7418780be3c92053c50b09ba19ec2908ebf0d910136019803f169601341a186570a0a117c00b8557014e2e6460b81870576087410588170f3a1e943d18ddf10061e0c41884451c361a0433f818303161d2c373870b10d621943e987cf208212d210ec65708be00cc0058e230f3a200c22284af078a0f6c5c7420b830e005c05383430aae141422f8b99182e0134019800b16ba0a341838b7a830f029c1a185051732005c2ab845f182e195c01988170f3a1e943d18dcd0f86200c3c18831088a110c70d86810cfe14340a2818703061b9c3a586a316e60afc15e832905e238140b087870f921f3c407876710563fe4182849b052a15d411e81478096087a064c57f210d029e01e8033014d0136019803d009a029e0878b3a809b14141a1804d0cae0d0422f8033007e00f400b8009014e2cc459c8557011e3d9c29f85d510061e6c3ab8443092a0d6459b40a7868614145d890831762155c2ea865708be005c4058799088603241ac80a7102d03261a080090a7e12541b98033171101362a185d50cae0d0422f8033007e00f400b800d001217942f880c9009a2cc45a78b41021e154404685371b51013606482bb002e00f4019845f0be217942ea86570aae0134105810f02221e743d18a21143e2cf45998ddf0f3620c44318e7505061a0433f86150dd21d2c350882f0fa20c0a064c033007a2ec40268113021e2cd2026c45f0aae002400b80330682195c2f285f104161e8c418867f0d021d2c2ea879d0f36200c29f84450886143424a86e706e61d8c5ae86a7011a39d43ab832d0c2a051c064821d06b2013439d476396c22e3404683590ead14de29f85d50f6e1ed440487630a6e110c24a835906e62d1a6d4c28305fa0b2a5cfc57d06e12cde1b98b368a0b14145ccc033007a2cea282c3431762005c5cf85050066062c5cc4c538bce181a282c0170a0a205a626c5e70c0514162ab846b0cae043c2824c378d6e151260bc1891c1a082a606c5e507852ec6019803f169514163ce87a50f46200c3c18831088a386c2828680973f386c70587a3102d0fd62f883c4868b3dac103434380662e7a002c039006600fc01e8017001600242b4856506860d142af895d000a11ac5cf80090016005c002846b181a00240058017000a0fd42358daa87eb00240058017000a11ac6d4846b07ce0fd40838653205e342a1fac0e701d2342a002cc4b167614ec29c8bb1189a0fd4002444789fe141c0ba84ca87eb0f9c61e400598a6305c61d865704aa41241e283c30f3a1e9425783f51bc6200c3b89089186e0dcc24a8c43088e0e2c074800500dd31361ed8c4ca093095482450898ae20e0c024835ea10f0b5c11850858de61c9a83dd07b040d1d6e3d5875aa1071e9c40b4fe58d763f92840c02b04152ca6011801d165141fe10f82b70f5b1efc3d6507d802602e283dc7ab0f3d41e600980b4a0ef155c32c8209057a1f0c3ce50758226197c22250738bca181a838c2af043d1f1e15f87c70f3141be2a18692a0db1d5c3bf506b9b9a087a834c00f0169419e00980b2a0cb1c8c3034e3f88d6195c71f5063871615c402485a100de108c1af483980de20e42d050618c76168282fc5710b411e5e3f48796a0bb14e4743505b8a7e181a82cc53f0bfd415e2a185fea0ab179471b50538bfe41462a18694a09f3d2c104504d858e0b142a080110465412e2f880a3051d412600e8764a08f00241a75045801a0d3a821cdd90fcd3db62a78f6d0ec941061818e8a814f1e743d287570f06029c098503f90121e926dbc7630f4922f645e8db713d6105c460503d8b12017c119503b8b821b6281cc5e51c4940de7a5820a86b715c41ad5035896e3892819c05506e540c62b484831645393e019834a8bf3393c2fc502f8c6622e2816c3f713a540ae33382c6a053159c7435021a0420822813c55d0d310d861c1857100920d82812c11b0279408e10590218cfe407e41887a2a03b00cc1cc834aa03715a480cc033069d405e01890158ad6084a809c05304553f063098fc0a0230ca4374882a8cd719bc335500f8dd21c2a806c1fd0a55402e2f385fea01307642654617819a185a803c7430c994016351814509353eee0f980c51f761492801c17d0dfa131a800c0cf01a200527ffc4cf0752104c6c04ffd83d6206c41087670ef6060c0784ffb83e610cc2924ff98d52052416a4ff783f63fd617c83389fe736fc7aa4ff1863e25ea7f7c1450d4612627f6c25118e12d165a28fed18f6093466d4fed84b609546334b4596c62de41278b449fd7207c4108859108a1b3439c863e8f9b14947f487cd104d39ae73589a29b170bc46c54fe985e2050c35282d49fcf261c4d189730b3221827f2c1530959) (q (ReplayFast.packedGroup 6 0x9cc2b0827a954f025c04982a6954b148c3fc83fc95431d0c39f86731d812a5654a83870702353a54acb8906f22e02548c5e10ab61512547c58106e105463a1851702a212ac546c05903c92a1e2128429084e235a53ec25704ba3fb2539ca7314ef29dc07480ed17b529de59580eb16d529ce6818a6f9722039c6004a5f83ea03440f24a5d94de2974748838314bd29765378a5d16fe0dfc5c14a6f94e63a445378a5e94e729745be4a6f9d220e2c6a64a5f94be3582533c89312b610844b14a5f87160e046a84a5d94ba2e4c1bd8b8694bb0e141bc8b8a94af09bc7884a438cd60b2a51fc51901aa079246cc1ef03e2236226ac43d09aa311a51dc65104ee186c1194a1d8c421512502c73f1bc927ee15780c3086e3f2473c49f9818a108c30883fc93eb025c14649ed8e7e1c924f4c16b032924460f68192832b07b40ca48fd8ea63f7a431c5170a2a2c2c23b88628c2b2bbc3cc8a9c85071d4c0f88f791fdd0986130861514a613fc58583d915ca0a0c1f78b128c2b09848188b0b16662b94194c3cb15e50c1672a8ae484c316341308ad90c2a0c141948ac114a62c4c59983d315c921ae332845c84c321ac56080cb15b218542a68029067a1f646ea8a9311fa2e642d082611506093c55648fd955a18ec57948fb856203da435cad91582032c30a854d00520cf43ec8dd50fbe1dcc3eb8de30052153456c8a3716f6418c579480f90563eb22c9c6670d2916462a785a088cb203c42b43439f3a21aa096c46915f9032e065812d158211cc58b412d825a117c5b0412d819611a456040cb825a117c2b280cb15ca2bcc1e68b12825b04b422f80331da6032c5918ae514a60f6c589412d88be2b6428b85150b220d0c591812d208a115a096c12d146611ac27f8a3a825b04a4590845f01962a0c02482550a9e04b4104879d0eae2b940478a528687117c2328343161611c458b44659616119457e459188be3aca1fcc59f0cfd0d162a7824f068a0fe2130c261202d163e12f8e828a6b14bc29a858f1dae0cf42c88f4c8b1f14bc29a858f0b2640823eed01f04111f4e28985151222244c26988de8e8325844b184d311c91b0e1328eaa8c9737343b644b18a8614f430344978056413a182ca6d052a0ca428a8305148640e46e787d314fa29dc1e88a868903025c14543ab8a2e1464105430594da2c3c18283ab0d7e153c6e78a8f153e093c2d1883b0f4e08121d5c3050d7e29b41948b0f0a2a294c81c83ab049e08f43e98ab10a2a40e454985190a2e3b343258aa1154e0fdc55243ab8056153c104879f1baa168c54887d307a22a52182c497161e153c53683050ac60ca428a84b114a640e4560802b04121e743d287dd067a117c3e986990caa0eac1e8846115c10eae2a78a9515ce0eac3cd430589020c12325c5130a2a14644e784cf13a112c66e78a6c892f0ca4587824f047a294c546851520722c3c4b3859b0a32145c766874715422a9c328902d15490ebe2b28e068757145428c83af0756273a1fcc54f049e418214aca6d03bb0a5481481dd052a06c428985150a0207745678afd03ba0a5425883f9092d12c60d8803709623a1c05c8539001e39c224bc5170a322b5482e836c87f31d140ee84870db2121414a81b1099a2c3c3a38351096218543a08497162e2c4c3258af307f218c43618a0487f32c4c50e8b0f0e8e144c28a85190c962bcc31888fd13da28044ff816b07f221a23a0c3290e8e144c28b85150a3227ec47d89e913ea27dc3a9816b10ce192c4fc461586f62b02258c48507350a561948a5283bb0ca43a0829503ba1c942b58e8714a5077651f8295065212c425a861503ba075c19b41dd8e8e1d040f181dd035e3a1c7448de905520c9c29d853d05ea3a3c6dd80131e59185652b8a5d0e06185452f49a185920c6a258ca3f052a1d1c32684b1161d12d60eb833889633dbc29d853d096a12c458e8ab10c6626aa258c5130a2a14641df89a10962133c73544b195da12c45824a3f852a0ca428a8519147e29cc5378e5507ae299a194c32905062cf45364c17846a3a0a5a3c47906852cf65898b3d065119f6381867c967b2d1c59e4b998ae615c456c4b47819612141f78b0a95730a4c83f47b5802604da3aec0470eb90ca65a38a6d1cc62ae473a8aed182e1d043da872706522e6260bc5130a2a305a73ac3db15c92ae62428ab89cc71f4455c4e23823204da706c0230ec1382e2b68eb29b53044c15f4b3187ee2cc214ac29514d9305e0d98500976315cc0238249043d2e661ea8ac8971b179c1464acf88f60c1255ccac107aa2b9227fc5130a2a120c27f8328956b2c5c3628ab49523145c28c85730ae22a447668ace951f145c28c85730ae22a3c7668ab896f7096c5564ad98a2e14645498ecd15a912d628b851509692a5628b85190ae615c454a8ecd15b12d861a18afc968f2c2c1ec8ae49683199c08c82ca967b0fb45604b398ab2420259bc56b166b00c410a4b338a2a146472a49f98a26145c4fb841f13f10ca6818851303ae077428a8dcf065113fe39084fe9663012c2bb835e949f07c43a98ef514433afc366473b83021cea50fc2f31c09231e29d828c90d71d04289851509fe14040da872690c7115c754853d2089205e28b8519102d20be29c905a902f01541ca836e8fa71c742898515090e13fa3e8c5651ded1ede28b85150a32) (ReplayFast.packedGroup 6 0x34da5bcc93d082625025a9d08f16f2090c5a9508f84b6090465549ed8a7614e473e89ed0205374e0258dd2a11b026405a508b90e20baa843c033010105c60b8817b064d420e3a3874301060bec0088e6518a24072840c02d135541c61358beca0cf2d2c6468387190940be5cf8009205d418e29d85391c764186315905d81aa34a282dc17d06352d3602f822e967f2cfc1218b4ca09f00e405c4fed8e7e1d1c3a18df505413eee7f68b4a9c071a94701881491af035c7dd48cb9196104c46b50458d4a029a382c1db0e0a0a8a0bac17d02ea0c9a628c3090595192e45788b712ce050c3528d8b0eaa07c4292881f0f121f2c42c815f1fd21b3400d864a9883314462050419b2218cc6c947af8c521eba817c0b9020d314631d863718a131066218633188140b63a186dea043002c0078082a03f32541218c5ea03b014c02882ea839f073c4b250178ea63fc60f885249fdf18a47334fed8482317a7f1c2b111253f460768f79882a226a567cacf055a0ac44484d49806a35227b0c1431eb13d364828dab855a250a649c5f711e1073e0e78c929b3b14ec29c8daa9927325c31b8c8c8fd300244d547af951e0db400780db02a23d5418682a28ebf1ebc3f4875e8f5b087c3d682b2959f21ec1578902935702540d080b892ef325c3198c94928b2514157889490bb2264157894890af242415888988fdf3d8429247d783fa14ec29c8e391b391f2636687ef10b91c16186809f1ea91976186828c839f073c4b2420d8ea62e920e7cf4d0ac215ac3a181cf0db60ce477581d31ef21d0c7338d3f12ee3d9a0e7c7d71e9a1c140e78f7904d6083412f832f192626aa0e7cf7905ea0be417689670a8e18d4305889312aa399c0f7862912b603140e7408981120f0a180c5f712d1073e28881430d4a0cac366886110be215c3c687fb039e1f24415815f13f2042c56785d70cba15dc18087c69f9306cc09d4fbb812e0a8a7dacee90a493de61078e8900623de27d6c32305953bee77d88a49ef3241415682b1128606f44494f4d91da1f5e3eb8f4c9ecf259c1788954935726ac0ef80fe8faf1f5c4b24dab9c7636724f6c0d50c551f5e3eb85610ad61d0c36d896700021b146d547d78e0a1f5c13589ed020e1f5c1358f6692a3229415789509ecf18ec4498f5b980e039c5ca4e6792860abc44949ed8e0a1f5c17c89ed0fae0cbc106826b04be324e29d853919263676798862a992714ec79289f5012e0c8405c49ed8fae08346a48b710c7615ac2b689ed192625a44b3867b092625726a4c1af20ce04da64cc28312bd324e2b58d9c96e306d405b47d78ac214e4744820f001200c41978c93045e1f5c5b84c9399263a241078031037a2414158859b1149324e2b5856118fb1d0c36c4b718a7614e43158903055e399c43d47d784b62dc2382c7d71eb61c141994ba5944214924d6c15312ef088c174470592ee1c1243cc2b110f126ae29d85391a9603fc51f80d30c5525de2b5855d19291c1639f8727174a31f44bb89ab0e0a32624bbc73f0e4e2e9463e8d4905da18dc31a82f91cfe0cdc17a81e7192626b44d389771ece14927b8c6a50d993d9e40f86a50dcd35264b286371a92324e3828c9298fb2e9463e4f5d872e01545cf4d499cee3d725d2c73f0e4e35245d2870512d1304e75f8524974b3d9c1358561174a0cdc6de81fb016e23346094d498ac2259431b8d489ecf259419b81fb0bee3d7648c82b1114d3d6e3eb8c971e9b15846d34f2d8c7e1b3442c88429e4b034c1514f119042211431f47d7866623b43eb4c8381a607d40824c7f87be0f9c5dd4b4f99060fb45df4897812e02d23ebc7d7192e08d439f856d0ad6097c135820d169e259431d8cbd112e31fa6a5c1d103b603fa44bc53b172a358c44b8c07020e23360738892912f225c4664c7f8e7e1c9c63f4c91823a0b22466c319119a05ec05c4c7f92d2255c18f8dbd11c92d3e5a78d4a912f025c14580b50522038c63a47d791da225c63f863b0fad31fe44b8c9098eb007c1c4864b808e2ec4325806e98cb00b405a4897912e2d3e31d8964912f225c476c63312c9225e6a5890504b6163444b8bed16e1225e39f856b0e4e2414476889692fb05147ac497b80aa0dc23ebcc7f0e7e2454121825b18c61f5c4bd868b0e4d23b629e853b0e7e25f4476831905ae0484164497d8a7614e4788497b8a7614e45a780531e5e421c14e88ed18ea319417f897b0b3625f23ebc53b0a722d3c029908711da225a3b9c8570d910af602387d70fbe1f646e687731baa0af2788c29d045e003c14548ed8e7e0c5418b829d013e0a2a44bc3371b7a23b415881fb10f2225c18f88a69e130ab44c448ed91da3fc44d54ed78e7e3f42746c1f11d193b4e06d8fb48efb0abc3be4535805614d233ec5510cf9029e3a580a689a313447f14eb388423eea384c74f0e1120560f788148ba710bc2e94e9188663d6a548c579152127ee0f989fa93d3134c4f44e758046081a735c02704111bae0668f7082db05b43754e639eba39fa6f4c75310c12ca60158b2883bb04a40ee4ddb81aa38a26e2c5151b8935460e881db020532d62b885731969311e01c8f16971715b47434b838c6624525becb45049609645a64b7b811a376a5b0c4b707892cf606c8408963b1aec7db4b058af215ec3a44ae78abe4072570c55f1c0d2b3e35282d29563)))) (q (q (ReplayFast.packedGroup 6 0x324e21888f0965b14b483180890ace156c13b821704fa0be417a85f3165a262c04485670ab609f417c90630be60bb417a8277042e2cb4641c8a5134a25d40358c4b82861f5a596c60b086a1d4444c8fe712d610dc3e64435965a22544b9843503de2bda0b0c83302c1301e27b849291e307c44784bcf80263d525e6c14d08b52f266188c3506f6312a5d1c5991b212e1e0e2886696ff2dfc12d824f16912dfe647824d17252dee3a987cd83e21f325afc7550a492d563aa851c965f1d4479643fd83920ff2596c59910c12bde2cc88f095eb16644b34acf8e0a07924a2cc93172923c63aa8f110a49073e292881f10361f2c3fa83fd11e2264a0dfcb9b0c662e72044c1bf0112073c03e9062839f073c4b2482d824207920e7c1cf12b1208e4b38e0512bd18e62188990839f06fc31c82f9039d1f5e3aa84311eb1073e04485d90c7206fc17a81cf0c720bb403087d50862258a3eac7d512ea26940a187551eb11f564b186c19b16255231ec41f1b15073e0e789648c733bac04441cf811206fc0e781070fae18f431c8eea8cef35d41be8d5c8c7b18f420d843120ba264231ec987083e41744bf46398c72099c11a853b0a722564830855f0a8e0a4431488d7190640bc31e8b8716fe2d54015907b028d18f600e82070f3a3734567837d1ae918e629d85390c720a44830463981c614ec29c9061040209dc11a853b0a8e18a4112829d151e35346cd8b951af218d600e90490706012433b4089839e06fc6a98088856b0ad410345dd852632f2044c08912c9176e0a982e8856b1e843df82b481133fbc31a85bf046a14ec2a385390c560a4404485db0c6e18cc2ee829d180a39d43ce8ddf16f633322eec547180a39d43ce8ddf1b9a2dec65d8ccd028e37bc6bb8d83072a1f522edc0890a7614e431582910c6a16fc1bb82350402151c30585db04ea1ea419c829d03ce302c01182070f3a1e843cf8ddf0f7e375415980eb01ca366c69b8af715ea333c31c808d104a0a0429985dd0b461b0441688230ff614941fd89908bb70a442df82350a8e09942ed8023040e1e843df82b301d6151c103879d1b9a0a446cd8cbd1ba635e41ca8dc901ae0a8c6f78bf68bb718f460840898a7614e431582910c6a16fc11a82010a8e09dc14e89450c662cb43ce87a11bbe1efc5af8bcd0bb602224a2c53b0a7218ac14885471dc22e8c10387a10f7e3d6c15948f19fd225b231ac6350abe23c431b8e5a91e318d42de8b2f04e209a43a1833903a60ba43d4853b179223c4314885d12a225145e780eb086222825e7c2f11a7123c63a1833903a60ba44788f671a712f265e48c0711e242543148bcf10ba0a4c21a8890965f151c31a855f165208d41038b2f0f421efc70f80eb084e226270fc53b0a722e547ad8d6311320acc1be82911af218ac1ff8bf6965f2cbc5fa8c07070e03b444c4635846a151c31a8e451e6e39d43ce8ddf1b9a18cc31b8e1f0a763f44314828b199a2dec1498cbb07da014c8438d609fa314ec29c862b12f60a446bb8b7b199a0a740a38cba9e6f18cc31b8c049c8b39146088f37084e366a79bc89901d6366a722c63b1b25372629d8f368c7b18ec6034635846a08042a382770c7a18dc31a8633165a1e743d08ddf0f7e30147228b5f85220a741598b7b01ce2d7a31ec20104ee085c13e82f905ea3f4431d863d11e218a46e448618ea221827e8c20104fa0be47ad8d9b113216644524f6380560822790d06b0f392ff60088080965b081c73a801d165902265bd8825050202245fe4ee1803a008c5974d539aa625924b8c96d12e20d4c4fc4e4584fa09dc17a82f9042e37264a2886112a1354e05b8dbd03ee06d40d0853b0e7e14ac7f78e37099225844b18fff12b523c6478897f084622622fcc5f90f412e8e31d8fd1174535363198b93199a0074103879d1bbe209471b8d829927358c1be8d78974307cc2928b5b9b9203c20a3c577028d251e0e98df691e310d420d889a837f2e140df81fb13d9238e20f8912832f07ec19b80ad0342065a0dfc52d037d18fe05c89ab012e32b479241bf92ca2e140fd8337063a073c482824d0496029415681bf064a0c8c31f88e3129a251c3aa81ed0856138c0b48e448c7f14ec0fd8337064627d41928eeb0a723c9465680951356003401c803502fe239431f869109e2124a0b1c41f02c6263231fc9631fae25720dfc905055a073c1268237049e2e1429c860b037e18fc4718953129a1d342fb8f6308563c4231fc1fb066e3bac29c860b0c5218fc4ce88f112d126760fd83371dd600b405c89ab012e32b477048f18c5214e439f88f10a0605d4656830116b523c629d8e37063a08a447889911e422672478c4e506022e8231fc8eb11e2324c4748755083e138431f884910461472114c175099106fe0fd8337015a06847a6819783f63bac0698cad1fe505ce0cb81bf033105be3a38dc702e607947aa816f04520052659c4cd0a4d064e0e28192995b1cfc3a387431be60a825c2c9651fc62412567ccad0c6e2e146598acf1aa532b66a68cad16fe2b3e0248577043d21e643c88de929f2b3c48a88a30556253a84ec539213214ec29c862b21370dc406d82a2a1332d3402f8629151d425e4e988b90842279284ace1f1b6a18a4145509384b208fc630509192ce0bc4457508f911622146a2c41f111134de6a28d390c66) (q (ReplayFast.packedGroup 6 0xa8c19b83070589269e30f8b84932b1a8c36649518896129248cc44b1c2d229e5be82571689227600482328e1703840f241998d4a0662375c89d05562432208c8a712310e461a9899882a312ac5e684a481e3026c14540898a5a27b404480f11cee07ec30e861f0a7614e437581510bfa0c8c32982890b721e444a68cb90526332a0a8c6eb0722022430e81510e16280c2088a0a8e17109420989f082a30e4437589c901e207ec0448e770722187430f85390e16156c2b281510fef36446ae837b1ae91c2e29c86530b7215843c88c8d197208dc48c46eb81e20e44044861d0c3e16dc38585670bfa0344375895112311bae4d384131329034677582f500fa03420b6c16d0fee1baa419c8331fc128ee0f8814315ed03460838a3b01a22d66004800f03ea02e21cfcf95201d034608280d114750e4629680f107222d641cf49518ca6159c30f853910ca3cbc4a8439f8a72022430f80f103f61e441cf83910c3a259c2da86530ace2534432890496b33fdc4b34aa59696093c5cd47ed828625520a8c97b06da0dc400480590fda054252ec24f046e2d623f6c9ab01fd0e7e07880890b6e1c2c2b287ed073d20de3628d90872314b404488370c3a0e444a6cc4b12c50e46044839101e23bac17682f5106e187430f860b12b21d2c4b1894312b625540f884e1019a362c3528aa507062e92432c94d14b920de07880890b6e1c2c2b283910fdb01f41d247358cf625721c8c52d07210e7e04485b701e21c2c2b1839101c60e7c3a186d913490e7e2b180890b6e18743a1839f08261b644c9439f8a72022430f85b70aca0e7c2b3856306ee18b42a387ed191e32ec11b87348fdb253415c85a70f7e20da39ac7430db2245a385c5b70ca50e4643280f1011218743058e771dd60c74329858d0b6e0bb43a5896309c207c477a881f103620743f688590fea210436689050e6a1c2c4ac842500da3f541c881c907a60fec4ad4c4b92b610644ac43918b3e0e425d0c25b165b093464a4a5d991e08dc65d4865811203c4432861d1cee0c7477582ed0be61d2c4b1890512b6256427081f10826167c77e873517491e46797879090cb02242ad85650c3e187430588648f7b1ef43cf494d849e090c62e48658e96250c4b1895b019a13840f8841310c9239e12d8241049a3182384c1f1014e19ec39a870890cb2a941a8839a902b04bc0b9480f860e0a22078c0f111251e2e35290108f0f10b420b89b88ee71d4c29246e98156239a078c0890c3a03c420b895a833340443b940f1833227b4061894d0112187430581ef00d61ba44ad89630a2227bc3d4895505da0be44b386a5102a1e1c3c5877b01e202ac4728dbf1cf6255c4b4874b20211ba60cc806b13da030c4a680890dd207dc19c8ff505ea1b0636089668dd301ac2dc88e51076259c3a980ab174106664f68089129a16e430e860b03de06646de8dbf1cf607dc18e83391fea0bd4374895b12c6255c4b4896712aa14443a586a50ca6149c80885f3099a219480746e9865a142c4ab896912ce2554374874f09c21a944074199929a27b405b819911c920ee3a18a5c833306641d6c52d12c5066606180890b7208d430e862d0e86256c0cc8a5d12cd066627180ab03de182c3a9851f154a3acc40e8821075a39043bd80f100ce018c41d8b2d033120ee2a3812f0256001c3ab87df10761e7419e905f040e372a596cb2d063a2bdc1768332965b07147a7819095ef3ba428f4a5d85f21b7a4f6c0890c3e250a4a9c15305d525462ad856716fd2536044861f11dd0e7e7978b4d073d23be44989050556250a453c8a70556254a42ec3230c0910d6472812f12b902260448605086a39fc7a98088886b10d447889650c5223bc21a80890ace156c2b1885d129a258c4b3875114ce255443c8f571b152176044855b0ac61d0c36c885c91df10d447788f19cce2592477c0890ac6156c47785670c5223c442e896491e30bd4111827490bb10d404485f310b923be3a188c585ee1b6a42ec60b1df62414158885d1142107c44d485d8562166c47888a0886b25940fd843510ba01f46ce487992c61f344aa485d9e9a38ec06980890c0a07ec19b83250a7226740814857934a266c3aa897c8f5f42643d7443592ca022421a87f992e639fa21ac85d086a215c4a78629010a02242b285670ab614e46da8a5d16fe0d4484e909906e20a7c0078ff310f207a4489890b10f61d5429287f913f12176044855b0ac61d0c36c885d12cd217e02a840890bb3bac35f81fb066e10d429e9063210600b44f644358112159c2ad8563165a018442f843510ba2534296898b12a218a446288ef05da320a477c9510c520ce40fb88d991b222944d28975132623bc28587550a4a0cac0a180c5103e3ff43c4815c929b1d0c17c86da90bb1d0c17a82750db6088c4a84435811217cc2ad8567165a217c21a8e7f12e6022221ac06115ee10d442e86291b6a261c6c5896a886b2bdc35f80610c16166421a8c93042e253413a862905da36d43ea4af78c160bd413a83390446079c4a6885d08622bda4a6c8a1055e253242fc08903f60cdc42f89739ea618123afc75f028d217e7fb897313163bac7fb897305ea2cb41768061134a312c4ba478d82861d446c58fe10c761e3442f8f70965f39ec30249739dd60bd417680890be625643058599192625cc3528427165d) (ReplayFast.packedGroup 6 0x79c05e808905763d9c10d896485770b4c05e83330672079c4b2861d03a60744044821b14ce104475f87728437186c30e8619063a1d0c17382bb0282086c3a9873f0c16256c53389571d661dcc1d3881b09961f3c69089608c971d4c4b644118ea6299c4aa885710f1086e160854482e705cc05e804501120b4c0f882ed0ea6182c3a182f512aa25944a1861d1d82256c5338773103e206c0a487f512be3d0c1a889508333074419b417392ce05cc0fb83391b7a0c746df8e7b008a182c4b1875305da066417a821b0e1210420b9c96702e6258a2cac13b185105ce2ca88e50ea60ccc18e833903ce257426f812f1d7a1e5440f881d038a1e24720815d119a05ca2cac2ed05a60bd44b1896712ba23944aa875302860e42169c04511dd086e375894a817b02f432580451fee3d32095c1d90635029e0f880a6817b02f42ec864a817b1ebc05e896712c61d446df8e7b0c16142c0f8842b0a4a206c4aa89690f16255a05ec9670f5e258c3a8864b03f60cdc18e8eeb05da011430588e502560c8c4aa895702861e3403084e3017904ae472831d064e0bf44b481f10a161d44272895512863bd40af832b02861a9440f881b02561f2c42c882b05aa0b4c36686e30dca086c2ca87c6833325a428587350e1225bc0cc89788d9717ac24041939d7e1b2a0afc1e91dea207c40e87891c82064c0af47af8c9601143988f4c8f5b15e42e547718af217223b3c5e10c051cc617a8eea8d530d8c4a846718c4a2872325ce67008b011447444b389be04bc28f83579dce0572159cc31186a0df459d422580fa38e20e7cd411c9a34ba0a4c859029219d47ef40458a5a01120a6c15305d6385c0a0c6710a8901164b1804506ee05044d686270c5202240a682f9044a3fd40f38ff70eaa10c4292881f103620443fa81cf0566226c44a8f3b113d0ace4b8895f1e76256a0e7cff503a6191a0a6c04506ee050430f86270c5202242e481cf06da10c44d68fdd029a3bac19c81f71b2235d42cc838311b105363aa82ed1d221f5c0a68892839f189c044804506ee05043148743039e0ce40e989a4839f10c44d682ed039e224c4aa8143029a1f5a0e7c2ed00d61f52022c04502820be44bf8958808b258c398862902821ebc4d682350522182c2858755008a266c4c98975028a07c419586a90a4a207c40d88110f9620ac24c849b08760d5c1aa81cf114a1eb477582ed1ff1073e285873f0c1603147598767074e12cc0b284cb133d01163aa87310c5205043d789ad046a0a44305864b01c63bac15982ed0f821dc40f88fdd1eb23ed400d806f008a012402381ce8c9718a40a087af135a0a4432587550c5205043d789ad03e2149440f88590f9a263c4aa47cd83e21d54292881f10b205044d682350c46189c148808905da255435287cd0d921d7c33a81490a8926b617a8fa7134f088c6ff47318c52050431380890e861cc47fa82f903a625fc4d2c4ab044b25ec1b88009044a267610a827292ff1d0c2e386de8e63259c31481410f5e1afc39847af8f5e261c4c88423104622823d7c41f086e25fc411889a8e63258c4ac87af02821d0c39886290522192c411c07d1c75192e3a881f10a4a207c40d88590fea208c325898f85e225b63e688579b163e847b8464b846a0bb44ad89f90c95208e44a89f912d91ebe24a8291028208d43af874302821cc43a888788e630bd44d646e7805a020a0a4c6a902921cfc3a188110f96282a2cec6a3028a07c42928f59103e096c373428392a2112c1cb828309510e460f8812f1dd23af2141c1d3020905be0a282831fbe11ac7da414d80c238ea0a0c52d029a0e440a080890c3e189c1bb85cd0e8605bc74a439191d205341bb8089134e189c0fd83370f5e3bac17d8731131e0bb442b82110c3e17342ce8629104635f41c88990931f27b47f2473191d2189c4d381fb066e05341bb87af1dd60bec176873110af187c48a8913122e10c42cc875503e22e943518b1d121d167e2cc859f122905c65968196829b05344ac416f8d0e1b620a6c9a70bb2187c4b2899d134e2414775816f05ee05c40448211032e258c30f8eeb0c4e38b417686290eaa3a540a68fdd1eb218fe20f895a832f1cfc3a38aa51d5e058e0b1901e82e307ec19b808904223bac3138061048209340de81970c7e00241188c5e82df07ec19b8eeb05da022410880d30c3e189c2e582fb174227c45528079104626944cc859b0ea2381464a81e9046e23ac6608e7b02de05c4656482397423bac17686290eaa07c44c788570b36208a4f8ce1713db112c74a498f83e21d5431d841f132638144c7499d8282269c0fd80d30c4e39f4731899d020905064d389050c3e05044b248e98c3e25920a0c7310282258a0b1c24f13d9050677582f70eaa05043aa8eeb05da034c0fd86270c52058a0a0c1fb066e034c3a3874311d2280c0a081e50956370438248e983e23bac176862713e1058e20f8e7d020a065c030816311d1282e24c8faf08760aec3394a039dd60bb431381f11fba27c67ac8fb500c210d40cb81bc8e630224313861f0b9625744b381fb066e0c7477582ed01120844313859b192a08dc6608cad02ca1cc24f6c2371981272633286988e63258c38489691cf610d43ca88e48d9f39ec09d46cb8d9e1cc436543078e421a5a0a6c73f0e86112c4a884a90ce637040e981df029a))) (q (q (ReplayFast.packedGroup 6 0x18a446c4843802a3b2c02982a88ff708dc1258caa8c8b124c435848c87fb18443a885990c8a210c42488110ff60ff271cc56320de180266dc059080d2d465a88cea984315043e34c1b983633b468d84731841319e29c905897ff336c5ff8c6680b30dcc02c8de49c3f00f41a44e058e7e19326ffc5ab0b6e38f2617c751086230ba6f4c153163a385c5a6908a9ba71cf436c4dcb8e7e193a6e4c5b50b5238f2130c261161d36de2be83970b9930662ad853f0bc639bc2e5423b8476011c41ccdb7040515d602486330a92096c2b883831071063e3aa81ed0ae9062e0c5818f183133fe6778bdf07aa33fa6dfc5511c7d174e15785d2913f192444f49518d662542652c5531ce90d0e81883428bb71aec2ed4b4d8b122d32638cca5047231c264ec5832131320e3248c8297ff08f464e4bf78b0215125f5cbf717fe0f7c1f383cd17d536a66b48c0907aa361a1abc1f106ad369e00680110105356e2f483be97ff2ffc1e783e11ab52ffe5fa83c917fd18f6489890b120e245c31e8914994321946504d9d9aba360e1f58c009af701545474d79980235fc1ea8d5c9acb31b4688823d194535662ad860299e7014c6664bbd977e0f245de4c25805640da341c555005211cc76a868297872f7c11e8bc296f30f941f58ce891c7238c5bc4c1b99e630942368c1a99e711c42378cf2994331ac683823d1941354e2c1822c96871d54785864291cf239c5a14d4d8eaa3c442914d3996c6336c1248c9c9a43241c68fc9131b16245a269c1ed025e134a471c8e3121533e61f383cd17f133d669a8b77071634fa63ac5650ecd2cfe0258e4694bb0a4c63a48e791ce297459f4b39967215640158f4a99cb19241d24cd18aae347a666c583045d32fe11e8f6c98eb092463a4b6f8cb21a025a8cd1508e6307a5a1ccbf16de2d445a14cbf997e3a7c62a4cbf84aa08ec6524cbd96de094c5a14cbb801a41f25a8c255047a2d42656c6570d011f0611d87c099272dac651823b18d9312e6258d02991f2dac68882491945320e2bc855b0b992d965b28b671a0e0e246744b6599060e141c58b6499072dbc1c38cee98c303443ca8105147e1f1a62ecb6b18da09546884c5196ee31e411d8ca898872e44646823b19711f060238c42853b0a743e04c4b96d60e1c6754c438aa61d6261acd131a060f3467e4bcd879a0f7c673437b86f62f34677837919f10dee6748cf506f6341a619c1ed1ea130be5af85990a092fee6878ceb07a233f25e6c37f070a33925e5ccd91a221b1468a4bc58eaa3c3a5d2c1e91f092e860928490972f3efc28148fd8ea6304c47e4b8989e21c9242acbfb1ab221541f783eb1ab52df65f380e716e92d6e0258220967717dc80749b9818a030c4dc4af783a60cda567c2f506652a9669a8837906e36523b9c1f30ee51c1e420870692f31d1c4bc8edb04652a565ad8522817b1d4c05e437d9aca35ec1be8b968d531d0c354867094ef35746c983d31afd29be08d848a944321c45a0848c943b0b6418d4a0b9416039c5ae829316ad282e5e282931795280e19c81d305d123a65c888e91a6927c653b8a6e93db18ec6f449a58cb236a2416c7470e860bac0f2882d18a10e7e272839e933f158c2ff482d8e8e0474416499b83fa265e06a81028fdf0b9c13282ea871f1fbc1c749938056009c618498f8b020dd24c6c3d5186525fe06a84088eb300743ac497980b61eea4bac97512f20e2c1bf8b8892f32e6c1c08d7c92eb2e446ba83831b2125c6820863b0c6e369a4b7ccd1052632fa4b6c2e70f7519de54a86771721252e5c88d5d07123642474c15b1879057e3aa815e91b316041b6462b8a7218aa466cc4307a630ba068c1d301a1227e2ad877091371cfc3a38b050ee218ae29d862a8f771cfc3a387ba90f317a41e14869812a024c0f24857885a104c442483b8e8e0a7414f8ace8faf39ec05b43918e8e0e440788e428fab002400580e08f9f222420c88848f9b048418482c48f8f01641b843fd8d460d4c1fe849a8f8317ac14547bb9d4e08ca3cac1d11f251e2e209851e8c97074c32544d389be2bda1d6c4d302d621a21c8c5eb05110146028815485a713dc293421b825e249a043c037010d079e1c881c5025e1e520b8c2f103cd02f63b986a31441022617d8338808b02f410d80450b8620ea022c3ad05a63bac0b880890422011410d861b0f1608b430e890518961ebe6468237197105c616987af043602f42e086531e4e086c05e85c102e224123d7ceeb0f170bdc05e41978e8640ea0b8c17104b6065a39ac4530ce51c260f984210a491bae1268b568b3b15042a1862a857726341d48996817b14b405e42139f3a0e920b9ce57042600c4083414985ce0b940a7822e817b02f44b340d183be041205ec96302e602f40228089057625940a4861d1dd60bec4a6807d0b8a041c74380d086c31714329414982e60aec05e8eeb12ca186c30e861905da038c022808905f608d415c87bb1bc607c43b9881b0fea207c42c87530c16250c2a2895b12aa05247a18d8b06c23dc215dc0bd057616744b2464b83be040a2cec61d0823104c4ad412b8e7e1d0c160812b05d50aee0b98eeb0e621d4c0f882ed008a182c3a1877310361fd410d861d12b624144a1859d1e86257c1a88fb6843702f44b241e783e21dcc75f864a82e7259c4b1889302e60ccc19c81d303a2) (ReplayFast.packedGroup 6 0x201440187fd109a10e46df83e701c62adc52881b500720264059409d80560f7c0028abf07c60f9c5848a5108ee2c8a015c1c300562c44052809d1f3a294204ecb15000a045423b845f013a294457d8e0708820e5440580eb1469045622f8005162a12f40198e4f072a2c245288ad306b61f9c3f28dd90ffe1fc42208afb0a6a3f3c7e68a99076e2b8c81c809908a2112408a8f0c8a6b0f2c82a8ae289df037400a44bd8b1a001458a8b0914a228d401c8e07074612f41e58ae320720264606845106ce005225ec45f15f6110440580eb8f4e40a48248a80814b070c01584ef014a12f4705845f162a11dc57d8441100a1ff40758aaa89df001458a80331c9e0d3c1ca845f07ca2c2423b809d95a6027457d44bd87ca2c22052c02b162a0f94052845f146a2c245408477209212f457d40a5838600ac58880a5000a0d3c79483cf001613bc6068ae289df143c28583630a5a2662104c47114d507362f28544814b16340028b1507460d2c1a3800b08be07341f280a4839b0134220880b04122a02052c0a509de14d41ad81cd0fd61e9c8248a288a6b290453f8a85079e3d6453d44ef95ae292456883cf1eb22b3225ed03f088102761ad9043088100ae0e18abf16222c542a5800507c20f741e4809d15c6152c28485e5207238dc30186070c3a13bc00b8037006a1f6c41a84bd0a6a40d47738a850a8a161401545358a1e142c57f8a6909da13c42398a0e813b14245258a550bca180c30387010e2e02742a285350e92011452245358caa19a4526846708821a044048850813b1424287850b0c361d242c286b70a6a103404e83c516c213b42788a4d08ce283a29ac5110a1e142c1df84ed140d13be73d8f1681d71444285863b01d610e21dbc5110a1a02442ef83b6897b180c303861d0de21d241fcc6b3186d0d2629f8602838700141bb838507162afc077ce4f1469001658a80ef0aca070c588855f161a0e2c1bb800506922bec23b847a86933e4451a40058ada151c002865706ee0d2422f8a81088211ec4058803090a1e9c42683f914d511ee1f18b0887f3009c1fc42098f4e41220e1c0ef162a08242a3853b0abe15b42b2847b097a2aac31880390ca62a0412781c30a22142c21c83e3079a038c5848ae30132389481a80b309e62bec27781b1142611ac53544f580aa0e5404144bd8aca2c4223dc47b0ada2a0223dca510aca07341f38ab2841303bc2af8b0c839b1444285863b1c1a03ac7ab41c39eaa0812077cabf01de070a0e5c3dd1635070e1ee8b08805700ac56b835b0fd61e9c3b08aae822b18ec55540ef87c203bc52c8b151f1214ec2a3850914a2070c23387db0882005c00f8029100a1f8c1ad83df0792072c2b38a7115b628e457581b1151204520e5c53b0a1228945308a7914f601540d88115813238dc00a81150979070e07781c30ace2a020e1c4cd0a760f7c1e48a5a81df29642c68b151f1208042b783e10792151c01587db0a7611ec302862d0412294405b81b114ca00ac28881c3039607342858473067a14d43ef87d9068a1e9c3fe8f5b209210e43bc80ee841318b4288850b01c610e440087a714a2151c01587db0a7608241278aa9154511ee1e4802b0a22142c27a80e308f618ec127843910021e9c3b2447b8a8e00ac3ed853d15462b7c52684b708f628f42398b3895bf151c01587db0a762aa681a8aa889eb151c01587db0a7a2c045258adf016e3d2c27a84fd08b52c062a3802b0fb614f429d8b01149a12dc23d8a3d08e63092580d0351c4a371405b4a6594ca40d45344a59962a3e2452c4a8b80aa0e6a23dc47b1d612a26288850f008601541ae8ada8fb7119c3ed4a59951211b423383df07c20f2452c4a898a8e0f841ee83df07922a2452c87db867a1f6c2204a598a76296c2ad8a5916322ba481a8b0094b72c6c52d8aeb206a2c0a220c50d0a1e195c2204a8980562a242ad856115152a260158a890ace0f7c58f4f899f12392655f838516190fe61fc8764897b00b47128401013212f472481e49f27026400a4f89957e156c7c2c3df16213d662f28b609e1b1444287850b0872038c0598f0d1eb228527b3c56d0695024e04980991bc90d6e288850f06b53d6e1298e6a9eb3237400a4f5788723d563ff87a09ba306c478b4b5f807e374224dcb5f1f12126a7a9c7550a453a162b190571d093d460fd8f3e9e9f1a1434586708d3f1ac43a442d58d3e1d0c16a82170551287e0f78069143d0fd605183f49e6f017c79b4f4d8b6a16a42a24f4b801a41e26d8cdb104653d0e4498f3b8156239279bc58906e135960b18d649e5b1adc2554e9f861e3f0a6fec61f1bfa3a7c1524f118a7e14ec2e74f0f8cd60b1a785c55720453bf600780d7046237f277dc67b12cd3ba66f78ed507853b9e33686690e913b8635987490cda12b276dc5e30c0d3b5606b82a69d7b11dc7944e9f81ae0a323e3cb9f0afa1f1c02f8dfc9ceb09b409f4e678afe08c2731c6630cc21d224e6c2671d8510f628b85150a3227344e7843d1395395e2ad85c88d571ab435585449c9b1abc36c4e438b5e390a722c68d0db138fe3aa8e3e9c8716ec71e4e3f83e610dc2924835906a1d243788e2499571a1436c4c71893e01741b94c558c3a03546e1864f20e637925ffc0390abe0d32123cbff18e2094c1238c5491b316143a4486b960a1722424c1870552)) (q (ReplayFast.packedGroup 6 0x142c288800513a1072e0168f9281df150c34d40b383f60cc2015c4070fb23792002c005039614b401580b301de199433081cd097a0d8c10487e509510826002853d0a1a14242858a1113fa120c3438e631c9216343b841cd800a03bc332802b0a12398c1ff877881df03bc10480ef06ba0734059802b0a5a142c25b877906c62712077c02b039a1424077436584e23baa077c67101de20241ad8545077237942568748839b02cc015852d0396001428685090a16284423c84830ef20d8c1b589fd1c920d74338854506ca1cf4357886b1c0207342a343658952077c6f285ed0e910d76002856906b902ce296856f005614b40e580050a1602cc21c84410cca112424e836306d627cc1b284ab1bc90d96002862117ee0d941aec55d1c9102ce01580050a1202cc20184011cc612ac35b844e81670ee4015800506ba02cc39e873f0cc600142a281cd0ad2114a059c509000a00ac059835d077210141dd8544880b1424002802b01660d740e640b38cca131c0ec80b31cc50c5e17b8e9a82fb05f437e83168397072c015c52d0055072e0e581d503be035420284bf1bee143428588d11436130421489fc89831abc70944bf880a072c0ef845f000a143428586bf097e13244fe836309823d94709450f873640641d144c9880a072c25f850d0a1614d225fcf7d039510160e58405095612fc2568407096e1adc28480051cc6113a260c5690aba0e6a227c005089e202225fc405039612ac3bc84ad8e7a12743ec44ab83be14243a484ab06d61004104835a895712b425f8406880b072c0ef8743080a12aa227c1cd077715a41dd844e88f72224217894088a714241dd87490976113e56183df16350eee1ee83e3158d0d962b4854486bb18941b5840c83970014286850b03960d743a1861d06ca19943bc84a906c6074c6fb89fd084e28621b2c74308be05441ff82090ce10d760e580050a1237942068e6306c60dac1ae85f30a1a0d942ec8e010d010d962f9850d0a1627f42138e0114310d760028b11039b158c0e641cb800a14240e58de5081a0ee41b5835d1cc615121aec0050ad22afc00285631f09072e002850b0c3a0d741b285690ac6157410484b707fe149c400839b14020eec0e58ac687770f7c3188ac486cb00141ae86650ce1082600285630ad2082457583c9158d0d763a187e30ef108261e683df157503be2a0836b101103ae2e08650800b14b4287850b0fbe03ac10487df162a1d8407780050fe203ac20384090e8618740ef8e1308f500163ef80eb0a1e142c002820986c62772015c50b0a1e2772002c02b0fbe1d84287850b0ef2283c00283bb167900163b0800501d61f7c077839b073a142c28787790922082437a848b09e623fc2788a17005e3f3c4dd835d081a38a43a18a150ce610bc08c8f9f119d0d76017850f0a16035406e88cf0ba601fc2e28a14841300bc3388407081a0ee406a80dd0a8a16cc03f402b81de1f7c0758761000a1424287850b00560e742298a0f08a2113c3388407081a0eec26084b703aa3e6c249402b81de1f7c075876100560014287850b06c60d94507835b089e19c42a283b9081637944dd81db01aa13243ff84f109e6285c47f85d306ba28541cb85c5127e01a451783c9145503be3ef80eb0ec20014287850b041203bc3fe836306ce283c228844f0682005433883bb01b237923fec50f0a16114c5078451089e0d0423b8671088210341dd84ee81df0824075837700562c54288850f0ffa2c341c98a3515f603bc56947fd87322c32104c7fd162a00143b087df041203ac0158b0d0726101c4bf84090e861ffc0ef8e130fbe1874287850b085e28523ffc50f0a16233c1b1845388a620223fecb15000a1d843ef82090ffa3bdc21c420988be0d3c01e8209161212dc3feca6b08d62bea3f8cabf08ce11b457d84b716111ed600587b48fbf142c28889d0877b11244a88fd9094e1cf435b81d90c1215141de84ca81d70014288850b01d627ac3ef88011c9e2b4c1c08a348fbf1f7c01587fe8fbf142c28880eb13d600141b8897b0fe103ae3b080050a121f7c07584530ce2202424e836b0ff920263388407081a0ee40ef88059e5a1512400cabf06f22b4a3fec35b0e9103ae287850b13ee00ac07547df8056143c28587df13ee03ae07587fd0fff15f458647fd800a0dcc81987f180120d2c55f838714691f960ec81df140a132a3efc7610ef21f7c3a187e38e7e0ffc80484a88fbf1de41b58761000a0d6c3bc87df094614243a447df8ef20dac3b0800509521cf435987d91bca0ee42a247db83f607923ecc1db0802132a3bcc4a7094a077c3a1840c8ee314342858511141218743b88b0c8ecb0bc470147618a5a15ba340c7610d0227fa3b0c429084e234a340c42f117d195672781068adf143428589e08a8f379429ac0d50852234225ec40708121d0c0ef84ac88f7143c2858a150a1e142c4bf842f119d110620384090e7e3e8a21cc4c3098a1cfc7d443b782fa3d021aecae907922b121adc6f50df215121a3c61d1bc9070e06a840c822b00f41a640ef80921104821835c81d71444287850b140e27dc2138429142a376c46740b38e860ffc25640a58af61acc2a2409d869e0d1c01983a2805700ac1ef8abf08f6027400280a506ee0e2c07740a5805618c40028b150a22142c1e68afb15c63bdc535846b0882) (ReplayFast.packedGroup 6 0x4846fc466d85ee1ac417381d31c6510e629c85410b5210e222ac66d08a91bfe6e08fb0841731fc5a7416182c2021402a86e71cfa082a2bac7170e910f1e5cb8506875707ec719420b82c2082c04243119dce116a0bac17506221bfa105c3c7008a058402a86e704160eac2ba838f85f63baa105c16104160f1c494804510fa01841a8864d1212245448b843103e20e3a494c16100aa020c018887d125115d62c286bb20650eae0fd83ab133615d429c899712f5266e1d5880c8aeb181c2ba8e768417058402a8083006221f45a68d6502c20154373820b1336244a105c91302c201541b885850a82082c1e380451b4e2d341d58e7f0f521d2417d86e906160b2a1c7c7550b320e3a4c7cd5d1b2a11cc61e496f91a62faa43ec3c702c217442be89251b86173a147c5ef061e0a3a3fdc7fb212621f2494cb4d1ac9247e48f82371251247e5e3824f176d106620c89e4878f05841d58055123e07ec04186e720420cdc0198d510c9628fc7ae89bb04160dc454786d90ffa14e429f85410e921c5434d8fbf08f20f1c2ff8854923f058402a89250ca2193c2be8f5d123e40ca492c61d1af5247e1a385e50dce192c7a687fd0cda1a3a229c0550dcd05864e8839702c2114c32887430db2158c2f086070c3617844ef445388a628140b089d1072e015473d894f00f207ec73b871f0db21d0c4dd80d51bca3c5c081445382c2281422989d1072e01547d889bb0db232ac2b187110e3e0cdc0ea81d706ba1f6a45fc889055e247a406c5e10bc61d221f2c8bf1b3a0f945f747d390021942385c8690e1505860b08453131e0e5c406416188a624940b080d3008a0aa20b0c9251cee2494229898f13a201841a8852d0c5a244c48181f10c0a245c02281fb1cf60c8c3918719067220d44b782ed05f61f4c0b087490d76243a492c62d129e114c4e88925008a15be15482a503aa15bc41a49258c5a28122c4c925066d05361b486bb0299114e1cb8b4d1dda37042c4852d0a62259c4fe8452940b18144e844538a5a114c4f249fd88a622dc158892a8fb73a542a285e7054d16262c48eea83eb3ddc0fa81e5020602b46e3458993a201f45a680d300aa16247388df313fa004c0228f1f171a05dc3ed4a019c8a18124ffc5e10bce3c7a4fec07d169a01e402a8015008a2a9c73e48c9885e105446449e19f6221e44f049f78a7641424f9ce9f0e9124f649e8421128127ae37481251c2d27866f782a493bf1a14345854493bb279421688b893a30e5c4b883970ca6259247fcd3511fe34ba4e2c6af0d760bea4ddc5850d5e0dd24ccc1fb020513262648c110992301426483df17e5263e1cb898f1ac926464c88243049e318a4c8cc9b046e33124c7c23517d9254e0cb8650906b179c41a495192a231641218c8692a3093c11b8cb0927f24fc1278237196d24fe645824318b524a61218bc0924b075415448ff87be3502469c0d5019e0f0a467cca90526331a43ec7fb18ae090c63d47fb849e1fea428c87d10a122fe1ee8d8290fb0f241ea8c0090a335fc1f08bf8906b2e34144809b055120ce5538842892f156424b48098e3a267a229c39710662024215845310fa166c6c8445380aa16247388dc1169a01e40fd8e7d01a62144766883508a521460698e7d072e18a47828aa700f207ec73e8dc7108607944b881770fe1202602a85891ce237045a6835100c222e4496807903f639f4069880913be385c41ac153024621a400a4833885a07cc1cb835110660ac441a89290d46051424d483586a20d8c49289f90fea206c80b483381c6203475a8c8d049e3642406c92d101701143284161828a0584802480985e605144199004900318744c747ff81a60aa21a3c0d5068d1ff635784a88fe3179c4fa47e59bee07546f285e51c011f8e1b58e4c8fbf10bc7e047dd808a19323ecc7d900d601b443d47d9921201a444c46e98d76254a229c4531d99100e37488988033006420144bb8bda12ec1e247b38b6a1aaa3bec3f51e0a0f023b8c5410a7a17223b0c2311d42015c153421f8526087a3adc22305511bd60f580ab0ef9063e215818e81df14ec07746b79b2209c469a463584aa18d2347c5171ee51a0622f813b183518c629e85fe8c43158c30145678ace09f20e0c49316c2124207cc569069d03ce07981c101f111d677a8475101a20722e9c74d167515d638c87488adf0c8c19b45479aa63a843284219856208640618613108e3d1c07b45358e7e1d1c5828e2c8a630bdc35886de8a0b0abc30987551c7e10dc28241498a7e150c16581488a230f941f18bf48a1b044c83b45098a123bfc6444509879e0f8464044c989920f841f68d9a899335cc1f38d60898317941e242cd859a2f8c5f383c917c90b361668d2d079e34aa25fc3df1b5d12f672d83e707be2fba256c4ad19f235fc1ed8c00895b364c60583cf1b1112ae29f853b0b95129629f853b0b91114e70b8dc0889f187c3a444418abe15f41c985ce88733b04326421f8eb6087a0c5c18b175206345e94405807e3d9a201c0e70ae91006215899087ff155c3ee8cac877700046a18d3b08ce11ac6978ef718510ee604683b90a6214bc140c7b305010ee610383b90f3a14cc6ef828087733c8410342b58a92093c31982b486db1abc252436b8d1e1a1c2a2435d8c4e1d22198cec10ca108260fd8fca839b15f41b640058a5a))))) (q (q (q (ReplayFast.packedGroup 6 0x98600c8e088477006470e421f803220fa0f2c0191be1078e00c8dea83c300643a441dd803207920ebc2ed14fa229c65e41838d561b720b6c935123a24e4499816d126d04c600c805d06e104b608581830261006600c8af307c204b20d8c1b1016d040602982691e55006657981010e8a2b0400c81d715ce1b6458785190a2a087440b874715aa2b941fb81dd03c22a0c7798aad0ca209ac31d8ab5141907861948b0b1582006401981d715ce2c3c5cc856506960ddc3e8834514d907760ee8a5283af2c4c57983cd15ca2ccc1f38a52821310dc49d410194ba2b0200cc1e303ae0414080810915822bcc51b8019150600741948b0b0a4213fc4318b1715fa155c32b81dd14a600e4599834315ca1214536810f112e2a6c2ef80911c321e7411d879b0eae0d6456c41dd8a2a14641f383cf16260874572410995e6042451b801915060cec2ac839d06a22b643ae80e9025b077452941018a26146457988bd15e600645418a37021204b458781e303ae04045708ac103bb145428c83c9060904b6289851917320f2c12a90490a9e1d643cf80e31baa16843168a7e821328dc28b851906ee042426e8b0e82130ddc546838115a9032e29e85ca803312d400c826d04be2c3c14a8a931732032c014854d155a087c1948b0b02122d1c00c823504da0a5412f8a9301962ab458781e30e8e0aa428a812d146611a421e89d513620a4c5138799075228c2096c32916162d1c2a680290259042600c823504da0a5412f8a9301962ab4587854d00520cec5cc81e30e8e0aa40ee8261146e0f2c15e8473021229d430a8ea9088a1edc2a1848115de078454e4261803209b414a825f1526032c5568b0f0a9a00a45cc821f88be0af451b40cb96be032a0f0c091043d032e00c8a9f03c61d1c12f82a904da2a4c58780cb2052193454489b705262a5c07fc4810a763a1a065c019153e28b40f1826d03ae145428c80ff148e032c073821d116a22c41d48abc819728b45238b0f0e8e078c0eb80ff153e193454480e71171007e00583c080333c9c7418ac1027e2c3c427813f1d12007c5878329161607843a28b470d421b6417d82eb155a085c51b8a531626006456c401f9d0604fc14a8b0f03ba145c28c801f04c22a4c06584911d9a0e844e1401f83ba3a0c00f813f052a2aac51b4ab38a821a6215ec24305792abe2428fc895572c3c1248aab1559213e1c48a368193099c06442bd87120af44274aab955615345604aab958204b65cc8389057a04b44274a5d865213fc585461581ce29741ea8614955300247d54a63850a0c62511c56104c639a200fca630052007c5114a6394c6006c51643758afa0dd21c0ca3707022bca553c02f026d2a8e2bf85cc83bb29140ee4a9985ae0bea54ac53f1e5d2a3628b851903992a265648633153d2a160118f0a9503155c5b74a7f9b6a2bca1a2c027068a2ab222bc027197d042628b85150212043c22b8b068f9320843bd80f4871b1f241c64a7b8a8614f430143cb808e012456c43298652146428a83cb077e2b9253cc4e913cd0f2e19483cb0bca2b92538c00920d10f2e53883cb07c60f5c56e43cb95da0f2c57c4a718a2a146472a8b1307de294a535c74f1d2129a60058e2094cb00b47cb4a618f222d6411746b78d6e2e42522c5611489296e1368e828adb15b47b74443821e11a422144e989d223da52cc3ef19e1295635786dc81eb07cc07a469b8aba1a6a228c4510266123202ec05d151929462dd85af0a89293605185f10515292e3be8bea949310dc0f98ef88847108c6a24a4584da39a23cbc79706bd236665c8b57070e32ba09ec6f10e4d046e01e811b08fe04f22d3c57f0aba382473185ef0a8916962d3852f0b4916062c088d8948337bc3be8d5b1da920ce03c8833020528f639f8650873f07b41cf478d85e21e3251cc5171cc520ee3788b88872320ec1c8478b83e21e2a227c513089d1ace04b8e9e800b001457842838d660a0a0b7c1f102dd25e60f98a94873f1d3c1cf44b383d212ca1c8c5eb0721079e3a981e68f17136c3c545838b0625e251ac0d51bc908ee00e823a945f37dc2814a2b85f20cca514c24518bd1cbe0ea83388e1f170470a452983fa14a2386c70f0e5e1c32512c559070e1d724cac57f04d23aaa232c99508ca4012414c5730a9e08f42d146ad93ae10dc459458b8d5a162a372c6f70df63d322ffc577167d062e0c58ce2899707b4271842d01562a52262c4cb098a1bc428345558ab617fa19ec55506790ba635882e88dc71b943718828814f1a9405347658e7a1ca2053c2f1014d10fe3a885990ec905b6209816c86ab0d5421f8e46943707c47da475b85e6259a383c0d30eb5197e383881c857f197c15f4a19883e18446a6421980d2086237ac42f0de91f163e2824b047e317a3e2cc6d0472328a17fc5591ec50afe08982ff057e1f1474543798fee0de41c28d7c811f008c0478f68942f21446bc8d57079e2fba50acda9142a355c1ec8bee8773008c1dc4a1587a20fac5fc46eb9f7608dc3754a138e7a1b72508c57716b51fee6228d6f189e11a46d042478ff6091a0b6c4cf02d923ee0f7806911f5283e16f8230941307dc7fa4a078e460cda502c1f7064a0cd24fecd971abe27461e98d8083330c8c0cc8ea293370c7c80744679b3e35a42338da492f71874203492981be379a43ec76310e2) (q (ReplayFast.packedGroup 6 0x1e6296812b00f2052c30e80450c3e186c11a810716023a242a3412b8a5a08d40b9814b0e8601e473b81fb02561b9c569901d03420c24193412b829607ec03c82351b4e408430e861902064004019812b0c922bfa095c14b00f208d430f8cf317da18745834079829605cc03c861f020e1b2c068861b0e8608d473b81fb16023a2452f82eb11ce16dc760812b058602bc19340798a5a01cc0a5861f046a33cc39f874302e639dc77581fb00f203ec3658315064e04ac41681d9143901e60a58eeb20e205cc03c80730c3e08d4679861d0c3618643a1864b13320bac0678015058615142db831b882232820a5c6510f8a08d40a58f1115c6193a057c0ad015e00520a5c65113d6041c3ca87c502e616dc2d58e771dd607ec62a864f18a62bac08281e106361aec16d8327015e06d40d79001201a052c21d8b1f88222c6e4b18c9912cd2c663758c9293d7194458c81010c9e156c4f54b198c9e08d432887c516323c445714b198ca214b41cb8a570f0a376c208c41112c52c5e12d824f16952c5618584fe8f8b0eac0b947998f8a1e62583c94d1941151e4a680ba82e708d40b9838e849308d46b28ca31a222fb41248b6a82e708d42a38b070b6a17040b981fb08a614b44a68784960f08d42a386531e4e359256fcb77049a31e22a3c5471e36187c01289ff1dda370c5838ade88a7265c6ed84531e61254e2e08952962711a48134b118de20782587c73f0e552c362b2860706961bc400584c08473094411c8b56918b0ca4116486b90d63b1a18ac0ad015e23120bbc31902ee18e418a48c59b8e00540ee812105d514262848b0d177520162b18aeb14591fde1a188c483af075c5a2469388d21a4a1bcc7f706f2353c1bf8d6a8a27144c40244f5806613d2586c50917792c2e30f8cf296132f0c5dc4b078d561b92044caed01112c160f1812309212c0e5ae838719912c060fd879095ff0f0c5f54afd973a094464b4afb825620b257cc57b0d792bce77e828895e303ec07e8ddb068e40cc55a8f1695df2f2c4b34aed8bf617f471e8a8295d71c6476d43c98e920f841e48bd695d3154c6684ae58646402a571c55b0c0d02962a280a5090212a232ec1df1bea0aa204fc09f0cb9145628a800b001e004c7338fb2877b124c1de850295bf0a346fe857f1df92b761398ab11d0d2b6e04f828c95b314646ac46f78df61bdc5284ad7812e1b2c28a4ad5870238b252fc0731e710c6e52f821f05b60c6a569c3430dcd2b468408794901b156c78885cf101a181a566c1af14e91b363a886cc9593157438a84dc948f0c6c37b8a46958f15742348694958b11a42408490958714643014ac18ab6395c633871909b9218e2ad8862957f0f446c44abd8e861b7252ec57d1e59087e0f0821f14b92aee6978d35070e2dda55bc05310bd180628c8600956b02b47254a9b8bde2a6a37ec6fd20b52ab62b19052955712d405c4a9f88d23f120cbc61906d6065a0aac00f02a92a76767823295370c3c1444a9785ea09f2549c4690d3214e435e4a8d8cd608aa544c71b03c12a0e35a81e094ff0a94153805714c929f602b8230926737041d148c7801e24ca107c323041e084400588c6874337041d0493b841e0844004893a94eb32ec00144cb818a132a536c161073529961948230824f049c00a4a5f8bc6297637b8544926700244994a538d1e30da4dfc2f1137d291e37d85449487303c595473586b61cd222cc12308b126364c68c3a8d732eac5da83d3175911ce23984711ad10dc62ba83708d6b1ae435a85448c4f189c3118a3786d631f2519c5ed03c128c626d8a3a86af0d5c7f84a2d8da6078241ac8350549289e2f3854482ab004c0aa4a0f885622da506c1271d9518261468609061a07724f6c9ed16f527ce38c81e093d727fc30349d58a32181a376c6ed0c0d271e135826d0749270e6f78bea936337fc393493b8a7208c249bc587141d24d61ac82e10a321512499c011108524761338eba8d5b1ab44ec48c582aa077244bc5650c0d21ae355829490d300e405a48638692172242fc3290465213e25a80b4907f013c42f45dd8bba342240bce3d0e49203638c83808f9f1d0c32747b78aae39aa3d7c70307fd1e6666c8c79046e32a23c2c7af1a051d5e550864e8c730d6416444198eae18e420d84188c731d5c31c89d2857f36346928ccb1a8e0afc6bf47698de205fa372c6e503c11d5e6d989c6883b1f3c20e843312750f2e1e58fd28e932f5467483cf19cd1d1e1bd8d7b16c9195632a865315c22b9c0834655875e159432a47459c6a1c2e5e68d01079233c2350cc610ced052e0a581268d3f15943ed466b80b6015c0ee44438cae110a200c41508010cf623987690f0a0cf20f2c02f03c9185616f82dd0a2a177e04f81dc898f1ac4462415387860f042f684c680bb1aec0a98de913d60054800817b03b9006600c805c8b4f006453245818032169a2bac0190b01153600c8f0e8a430064385451980322032188c0190621145e00c85748a2b00644f941f5803207d21aec01906b9144e00c8ee089ff006452144dd803221aa25ac01910d1120600c8ee688d300647314445803236c221ec01918310fde00c869e8797006452f438180322c121acc0190cd5048e00c8122868b00647cc434380323992150c01905410ca600c8ea6860b006475742bd803239ba14ac0191ce5) (ReplayFast.packedGroup 6 0x426296866d006601fc41f88ad0fca00cc03f805300860b340b08ae7115a02141bb80611aca238c6c88cb5197232346008d751c1a1e743cf8dcd1baa08842a781470b460b3c148810885570ab415582b1136d0ab645c82ad115119b63368bea896f1ac425b466d859a22b43f28161010a0e6c46585bb0cda237211bc8e310a208da46ec94f14f6313474b466d9196021445687e502c20e6c27989950d62011433681e10dee13fa465c2cd010a22b43f28161073623245f548ad810a00c47308e8311591f9629683c9006601fc02982cd15ce20fc3f248c98956356245fc71d1559191e33786d8884725c421180130a81108e0228423122a070c78f8d65152a0f0a289c6470a25108e45f8a4c879f108c46483cf17c123261f383cd17ad108e5ec8cfb07b634221e7c3cf1a010f666008d7f07b2363a084c109084636441218cb8915714fc4ff8f2e90db425c21588c88f1b21b437045558b9a15523c3ccef17be0f84683475192de2662211c4230f0e232a084c1090f1a22aa2eec5dd199d0fd64c8895107da247a0bec17d07e91be64698998878321e41e183c10df228b237fc6ff1f9d1bd63a886f4918f3c1474e892890870114421894e8b9b14fc29d85cc917f3f3c6f748ad951601fa147c1e10ffe0a3a127c571049d115e68e8c2318e6115c65348ab9262362c4a04541a0022662065c541019521fe2308da090af3454675846d1a1d1f966b287e4887b10f46ac423d847a33ba0c4c18919bd20364a48f0912111f960848d028f1b22fc3c6887f055e246a211c2ad056222ac20f88ac8213423c49e908f08460422318c671081906265ec8c1d031218c2337c563158518c66748cd31a1600a460e423d993e08f463443498a720d222f0c0532026034c772453d8a8618c2284c10d011d13ce0068eac849f093c7b6436b8da614641b54345934206741a2416382c6245c4898fdb121d12de17b8a02867b1794586402980520cf2096c021025911462798450883718643f243fd88360ff20a5c66f0295116e25b84770a760f14009853d08b5132e3a88fea82df1d4c0b7414d829a2c720c7c4e3031d10f62f0843c859b01c45348c6501122034038808514d20b34019807f11ba303440589ea859b01c453480890ca2187443c8045079102260388a6918ca01c4534880d010a0e5c1818399059a0224606852d0c92156c1e485090c0e179c28c88570202132a42bc8c7126e21ca284c07114d2303404283990b5619241818aed132a132e4288d79046e215c48940898b56170432484071c5217940ea808915c50b360388a6918ca01c40428397101a0ce40ea8e2903ee14b41cc85c1060629a40308c0d059a0f24284824b122e21ec489890b11be1d4c26544578ae6115a41ecd2f107a34ca4f5cbdb1a060f3c67e49a1954e045c1a2478785561e1a4cbc5031b1d1d2669a83d597d20f3c69943c987921d2467d83d517b1249607081dc901b01c44068907805a41a403f44bd897a35b460583e11b252036329880d073220be32780450f1511c66b48d6f08e230c211bcc85046e32ba416c491092613cc22e480d80e202123e2c3e91a091ef61268b908f232cb45cd478b8f162f8478a8bd88f171e2c67483ed1a111e2e1f383e119e11e161258b6a8e9f2dd41268c768e5b003c11746e79a1e2f6c1ec8cfc8dbf2b84202827c8d9733741ef8cd480db01b45bb417b802605ec4d046c196a634e2350ccd507c22f4208fc1dd023e01421f2c3e51812363c1f08d68827b1cb409e85008cbf1a447604655a07a09da30ac0451a05160e24681230c89151e09183108a2b1d3c32f852288a71abc36f407180e23baa1cfc5fd1da238f4347437186e2261a1bdcec103c10dc64c5817112d50d1e2588330863f294c0f042c39b920af2038c07103f60c7c161826504be099c54b8f5f0f2a160c328431f80a61e543354315856e1ef410142c383f639dc03882c3126e3c6c30f80d31dda185428a42c38f223cac51e832884272bb4327419783e20834352895480e301c418a85c50b5a09c40fd8c610caa0b0a038c34703f601c203cc31f073d01c63298071020e01e4814827680f3194c08382fb0ca2186c03c8197042501e6083807912120ebc350407183f601c41a3c2f506290c6e08181f515550c5603c890481071b044b14071862a194c041807100fa0ebc32880450e8e2562038c65300fa01dc03883471e2e39ec4178af0862b020c03e826b0206265c067865300f218b432a8c0d0ca2011449287470a1233fc3a483c9196a153c2d0830b9ed60bfa041c2fb00f2241c0a1806105da194c041830b0ca2242422983af008a1d1a185c0790616194430e890a810728f403c8907028601841768d51132e0d0c48582fb06161944484808306e20114019837a861701e42ec86511226186c0cb890d1fc21e2440f878a858719dc4ac41738c3e354a0a5c30b058d04ae335822e81772b7c66c40798a5a08d4161810702563a24022861f0c3601e43e28f0314c2151a03cc52d00f208d40b982c3020e052c30f861b14c208d40b980790586041c0a58e890c3a011420880ba858714b416143098dce0d0c5688e76858708d40958bed0c3e33cc30e80450636192457387851a260f7c675412b8f8a08d409582c31ced04ae03c86510c9e04ac0b942c38ca22034327414b8ca2193c095c5ab15d9))) (q (q (ReplayFast.packedGroup 6 0xcc02e80b981fa241a02ec0ad0112017406590270066241c03980ad011212ac6ac812100ba032c72c8397073200b403082dd03c602e4022852d038638dc0a382fb0f3218f20a3cb1d03ea0c6c22c843503b213143fd82bb187102e605c82fb1a0611ec36540b983ea02e2090c1db01f6169a02ec3eb015a0224065805d0aba172c34a8e77023f1c541c0405d815a00cc1f580fb00e6047c72c8397073200b458280150396235c20481e3092210ec296805d0f32241202ec2fb00ba2c7a08fc0ad006602241cc802d00a63aec080807f0aba034c5828015106602547f68338815b00cc1f580ad02c201140e1816302423a2408f8f9d0a1e14ec71b817a823f058c0a384b700660fac07e80ad008a03ec19b807102c2070c2c581211dd63a2403981e3067e047c1238a2d1c6205ee4828ca113220f3449f411f805a26ac726811f036a0552090ca6d015b048401980ad09ea0fac0a38e8902c61afc287853b0ad231f40e18e3706fd02b609084f502c6051c25b803307d603f401680ad02aa0db423e8e4c815b00cc1f580fd028e0cdc016812113560cfc27a8eeb00e6078c0b184b701f601c40568e7b036a181408f86870c620f0461a411f891e393408f412180660fac0a38eeb01fa3a2403981e302c603ec03886bf06ee00b4090817b048e070405cc0b901321d120e0c03303c601c473d8249038105ee5a88249124d04861cd83371dd612dc1df81210da61a1c3468ad703ca02e40aa832706d21f8c37d817a83cb2ad405781b508a2160a090cc7d0db2048404989ba83c703ec07e81e282ab02e40aa8aaa834306ac0d081dc82c7051c019802d00a601fc07e8e33066e0c1435985e0828f00cc1f580fd06720bec17681e51d0613d458e838f0a5a00cc1f580fb00e20184110804502c610340a3422180660fac07d8073005a07d40f2838f0a5a00cc1f580fb00e213d462384091d0608821c7c03307d603f416ec33900660fac07d80fd00e600b417d81f505ba2aaa0f2c3eb03ca0e3a25dc5391db911ee4b382f312ce0bc449044578596167427f41e594da115a0f1c1e3015e079222bc3eb1cee0fac0398033005a03ec0fa8cbb07d601cc019807103961d14302872317f5108e6898ceb07be340a1f6c0710c090fae4838032877f189c3ff434580c2020a181c6b9131a0f6c1f68c2c859b1f941df42ab96c2150c71342478da6191a090c4910246005208ec121023a077211fc59b0996405a11ec8710915070622b8301125904263f283c4809f013c5ea8a5919d9013e02783e907d62f82027cd1907da2f72019c04f006608fc0848e83047a070427a8ae7059a108a11fc04f059a07042798a690066210a027c04f02120b340e0823d047e39f42a08751138614fc29d8f2f1e3a0aac1238eea855713244328915120618cc2ee423f847a07040b0804f02120b34534823f129e3f3c42d83c313c212ec1a284aa848f17a42f682bd095508fe0428a6d038108f608485e50df229a408481c102c20b3423d8c0c8383340c027c04f1dd60702105c6e115dd07060e0803315ce3a0c02782cd00fe014c12385308383013c77583030f160b34084804f047a295c15581c10a5a104c436823f04963f3c105810118c50c0e16681091bba08f2155cddd039d08f611e8541055508f6166823d0606058423dcfcf129d0c0e02782cd0d421e2c3c3830308f6094c298c7a9082511ee5dc83e118d10fd638f8332868b014c022880c85570424166823d1cfa266406788d3181a14fc29d878b09923cbc78e863b07ea245211ec109059a29a4606878b099218ec23d404f859a013c0428d510c9614b40fd8a3f083107060b08db70ab61e2a027c2cd0a6214b417b81c11d062b9c0278d510c9639f40fd9013147e051a027c03309ea2b9c08482cd00fe21b40278624838314c417b852d02120b340e08d510c9639f40fd8999202628fc06788d311c621e4606853b0bda1e2c78e82bd07e9070629882f70a5a04241668a69115a104c43686ff068a404c11e839b0dae1b543f281c1055614b45a886ac847b05841cb8b0907c208f2312c40d0c4a03e463e453182120b3429685311aa2192c73e81fb133228fc46988e30a7e14ec2558f2f1e3a3592298c52d059a22b429884bd107e0584464839a907f2f6c1f08cea8a63104c57380330a6120a62ce84688fcb17a451946258bd2189451b434589e62a9c0fb83451b791a0e2b28dd68a6301fc0298d64895b11ec2178f7888f722e420b89d2882711ec216842b11150ee638f8e7686bb279420989d2855b272c4eb841f13b10a866748d0b0d063072077c0ef133d08de1ae8df30541042629684ad0fca0424156823709ea2b9c1668e7d0a62404c741897f1cfa26640678f811aca238c65c8c8d180235d4665804b05260ee2406c3f714c91f9608482ad046e13d45738e830d7e39f4298901306ff340c67e8ca31a2231b467b837f16623784414466d8d1a1b822a0c0d513310ab608482cd13d605844bf82371d062b9c1568d6511c605840308d91197232346008d751c1a1e746e68d1f14210ab611b8109059a12b42b288ab0c0508de4f58161021208dc0188e610736369c2a04237821227ac0b0897f059a0ab411b8d78855b0424156810913d605841668379073639f440645a382322e822a7c4191a050ab673e81008443340c0a3cd6511c5) (ReplayFast.packedGroup 6 0x6264ae896312aa10d451841338c0a0b4c3028b2f069229ec2f981330aca38f439484cd03123dec3ed418980a6259c207875303e20a7c2914133965e2b3c4b384f5031201144b1896512aa04cc2c44189965e2b3c02980b706ee12443b7818889eb014c4b385f3081e1d4c0f88525053f2594410884511261f7c4a140b9881e014c0f889650172250a078c29f01e113ce4b18a3b12a913be1cd83a500aa3ae20bbc5e31bda05dc26ec2db0a31132e26784e311e91326203886c898b10bc681438b9b8224a41c544c180a6340a253c947094d009e2608021004e2efa260cc1500462eba217ca87085d12fe79b840b077d12e64368d0288c7363c6ca84631b1912de1388002896b27cc6334343834e06741a1440d801a2ff2204c2f90005036606c840c870b0e1464641cb81b2072c204407d80fa000a254c26500050a862cc82a086df037c81e42a384ce2a8a06fcf050545036e42480db01be0dba151c2a31e6e14e484d4079963201e224fc8571f922d4223dc6d71d09119e38884dc88c329bc249444585ea111413b41358e6e2d0a099c21713d900560998135002910be461842f0856230222cc2a31699115617a865488a31f2428e440f92ce26d447b89e50dea22da1f5c7530d910f9e58884f10ec90f4e686846119d50f1e4808a7886d70b5c82640ef8a7a319c1b580ee878320a434c43bf830e385c81e42a39e0a3cdc74b8c2105450ef61de8f191a090ef65bc8bd507ba2f620efc2a303b6077c506425598d6341c12a8b66871f31bc68b825516d90dae1b58fc487172d341158d5300ae103a06cc0d909dd0e1624b8d5c85830b04762437f881a0364260421983de08621b8c3f909510da61d2884b07390d6e2bd8516867f12e4339431b9b1e36542368d5c862738f439443098de21152180c467061211b4180430990fe35ba182c2c70b3a1532180c4631acd0bbe2ba8544835b13042808a1480a7014c4ee41a5834a213a0d1c1ad03461482172c22d06521bcc116822b151a0ca400780110ed105c64b3896302e2255213cc27900d90b760078b8c8263228405588ea80331d4c60987530d8d005600c81dd0262036400a42d18136177a156c11909fd073637e8a4d076d04760e68373001e03742608de481cf1ea407382ac81c30044070811c859b050c53542bb9bca014406e837284af1f9471240e781ce170c03641cf8a322b8a073c2ad00da16b4558827304ae073c0388f6f057640a410a8009001a0ddc625867701ce176c1b942bb80da09cc5588e87105d0a0e022864e81cf290c02290910c72039c5ab8b7305a2255212bc2ad00da171403881c103eb29cc44c41c19cda07020e7c1cf04ae0aec0e7827b0d82248a0e7cabb039e07d415d825d80e222620e7c1cf05760b3455d864900e2097443988cf129109762ad8fcd0fe23ec412e88bd06e20a0a166c1cf0c920aec0388cd516c6335c1c388bd012602d401b8c5104e6220c216893885770a14156c27b00d901e64448877111e01e444042a18d4a293a0e7c1cf00da09cc01b80711a5e350405a80990d390a162e2806c8507396462887d91a4109761428a830d6a0c4c17242579a7e2ddc1c48d2e84a71a24348854482f7124424f817a814b29740524251880a34ba125c24b04ae2d22124c55f0229016602c81cc848f364c60083ef1b1d09162fc820682ab00440aa4239889212741664147808a3362026cb25009a2da2095c71104c102ee194812a811302ec0a380bb04ae0222110cb91191a364c3e08cb88423103406e8f2a83eb2c9c5be8cd683cb0e042a241e39296078c5cd83851701078e1c583871ad5075e1e98d86838301c405b417b8922124c24e83c682c715fc3b0416183c215d435e4155801e05fc33541498aba172a090cb4d073901b603680af0242080405d8904824300041088c7880db2414036814881132dac1288c6c80db01b40448154815b01a4449406d80da16bc2dd813f0d62055436e80ad02c21a1414a89df1d2a04841918332815b08e40564161827e1ac42dd85c10c02017457e4155827e02ea0a4c1550dc1048e3358f2a82433cac008814881fb1b4414a84690d3501b607e890512b201b409182ef14262af41fb895481fb02bc5bb812101f905567c581d682473e2c09187d9028f1e145a541239f1601c40a3823904a2094c0918b9a828f2d2c12e8245192a317c091c55d154504860008211168a3b0c62840fd8fb2245c48480710b3e174469f40b98c262f12057c75b120902b65148b4a812b2414044c2ef12a901ce08e82ca80bb0c044b24053885e283a028c671080d00ce42d84bf0a2235c41f38bf08007000c042803301fa0c22001c033017202b402e805100660fac03981e3024202b402e80030b5e16ec0448397073200b404a8cbb1556072c0ec8409015e014c02284b71dd61fdc15e836d06b6151a029cdf70d7e0ddc5a880530e020ab415040af820237d455e8832812b02bc091807f8ff62572029c50717f5000e01980b9015a017400180518dae0ce2001c03307d603ec039805d00a602b46fb85af0b760e5c1cc802d160a00540e580af096a000c02284b71dd6014436a8137052a0ef2001cb051bee000c03f83ab02a901fe2dd86bf06ee0a0c35783bd14a21c0415085190e15014e0568399006600b40298101024201fc5828015106602547f68abc80bb)) (q (ReplayFast.packedGroup 6 0x3443ca80710c0a07ec1938aab148e00e41878a4d019e3cf4281816080ff0a0413382ed00e23fdc17a84a503fa39ec19189f51e4a01fc4ac88e512c6138c150407f80e239ec65d81fb15c23ccc44d8c071e8a0c4403f41fd80e23fdc56081fb15c217643ca80d1079628fc5cf841912d225641be89450e060a820b0c161028227f20bdc493092205ec16241c386ee01c4071839300720d3c0688371044201140e1814103fa201c555420d8e72083225cc55f069512d61eb8d5685030a0471d8455074625d44ac4427931210ac4c3439195360e440f04425884a109c4d1448788ee0d3a200c7bb0466161c25a417b82f61244200849288971cfc3598f1e888b01c44b5898b130e27b44c4440186e62a221e1d0751c22309a140c1072052041c5c589c703c6108c03889711311012e149804b05010a86038896712ca258c150895486e712742c286690d790a3e2e885cd0ab6320c2aa86ab0a2d0a2e4ec85f713b5032e0659026819f033c14580f10a7e150c35e828e86e32dac6368ca30f82344a1aec57506e50b663b89026858b2a242408af8835b14040d68032822b15a408a421f843e0b22050c0a107850ab629c8ab282c313a40b0423f96ba20945c7423d87d22afa10fc59d0c7106f639e8f75090e1c9a0d9c5570eb105fe62e8b170f21058647c84e313cd053e6a581bd15190506200835c824301e409083671076050473d87b515520b14393832f029e168c7dc82ad02fe0b6430e861f124904860a0814f0b46087c03c816103660cbc11f8e23154e048417d8a9905b60b640f086190c3a187c3ea880f15f60c9a090c5c5024106ce0d983210479087e0a7807906c205840a084ef06c2009408085b70b560bec16d821f0c32053400183710739087e10f82ac86e336f4273864e829f050403c836109de0584012810106c2000c32782fb029e0e72162cdff1c09048608c82f50c9a0cbc76c82c50f9a186c1908e8f088904060808120828301e4248865312a6193c70085c50b5616dc30c81411d82112c17d8003073a3b340a741618b820582177c895114a1a94177436987ba33c2177c8a1149e22920b0d007207501e603c816104e20bbc185836909720dc4357864686e3158c55686990e3e0dc225cc30b05de01e40b0827109721abc50044b988be0da418582ef00f20584135827106ee2ab41cd852506c616421b4c2ef00f205841388e4d00f2058418580b906d20bbc138839b12e60d8c25c436980f20be41b4856300f205841778045061609ac1bb88bf14721a6422f852700a6162a1b4c07902c2099418583688a1f40941804369808a23c417c883510ba02e2185c07902c209ac1328271046a0ddc1b4862d18da33ac18584fe85df01e417c85410a1e0bbc2928e390b051496293849f8e3a14c2177c50f0a820bbc6818ceb0c0a127c38e83dd1a1d127e05c849f0d590bbe03c859f0a1e150402282f50c0a39ec4ae813b0a4a158c388846915260bba292c0b90ff61c6429245418a820b4c22f807902c209ac03a8271046a0ddc2cf87d300a60e122cfc07902c209c41cd45418c0a143e03c816100ea09c43e9839a82c301e40b085c707490586287807906ee15042b18aad0e3e0e744e3816106c6167c34c83718a86199457b83708b3f22fc293845f0b2321b42c5c2350709058603c83a50a82143c1ce8aad0e220bd453d8a9102c1150628785410b0725cc05c45418a8201e41d285bf0b6638f41ce850f05ea39ec05c858b0b060d8c09d895d10da263a2c5c0b90e46122c2c1844b093a0bba2c1c34914f61d9c35e89f28a8f0d8c02845418a1e1812014cc3f1a4e357c0148d988a1f143c03c44dd912a137445241a5816e00d40d244dd96f622821b4c0790b8a202a0e7c96712c62dec4aa407980f2073c2e0843c85df14641774137833a04da175cee314fa0a9203cc00306d201e432481cf80060e920a7c7430dd20bac0a7880080f301e40e7856309621a5203cc00300f108a654182fa80f301e467281cf8ca216ac57682fa80f3000c03c417794e621ea03cc3a505f601e435d81ce80f30e9403c8541065e0bec324855b15c6314c57585e509ba21cc0bb82290366352450a422989623c9c2a38f4b16e220b411483110ff6160a2a3c8ef079105de19380b70dfa28bc50a40799e4e0e9432485f31b7a39fc2a38ae3016e179c0bb80788b072c6448640a583a602922a3c3a50a83192457185e70a320b7c0b145318e4602e2292c48102c1148637e82db0fc114462888a9c8497092c3a7407994e601e228ec6d71dbd144644e834e8a1f17141d244ff9a22328c2b9859089af0f1c68744cf899e234426b88da89eb028c3be44e989c213a2279caa512cd139e5548800899f138426788d48997132c4eb84e713cd132e26d84e113b50dd61ba839c881f171c37043cb879629c21f3c0710c05037606e8f8e86cf0c8c84240f18bd603c2189cc8310d50a7e1bb8746847f1cfc58a41338c1a183c3cd412986ce036205cc605069204cc11f80b911922cbc77883a4817304cc0948b2f069229ec30285f3027608fc19982ed05ea36ec19b819903aa02e43ed829f0ab60e9214fc6c3179e2a9a05cc2d301720a7c02283e6853f014c20784cb09e508fe2b28ef7062504ce73f813306660bb402989670be624144b1823f12c904ce73f8133165e014c567833305da) (ReplayFast.packedGroup 6 0x1794303811d8e460cca086c11d06fe0872048c5e50f620d2c79486070016123c27883c48097192404785ad15da17142ad81130c0e12c411d85d50bca179c35d82bb00b227bc07a85c5046a01c445e810d05c2340c6ba8d7f199632e4048804a81eb171420280f4821b171403882351a0635d46928c8d1afe332c048804b197209a41718b910092007441c810d187a1ec40d28a16811f06640478071084e056c0b685ab0ab6044c303823b0bce0b7c43988ee8333109c0d6808e82b7109c324808f0b563b441ac8071042605b41858a5b073224140cc815b0dd506b62e082fa82db023c0b681ad072617944bd8d030a5a10420d6c6490ab6023c2d5816d073201b42e08113045105b6047807100f2109a089c5e30dd9037e45e8d02811f023c2ad81130c0e037c28b87190de21c5c293816d1de63a4c73084930376002c0d6416d8ab6044c30380df0e2e149c74086f31bfa01c4189857d0de2023c042867703ea40e44bd88bd188605b2089c0710a323c4436a82c481bf156c11d83810f66173a047c4050a5a01c457380df075e29cc19d855b0b1a01b41768113011e3b1c761838116320cf44418887111222344bd841d0ea60a04442408f95ce023c036415b9cce0b740b1411380e22b9c03680df075e19242ad808f00da3c447618513063e2c640e9865d03862a6c19b408f8c92156c36a808e81bf15f42ad85cf00da1b54324808f85862752023c1e3008e291415080e6808f19dc2be86490ab60ddc06f85e7144e12042348359008e140406d84bf07f21cd427a4047a0ce19dc1bb8fcd077e2c6446c815b008e0e1c1f08b2a808f2ca46b38d23170235bc5f782030226011c2ab879d011e1f0c6ab89a505fa412a06fd06703c6312c33b807106ee037c12c8b1911b2056c58182931122312c0388a7301da00d45c082ff0f3a377c846823e83c719dc1bb824520ce087c06f8259163223640ad842903c5087e1bb86770afa19242ad8071144e087c5398fcd0fe2036c76b868e848b03d473a806c83c7078c32480711896156c33b857d06ee08044c9821f1606096458c88d90526091212cc0df0c92156c2be8459077e061c1b7826718e2127449a82e6848b18b418a421f944e120456284690ff622ca0adc1e30c9218b48338c4b0ab6163433b857d06a235745c8855905fe1e743d187a11bbe200c3df821f187a091453982b70526332c513848108d236346ca898f02b6110a122cfcd19960a4c4128d7f207217942578545090211a41ac8d8d1b2a263c1e1421f85fe1e746ef80710c5a087c53980351f9a332c1498825211a35fa10fc2ff0f421efc15c41e5859e143205ec2670179075e126875882b7195c4188cad0cfe1d2c0ad8464839f09645c141b984da39820c9c63b131105be135802882cf19ac733414592aa25644b48963059a224a099c1d71b4504860c9901682231c4c0f2410f9b961c9a07ac26d043d03c604280e6818f154c12240bd8abe2a8a046c9f5013e06e2033c2750005006e74f80f103c1001e0f887530a361afc24a86a3028a04844b280670856405c58d849b11fa25f405e8a1b103615c42a5846b0cae0e0c024859b0036043c3fa8813011a1db43bf884d00de386c65684e5018e42243cb87eb0fce001c6ec81671c1e0ed479140c78876142c3088eb320220e9c4ab83b712c20ecc1d88354811b043c00d85711bc6200c099879b2112383c1d880c707f5019e09089650d7e02bc03384370862107c44989591ea2256a033c12112ca1afc05782f112aa26b44a18613065a0bb40a286a3092a07c43a9851b0a16405c58d849b103620843dc882b0ef621140338eeb1125019e32d8613065a07c41578fc10186141414b80f701ea0a642eb8e8d0a92023403381110bfd04863a986bf02420bb41d680ae824305bc03888930ea625f40348121120905be038842d112504863a986bf028a0d5c4ac853900e2224c0f8851b1e6a256c2108709103e21641d682ed05ea23f44be816f039e19d4030895d042e04845af8276875b01c4449814506ae256479a895b0e12206c3fa851b092a108458d843b018a39b40b888e5135a250c19686171d1a0eb41d3816912c20edc4ab435780e2224c28d850b086601ac7fd83571d22020c17680af135a39b44a188e5065a030c7fe453980e2224c2c685c5143e2412298caa70a4b09f403645178aba1c442fd864903cb11a40f241798ede400c0bc45019f621f1a277c071024113a61338936883707247a440a59bee370c20d80a50ca1139e09d8c1e894b103c0364427800601b2212c5e50c410416001810486eb0dd41d243c1806a00bc083438d80fa01c420c436586ca000a025c57700950df66b18d5507ae357a1b8c3e913a10d4e31583c0862339746c9430584c22c4a162c08500d90a86131806c85031a8c1a9838c8443078416d854c843f098c13780e683fb100c5ed41c38fb221ec4818a0b16d5064616f822c831307ac055819082f719ac49b4161807a12e2014c029020d033e0f082df10bd00a60148e7680ff10942134029959a39dc083828105da01c403f85c703f60bd47a880291cf6034455580390bb205041ce8d03031201140bd402980fe3d4417a82810b6616fc2e3826704da01c42ec8d291c7600a418283211976087a014c0710c0a0ddc0678181036a05040e1896912c6138401440cf9c76)))) (q (q (ReplayFast.packedGroup 6 0xd2c326839905090c562e39026845f0ca4117431385c209d2185c275156e09f2002c0051ff90c06002876a85fb001441542798e2a0782033c06704f10b9e1738d0906d23462173c2e719d20f8c67642e787be1f12171c9631286224c282896485bb00544314231918a161c11882dd14fd09a6793813f0fb9091603685c70a4903ee07d8277048a09ea081c107020603541c6420b88e2082c1348c4882bf224c17182ed00e20eac73b831d12c604bc26f81e702be26a2171c2ed12c61fb4269423d8eaa2e1c2694133847a04ca16cc2d7118904ae2f283e72119045e0958a91022d04ae63382d8822f04ac08b42d99522157472b82d90a890b7e38e860485b3178c13042d19f3a01641d7424d849a081a11ec23d096a35b2099c1331ad10b3633786da858713e427d869685830e8c5a68242857f149c3d481b106c239fc30c80790aca419215dc04503610ae61b280711dd600a416c8b131ea20d4a15bc66b14c90aae038836500521742150c3a918710a7e1688e9e853b243c48a890b07fa245a134c46f04d1038622b801301c10a664a48899055e262214ac981130613544c2429395aa1c5428e42899cce1fa40b3428184ce023a106cc2f0b3210c4106425b8d3e01e2020c3410081062e7768025802a00920b6c18b02d9090e11a80030483323c121825b04823302121cb9b191e090c5ab426b8ab61b442d8851913be18020e5c1cb1b0a0f446cb42118c3a3f3c108426988da313a132c365020d096603e839500f1091635380fb00523a2211fc5c51e0108ee35283ea845311f44e4421f89121a5a10ec56104da1b5c76f8535095604420bec17d1d39086e3198d1a842703b4451420b88e211cc2378da4840709b472c41f5838a20747208ba483c7116c23b834f0016003415541cb87be0dc20d4c071035103f62ae80fc8387115413e41bb805a072a094c009025106de3468724836319440d7c0150c9d0316062816b075206243c787f510260fec39b8818835b187430c8071117a225c18541a580e229ec3028f9d034a14a40a041a98c0a179c73b832305121fc473e408f811e10f20d2c5650d0619c451a412d8aca41ca085c0151c0102c6085906d0259005e00b80b11641068e15e806c833f08d4001411d805a423206fc55b113e17241ad8c6680bf017c00a811d00e2194430e80450a4e037a08ec05f023a10142fe8e4f002a09dc13e834b0016002475e871d0e461c5c1948ed10ca23bb40cf829d05821eea0cfc6511dda0dac550411d833e13f427b805f0322005403886511016187408e88bd08062f620cfc191033201141de411d8ca2187414f405f80e2017c03c85fd0bf600540d1811d0e22094c1948b3500cd0476038805f00f204740cf41a3802a0e920cfc07100be01e4736805f08c2124c0388079002a3a3c298405f80be1f44293801500e2202c0cc861d14ce340a0ccc0150ca1017e02f81990bfa00541988eed033e246481e405f833217f400a805f033f202c1d1833104ca1a24105405f80be1f4a0ccc0150bfa0d0410a8377046a18b440583310d1231b468a8c1f09fe3dac3db419180e21f5a0b6c1bb11c9056e0d78dbc828b0f4c68741379eea2c3c14a41158912045208bc5630a2e119a082c0d3020904364fa8adb036d026e60f846f1a1d006e04d801a81b7036c7e740a5822e04da02cc05900fa01c473b81450aca0d043418767135629ec7898acd014a123c19289f3005232ec4e2845c814b40a408680a4828b016473b8acd0925043603e8107021a051403e802915b9051603e8071087a01b2086c07114f6016474087290afe156c03e8545021a01c44ff81070f2a03441e58400821b156c7408a9103c201c435887311d75029603e8524812301f4036405983f6281a025c96712c6001c4af404784362382015c73d0652064200ac08f0056005402585ad0b86156c0388113016e08ec35e8e7b096100ae047805904e201c45398892802b023c02c827104ce012c2d685c30c92156c2c68071008e133400a84810a8a289c74b85e50a320dcc250897b005614b41768144805729c40d180b6802b011c266864900e2023c2d6839f00b209c4176804b0b8617142ad858d021a15142f285e3002a129c2238145075e06c40488490802b01c42ad808f0b5a0164324839f0096171400a834b00122e7c052802a828b29cc177402b85da051200ac0710ab6023c2d6810d0a8a146425185e30bca289c0238649073e012c2e280910a5a111c2488dbb002a140c1db802b064e22f415f40158352067c00a410d8c92023c2d6839f0961011e293864900e2023c2d6839f00b209c402585c30b8a156c02384810a8a179428c8373094225ec45e8091021a3ca433b831b13010436224810d075e29cc2678d8e821b124c0d28a14812319242e18a9e808f192404785ad073e170c2e2855b008e2a7c04840478c92023c2d6839f0b8617142ad8f290d260c0404785c51e52016413880471301024624587b1091d0166296808f01ea012c04785ad0b86171432480710122043402c897b117a05c2086c0710ab6023c2d6811301221714324839f021a25ec45e8e6d0672074479e83c7132d04362ad808f0b5a044c11d83f90bce192404885c504b209cc7ae872f1bc902462ad808f0b8a192403885ad0bca151424084690122044c303831f021a371405b83e50ab6) (q (ReplayFast.packedGroup 6 0x81c07483a507aa01b4341812d00be382c29240e99a6a081c5f480e900c2163467a819319b1081e66c858d00c233d469a80ed008a064c04883a5034221a40498a66832709740c9412b806e04aa048c09100fa081c13e420fa0523502103c20717d20004743420780fa21ba0eec593205638f40098a62834f25544b3886112c900960128f2a833b06740d381dc83f314fc29d816283c7038c47880eb12ca26b421f895483b30e040b1416d81d605b2026c0eb02da11dc3ec804c839f1a0c63a8406839707ec73d8aaa835f12bc71241a18ff217643d480790aca05d432885271bee01143e881f90396307c27b843482eb149c2ec80150c0a13ec05b8ddd02ea05e416f85c70daa12940758399079105d600a8ad882e7159430185190c0a0d2453d8c4d0d06085c2a3817310da1abc73d80b702e905e624f860482eb29cc26e417385a63dfc28841678ab6159a0b1c5cf003e17220a7cae700d9052e31b821281eb187c776814b057a16a400f814f05d617bc36a86e501e9053e17b814b9dda170400f80710589041606180f71e0e185a075c0eb0c5a2e140fd8105120a36ac075c90501d609a40018045035e05fa075cb85014b01c44b240a1825e137c11e409f8f7a3232021c043046a000c120813f1631010e0ba8235000603ac49d8163065e052c0a7809f0a5a059c39f81730c46299415b81410142002402189ab014a09546358cd3183a33ec5ec86d705022ba428441678a5a08d40ba8163065e027c0a7893b000603ac0b381791db2050412a417982ce20146e98179056e0c3453f416782ce068415e409f829e370404f88c6829f053c73d82e48343076c0ec873f053e0a9a0a5c14b0f9a0ada0bcc6d918fa374c1184175866e07ec0758235000621d4449409f87160c8c04f8f05029f08b454681751189027e2f8809f061e0ada075c14f01d608d40b182f70dfe23ba0b1c235084d053e075823500064172075c0eb046a000c0838235040e0bdc07581fb066e053c0f181fb0511053e07581fb066e081c17b82350006090c0a781cf00ae016c0d08fd281d705e4075820705ee058c11a85c108723b64116824282c7081c17b8179046a000c0b189330485058e10382f702f208d400180450346253c32e86f7041e399c0b1800f1f85083e2c482a5065e0a7a0f1c2350006078c375420783c605e411a80031dd61ea4453824b0b8221b20f1c235027e08d474181790006090c7c584c7074105e6075828302f1073e532844b045505e60758235000605e477587a90fb236d45ca824b16ea073c09f8b9282f30bdc11a8003040e05e409f8c431d4238ec5c24179846a090c49d8b7e81d708d400180eb057605e479381e3040f14b420c41e396fe310c2ad82a282f308d477587a91b6a3c9c12540eb808a066407582f702f103ae296823500063bac19c833303aa0114075894f10da1814153820f049505e611a8349008a29ec21e8243045a29f40bc825a83970d1c32940f1803e01c42db855f01e106de00f8652835300741bb876d0536378c3cf82ff040e34bc29783931a6234d4024841506bd05e60d48f1e82a3007c13b410986da19940a8409b813633aa07acaf30519007e15d85c5002a007c6898d0f07d20fbc6758ae117b5007e07a810909d605e415d85c5002a344c3c58e0117b60f6c25c801f19f905e615d85b90b8a005470387451c023952084c2bb0b8a0054780842281eb0aec2dc85c5002a03d4703842281eb0aec07a85b90b8a005411a8d1317b631b43c583db07de008c65287b1047e33f4687879d0f4a307c22f81e30906200c3c18d0d02123452092c703018d042632b8e0f07fe386c257873a81c313dc45e409783960df2039c0971f8d01a615884370ea601a4179841b1fa9019e4a68d02802701cc73d80670e421c7c38a866706463eb443e8a21002603848278eeb05b6088408480450dcd019e390871f024a019c0db817900fa1f5c022804e82f3199c0bc9027024a0e9403341b78cce05e434c856b204e1c540db8525064608820dbc00304f2199c0bc86990ad6409c03982db062505e638a817907ee01ca0bcc067024a05e41d2806702f2102481641798cce0c5436b8f8b00060912092c6670e3e15a407081250592003407c41258cce0eac34c40678e3e1c840338715024a0fdc73d81b7008a052621a84e6824b019c3458e7b0e421c5438f81b70cce36e464882c90ede05e43fe800d00220d741a68125081a239421a82b3052904964728435052a0acc1b28bc880cf019c039c3232055019e039827905b60b84092855d0ad6019a092c07304f20b8416d871f024a03840388ac90509049633386990e420c8c5104073808a1c7c03980e10fae1e2a039c1250cce1c84039856b0d3219c410a8f6f16be002c00686450ec621e43994073824a01c456486670e2a1cc40a480730d220c8c33882cb0022369c11788e7008a0a744844073829201c4333835301aa01ca0a4c66701a601ce0fd832300e504963338e17024a3eb2070c66706460b1c0a482790e2a088407082e1050b2d7c03341498e4215a433382850ce2149c436861481c30a143338323168215a40a48e950ce22b9c07087210a4e0cbc18d41498cce0c8c16382cb001a1c541c082850ad20fdc13c822115920524170839913390c6e02988e8850b199c19182cb001a15a438a8ec10442) (ReplayFast.packedGroup 6 0x45e0388dbd016e005400f80eb0b1a01f44d884ef009e39fc28340ff80e203be58c817681db005400f80eb1a06372c3e7844f0822007c7e78f051f62102c72f817c80fb1e2c076807d00f2024468840ed802a344203ecd111a0603fc36b807d005e00540d0811680fb0e4c0764079805e01e202cc40d1f7a0d0c553402f9dd639dc0ab83ed0e464034017807d01de00a479380eb034e0164168868113ae23cc49384e3071d03be1dc807101dd069e0388eeb1cee069c38f847a834f3bac038807d005210f2080cf2b208e04020cec19d155103b62be80ec834b02dc50a415582aa08ba019c03304ae04ca0cdc19b1cf61334293892f09c224aa0cdc19b196624aa0cdc4e311c1065e21b84b30392292208fc11f097505ee1d1894c82eb340c043c08711e105ce2e08f0082cf005c0a9c06100e502ee0bd80ba828f007c10840c5882e0312069c5c101a504fe346883a8253007412641278026164a088c071057d043e2b4822880230044094410d90521512058c01f0c99022e04580b082071b84279408d811a043205dc2370175031626c80c481fb157408840f99e76229206dc10f0c9e1a2432f40d789be134c0fa851e8077007c09f402f80e22cba00dcdb51a05002e0178035020e035c005802f007603ac13e8273003e088c478400b805e00ec07580d704fa09cc2bf801f008a00f401a800b001208cc00d85bd06663fd40ea82a70b02036c0c185f117d5006e017803b01d6035c13e801f04e6085c3d4801a81b7059c5728b8c81af03ac02280d7003e194206bc03d006a002c06b80171cfe036c3c08fc909d6292a06dc0d70a4e005a06bc3c111e101ce039829881a7007c0a340a38b6203f2049c61f0c3618743968878810f03ac00b801f1015005e03b80eb05f2005c4ac807392ce078c449401781d60bd417c82ed002e01cc4b2808712ce255403b89630d4a224c3b98ebf07d5021e4b4829112ce1d3433c895512c6020c00d832b0d4a405c0cb8bb10ae6206c31787ab0dc60bf2039c07700a5005e075804505f20bd40498017042e099c326801b92aa259c4b189ed12c9005e07582f5008a005c04982f91cf60bb403b8589054a0aa47d8801b15961334039858d04e20bbc05b89f080e70d9c74e80451cf603ac326886d01462fac043807304ed028e0758b5f068a09da049c0450ade01dc03c856501d60bd417c8045044e099c2548e3d03c2024c76881730d79024e03c85650a86202c301401781d6011423480170e3e158c19b858903aa089c3ed4017808a03ac17c8ed305ea01dc049858904ce12a412f8893008a0cdc0ea82a701d616241138e7b00ee02dc79d801700160a1c05187b504a610d407c8302802f03ac0228589044e0cdc0e981d11cf601dc14880d304a610d409d8bb3176a2e9c00b82b481a714ec3778f8d03ba078439581bd08f201040934093808a11a40758e7b00ee1c84049801f04ce16fc2d98893054a3ec43828eb710da3c4c05b87411e76300a049c721008a09e419187151cf601dc07582f905ea011444980b71e76024c74e82a71e0a0a940ed80d702a612a41b983a2812721542b4822909861d046044077808a3c7c06980eb0e0e01c40cd81fb034a06a41bb806102ea07140d38419020601dc6f280db012617c430441c582e203aa0d4c04501d61c1c3ff8217033606944118444834b1ea4112806083373fdc0754193900e0d3a0bac0b300c301840ba816f9d121a9c0b7417580c241c4083406180c23fdc17b8043120901860c9806102e9064e038877105563bbc5648e7682eb14b4176817f02ea0bd413b82170326066c0d241a780e23cc420c41a580e2069a0cdc217088a01c457a8964832731b4296817f05da05d468880e316d618d467b8e3b038505d607580711226242448b891503e208320abc061020d03663bc86a9089a03620a5c0eb1a05051e1b28084825b15740b1412b8f160ef400a828e823b1224367821e81ff005404840ed8ab6058a074c4350b2902260308eea80df07140ab891080c314b4204807d00e201fc001806105ea020a000c00101fe34ba000c0890002051c3284001800201bc5bb8e4f01da03a40298d3481db06840764117839e21b2076cd4101d234d40378b77079a03b408e8d3281ff0cec0748d3500de2ddc41e83e1023a2fa2074c06f16ee01f407180891a7e34d40008cd901d2064a076c19b1a8103a60748e4f1a5d03a669a8e2b011301bc5bb808915ce34ba044c06f16ee0d9469a8e2f1a8200543d4805280df0224074820f0be601bc47f408980de34bc72880891a69024608b87710d0a14f2044c0911a7e00540378d2f18f2018404480e9070e125c1ee883d1a7a17944049035077501be66c80e9012234fc030806d046a007c69a80ed025a0ddc1c98d31009203fc63c801d0eb201bc2a98d410352069445140ff812234fc096839301d234d4030806d003e336400080ff1a8204ac0ba81a5008a132207fc0911a7e04b41c98d3100c201b41318ca90aee012466c80e91a6a03b411a8637157241fc663829101fd04b607480610dbe01b2074c12d01d23502096c061012234fc036801f1bba1d22074ccd9012234fc030806d003e34d4132814a81230244074858d00c21494096838904a104b666c8d37008a19344c440918b1a024469a80e91a82163466c8653029503a62c680611a6a))) (q (q (ReplayFast.packedGroup 6 0x39400240798112041a03ac0611dd501ce4bc81c70329017e09a851480530034014405b802e01b202ccc41183d015e35781088047357402f8023003a045402b8d951c3e117c242847f1b1e363432b805900b60ebc6c9867d10a61e9c5c58d951b2615441028c8c80b736546c6865718022d7c5428c8c80b31afc03a405780ae02f4039805880af005c6c98d911a06194c476401d9aba017c011837700ae016c00b858f095232345c88dcf1b2a00746c98d910a92340c329897102521e7c6ea85a10b4a14cc35f8125018e363c3808efb090a0a2a02dcd5d1b9e357402f80230206015e03c805b00ad01e65118c8d07322e4400e807904ce0034064811b1cce365469281e51b1901e61cc806d144632342e3811d07322e441c98d7500920ddc6ca81b301c6352453940258afe00942e54075954a01662af857f02c500f64bb8d02804735740118dcf1b29008e6ae805f00b215b403a811b002e00f46c88cb91a4a32346c9854b0ae62abc6c686590cea363c231870307ae2a041ff8d7f109a008c401879b180241d42ea81ae80eb005c08c8aaf0272091a02cc6751aba017c081803d955e00f40cd8d8e807b01d401e8ae715b900f6132803d0732016201ec0750abe00f44ce40758236163401e82ed002e06e4006814b0d6e32346ca8d931b1a007455784630f5e363a039c03d0b8212e202fcd5d182e340c0cf809e809f105c7c1404381860abc5244041815a241200dc3330a5a0bdc17c8e7701d6010c681804d0825003600680411cfd003600d83770082013c36b80170aba00340268965123a017c25b8073010e038c03a8637173a35b464b8a25198501d600b804f00360ddc0068041009a25942ae86d7123a017c25b8073010e2c6447280e302be0e12039cd1318da2dac65185f50f163e1c3ae405f80360e4c020804d12ca1b5c17686750b1a043c4b38963009604843bc863e801b006c02086d70aba296c1368a45202a013417d800d123a172c3d684ab043a3b7c065814d0af62c44322401b80821b5c026855d02c6273425d801b1f6207e42bc80fd009e005c0a988e519c2343c689818d07d2307c08a8cea80371b5c02f806100e6059c00d40738dae15740b182ad0976010400b80da80bf1b5c0fc855d02c615e425d80fd0a4d010636b855d0082047c0b1404180ea1c84293804100e6017c436817480bf010400b805f0c9d010603a8715009e01cc05b8e750dae005c2ae8e01052600b403c827908d20c1403e836301b20e7401e804080fb0bd457c4079802e38043908527008a130203ac04f0dae15740938695064e1994331866103c2011403a8629039a14b428184d680eb157436b86950cc619840f0852d00bf011402f407380e20a4c2d983650dae157402780170f2a041c0688a751fa601d439085d900e6409c7a881cb007210441ce848d06ea08e404b40738aba1b5c027836500e20a4c2d9879501a201d42ec868900e611a203ac1270d2a0c9c3308a47065e38ec1c84073808a340c0398e3b0c5221b2039c58d05720b8a027c6d700e6013c00f82c305da19d42c6896512ce258c215812080e7013c36b8073060e36f2039c6d7002e163427e84831dbe01c46de828316e201f2027c6d7002e36f473d8527158e011402782931c02017e2088d02809f36f436b8e7b158e011419081f70a4e157434b812700be005c039848902b6013a039c267003e1b5c73d8ac7008a157434a866513ee1a5c25d848d011a0d040ef8d03021a3cfc029405f8dae15740b18e7b097500d601a8dd080af015c0ce400f801e15fc1bb801500e6017c096861900cd01ce00f800f06ee01d4761855f00e6193a03ac01f01d6003c2bf807106ee16d46e4881701a6068c30f8ccd00e6340c004834d0c3a0382039c01f06ee2c2c64e8676801f01c4007801f06ee0214570807280cf3724130400f80ce005c1bb864f1c0201d4007817305a603ba007c0d30c320ddc33b8aff001e2a3a03ac01706ee193c30d801f02c6157c075878a80e703ac6254067802a0ddc32787cf0c32186c02f86dd1b960ddc07881d880bf277c09640519e9e09e200bc051002e14b40d882bb0c3a019a028c075002e014408881b1057606b46814051802e01d403c8b5f0aca017c1a7807b02a2002417a81b103161eea00bc7f900a205d400b807900a22d7c34185650ff201d4436834918ea044c0e780dd08160e4c12c80cf04ed005e03a87f905f20144262801700e501d6296814b011e014402980750c3a104203ac0510ca2014a028c02f00c100b6296836500ea02dc597807500a2000c0168ae706ca09c405a8099012e02440da8e9a81230d9405b407581fe000c13880750b8e16f404880df15ce285a06fc5e5030501d6573836501fe0f940bc80de80a30d94436842f072e014403a80ff95ce12f2028c0511ab101d61b2886d085e0e5c00180751e9606ea028c53b0a86179402840ef803e042c4a6814a81db1b54372404d80e236f405b80ed003e03ac0268f010255013600a8dcb00e236f405b80ed003e03fc573855f0696058407786d7009903fe0388dbd016e03b400f80eb025503be076855f03b103b673a8dbd01da007c03885ab0b6e170405b811715ce110407f834101de007c0758d03002a08b416b81470822149c24184870ead03fe08b801f15ce01c46de80b70b6e39d4076810101fd) (ReplayFast.packedGroup 6 0x24001806c80130e9c04c80eb00123bb4012400981320e9c6f780eb0012394c0fb802710e60092013c099012602ec09185ed1dd1002601380991bde03ac1d380090c3e0092004c00901321944026832701da148417d4027813203ac1d38a41004b250c4ad803b008207bc20b81048047030407b40038132000a00dc0610382008c6de401382ba14dc24c400d810a30ca005c00d00161c9c00d8dd2801b1a343458025002600b4005800d161e1cac09b80a30de2390c2be80eb00ae0c240a2824917fe05b2006c02d0da209e4028800d004e00a43d4804500da171c2a7402d805200b42928029009e00b43468e7b05f203ac0bf8047183d00b63458215006e00fc00983e480531a1434580291d821024016902c80531a3480d802f005228b436986f10016004c019402f8d1a028c001402980260094342868d08a600a4075901b028a3a9404d4029805239ec346813b001601cc02c896480531a1434583308027004c390868d1cf604ec6158e7b0d1a10d2009c013004339ec47240139cf61a3409d86850d16016c7608e950ce2182c38e84cd004a19d409781e9002600bc0188035019a00840a0803d0a3e1d5440d84750fea0cec46683fa804300c42768d5b054200a2009c1e9004a04bc342868b00b63b0474a8671099a004c2768067018601bc1578021139e05ac03880ab0f260622010c68b0d0a016c3388e95004a04bc27680671d8201bc3898721099a0abc06280210eea1ddc3dc8e41052e062413f816502d20c644e0406f93a603144f140138d0a1a2c02d8ec112ca1a2c342805b0ce23b040a08025025e39ec346813b1d2a133403782f9185201144b181e9025e147c3aa8197104e004c0ac8185003e250a037c68b0d0a19c47608141004a3a543058721099a03ac037812f0eaa02ac009406f81d626d44dc892b043223ec4de877505ee1ee419a884703a6085c1744067936603144d7405b8e421c4c5168332809f1a3436740278d0a1a2c760806706610096346895c804307ac027401d83da035a00bc0210115003e000813c80170234000c0971cf6007400a800b001e02040298061002e000400a8c01012202242128ddd106d007604b8e7b0016003c00a808f0d06018404083d88017016c005800f002e103c34680968027219c0e3845080172574009800f002e0094013806f00160cec047801d11d101be0758017081e005403b400b802603ac0078017004a103c03a806f0016082a03ac00f002a0202013c01301d6003c00b8025081e005403d8077004e0204037c50f0415009e00b800106ee0cec0478f9d15ce0e545af8c8d003a364441b8d75004e093a012c07d012d004e681808f001e005400b8605069239ec03083c9077a17946ee878d0101003e04b80151cf6003c03f82dd00c22564600896517460222007c017002600940078015059a1abc0c3806f0aca19b404e4025802639ec00a80170be61634135855b0b6201fc3b38ddd00c225946008a5511ca01d479d8cdb03da138c50c8030802700540758012801f09d4007827a803f0cb406183008023027c058801f029e16dc00f80150e1e18740088003003e0094073403992c627ec4a14023804601840da801701d6029429380868047005c0118061036a0b9a011c061007202b42af81931a06008c20880b1802e3802056c061036a06ac681809f0a56014a052c01f0fb9004e00984c4811f004c047404180260102043c013010d024600981a48113004c07c408580263d0a040c01302f101e600988f080ef004c05c40538026014a03ac013026101c600984ac80c3004c05b4055802622ea024c013115d00f600988b68077004c4494035802622a2018c013116100be00988b88053004c45a40238982004e0188eeb0112004c01480790bb200bc011894d1c760bd4104903d01f5004e7758079006a080c0448e3b03f6004c3ca8123163100d67758061011238ec1608012806303540448d2880271764011808900e2004c694402b8eaa137c764881480270354471400f806202240408055010a09bc4ac8b5f06f10026015800f06660ce400981d30012109c00a801f04fa024480387ee80130ce40e9801500762d7c59b8f8b01623a6476c900701ce00244b6402b802a003c00687dd1cf6193430d861904a60522007c09f001e007c213400f802a003c6e58724801f00d4007871b0076007c30f80f503c23b4c274803c801f00d438d832f003e39ec00a8367001e01242db815505b202ec015833f06f5012601d801f007b000c58c8904801f007c075800f1cf6064403881fc806b0134199402f804602240bd4023805e008c00b80a50112052c014803d004602240b78106805f00d42a9802f0402008c00b80a5011201c4071814b1a0601d403b81bf11da0ddc0eb8049038635da01ac023002e364a017c023011200a40a540238112041c0568023011201d401788e9006a29da056c02300ea00bc18840238046022447440238676008c059408f802a023a048c0150122007c702830a813f00543294099802a06da04bc0150c09013e055804e8123007c76c4015812e005404881a10821025e30e8198802b0054048808d1bf62532048c2bb1a05016e001805a811f181402981a105a63ca2046c0170f5101f600b83f480e7282421a406f86f20e6c4ac40058a462074720881f0f1201ac037807302ba)) (q (ReplayFast.packedGroup 5 0x1c034800500d6002c4aa8b7b042e0034148875f1f6227e44ad400d8006002400e89630002259c005895505e228ec0a1803b000a018c73c882703e600344a18039002e007a005c00312c600ec000896700d22414025801d1cf2206c3dc89ad05ea176c4a180151f4900160018963007600044b38069120a00740048043010626b44a14001800225a400d80048003004447289630076000c00e8e79103a3904006895d000204fc0058961063a02144f4400592c600ec001801d1cf2208442280090eaa3f044a1801111ca2074420881f0f9607cc000899b12ae003c5158ff505f226b418e81d51a262554268870d008a0cac0a189610cea1f8420782d5000a2562007c01111ca258c01d8003003a39e441088450ef6207c408878903e61d5400480eb120a0104321864100be003c47d80f30e72183c306858d0b2e19d40e480bf01523934009895e8023258c01d8003003a39e4410884503e61d54004818103ee004400c89691fea010400d864100be163433a84c71c9a02544be895e803b00744b18e7b0041004600480eb002200545048022803b00744b14023935a05c2010c4e112d1007627188e4801b007448289630076000c006806912cd0036010801d001a23944b180030eaa002474d831700820bb47b089548043258c0108003007639e440e8841001a239418e8e7b064225a42e98956803b00744a1800d11ca258c5048e7b135a259c4b480a712a9008626d8962803b0034010801d08be132a00ec00d12c6000c3aa800916aa208442288e5007600947e0401980160c94472400d803200344b381810006258c005831d010a00aa00cc03b0302117c4b181ed0006002426f8f53103a1fcc2838969000202ac2fb83f307e20cec1d38132801f0194011400d801a258c35f84df0302003c1768003067200ec0428955015e269c01c400f801a258c0f680030012137c7a9881f10b206040078085120a01842cd801901d62f4200cc18100c200640088bde8033163436687390022063a007c18108be003c17a80e8801f000c0048963009202ac050400d92c61afc00184df0302117c000800d001e1a5c28380190d8a086c6d64019801e258c0f68009208a0154055801c801f258c0f680030012137c7a9881f10b20bc411d86750302117c007831d03cd0036001896303da002426f8f53103e216435282cf0302117c3aa80011ee2006417686750cf626fc0138367063a00344ab40098a5a0022013ca0503fe003a012ce7b0035000e00189648037000c02e4015800601e2008c003010d00260298003813203ac001801b002a0f3a001c0091bf6000a004c52d0006004407740038132) (ReplayFast.packedGroup 0 0x29680030012258c01d801d1cf2206c3fa800112ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25334 : (runProg 6 (evenMask 217) (s25334,get4 s25334 0) p25334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h44 h76 h86 h88 h90 h96 h102 h104 h108 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4257 u22 22) u26 26) u86 86) u90 90)
  have u81 := (R (R (R (R Z4258 u22 22) u26 26) u86 86) u90 90)
  have u33 := (R (R (R (R Z4259 u22 22) u26 26) u86 86) u90 90)
  have u97 := (R (R (R (R Z4260 u22 22) u26 26) u86 86) u90 90)
  have u12 := (R (R (R (R (R Z4938 u22 22) u26 26) u76 76) u86 86) u90 90)
  have u38 := (R (R (R (R (R Z5331 u22 22) u26 26) u86 86) u90 90) u102 102)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s25334 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,Z5783,Z864,Z864⟩,⟨Z2016,(R (R (R Z7017 u44 44) u104 104) u108 108),Z2016,Z2016⟩,(R Z2801 u86 86)⟩,⟨⟨(R Z189 u76 76),Z4772,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z6215 u44 44) u108 108),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2172,Z7249,Z2172,Z2172⟩,(R Z2990 u26 26)⟩,⟨⟨(R Z401 u104 104),Z5186,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1466,Z6663,Z1466,Z1466⟩,⟨(R Z2396 u102 102),(R Z7544 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3177⟩,⟨⟨Z671,(R (R Z5375 u22 22) u86 86),Z671,Z671⟩,⟨Z1825,(R (R Z6843 u44 44) u108 108),Z1825,Z1825⟩,⟨(R u113 Z2632 113),(R Z7799 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z941 u17 17),Z5959,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2039,(R Z7091 u88 88),Z2039,Z2039⟩,(R u127 Z2846 127)⟩,⟨⟨(R u65 Z238 65),(R (R Z4795 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1174,(R Z6368 u88 88),Z1174,Z1174⟩,⟨Z2231,(R (R Z7313 u88 88) u104 104),Z2231,Z2231⟩,(R u63 Z3023 63)⟩,⟨⟨(R u65 Z449 65),(R (R Z5222 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1529 96),Z6713,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R Z2477 u44 44),(R (R Z7573 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3222⟩,⟨⟨Z705,(R (R Z5411 u22 22) u86 86),Z705,Z705⟩,⟨(R Z1868 u108 108),Z6879,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2670,(R (R Z7836 u44 44) u108 108),Z2670,Z2670⟩,Z3491⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,⟨Z976,Z6035,Z976,Z976⟩,⟨(R Z2104 u33 33),(R Z7155 u104 104),(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z2882⟩,⟨⟨(R u15 Z305 15),Z4864,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1274,(R (R Z6552 u44 44) u108 108),Z1274,Z1274⟩,⟨Z2339,(R (R Z7389 u44 44) u108 108),Z2339,Z2339⟩,Z3080⟩,⟨⟨Z512,Z5307,Z512,Z512⟩,⟨Z1753,Z6749,Z1753,Z1753⟩,⟨(R u113 Z2531 113),(R (R Z7680 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z728 15),(R (R Z5527 u26 26) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6914,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,Z2690,Z3550⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨Z999,Z6103,Z999,Z999⟩,⟨Z2141,Z7185,Z2141,Z2141⟩,(R u113 Z2940 113)⟩,⟨⟨Z349,(R (R Z5059 u26 26) u90 90),Z349,Z349⟩,⟨Z1382,Z6608,Z1382,Z1382⟩,⟨(R u38 Z2362 38),(R (R (R Z7517 u44 44) u88 88) u108 108),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R (R u12 Z590 12) u44 44),(R (R (R (R Z5335 u22 22) u26 26) u86 86) u90 90),(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨(R Z1789 u33 33),Z6791,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2571 113),(R Z7751 u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3324⟩,⟨⟨(R u79 Z753 79),(R (R Z5577 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1937 38),(R Z6957 u88 88),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u113 Z2727 113),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z888 u17 17) u26 26),Z5828,(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨(R Z2025 u104 104),(R (R Z7027 u44 44) u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R (R Z2805 u86 86) u102 102)⟩,⟨⟨Z194,Z4780,Z194,Z194⟩,⟨(R (R Z1071 u81 81) u86 86),Z6223,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2182,(R Z7265 u104 104),Z2182,Z2182⟩,Z2997⟩,⟨⟨Z406,(R (R Z5198 u22 22) u86 86),Z406,Z406⟩,⟨Z1479,(R (R Z6675 u44 44) u108 108),Z1479,Z1479⟩,⟨Z2401,(R (R Z7550 u88 88) u104 104),Z2401,Z2401⟩,Z3200⟩,⟨⟨Z688,(R (R Z5379 u22 22) u86 86),Z688,Z688⟩,⟨Z1834,(R (R Z6851 u44 44) u108 108),Z1834,Z1834⟩,⟨(R u113 Z2636 113),(R (R Z7810 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z960,(R Z5975 u88 88),Z960,Z960⟩,⟨(R u38 Z2043 38),(R (R Z7113 u44 44) u108 108),(R u38 Z2043 38),(R u38 Z2043 38)⟩,(R u127 Z2852 127)⟩,⟨⟨Z258,(R (R Z4799 u26 26) u90 90),Z258,Z258⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z6379 u88 88),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R Z2238 u108 108),(R (R Z7338 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3037 63)⟩,⟨⟨Z459,(R (R Z5229 u26 26) u90 90),Z459,Z459⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6721,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R Z7638 u44 44) u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,(R Z3226 u128 128)⟩,⟨⟨Z710,(R (R Z5415 u22 22) u86 86),Z710,Z710⟩,⟨(R u38 Z1873 38),(R Z6887 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2678,(R (R Z7847 u44 44) u108 108),Z2678,Z2678⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z980,Z6067,Z980,Z980⟩,⟨Z2110,(R (R Z7163 u44 44) u108 108),Z2110,Z2110⟩,Z2886⟩,⟨⟨(R u15 Z317 15),Z4879,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6564,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2345,(R (R Z7448 u44 44) u108 108),Z2345,Z2345⟩,(R Z3094 u44 44)⟩,⟨⟨(R u15 Z531 15),(R (R Z5317 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1760 u97 97) u102 102),(R Z6757 u104 104),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u49 Z2542 49),(R Z7715 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩,⟨⟨(R u15 Z735 15),(R (R Z5550 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1925 38),Z6930,(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z2694,Z3572⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3875,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1006,Z6147,Z1006,Z1006⟩,⟨Z2145,(R Z7205 u88 88),Z2145,Z2145⟩,(R u113 Z2952 113)⟩,⟨⟨Z366,(R (R Z5080 u22 22) u86 86),Z366,Z366⟩,⟨(R Z1392 u95 95),Z6619,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u38 Z2368 38),(R (R Z7524 u88 88) u104 104),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u15 Z621 15),(R (R (R (R Z5339 u22 22) u26 26) u86 86) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1799,(R Z6800 u88 88),Z1799,Z1799⟩,⟨(R u113 Z2575 113),(R (R Z7759 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3328⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5762,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u38 Z1941 38),(R (R Z6977 u44 44) u108 108),(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u113 Z2738 113),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z912 u81 81) u86 86) u90 90),Z5843,(R (R (R Z912 u81 81) u86 86) u90 90),(R (R (R Z912 u81 81) u86 86) u90 90)⟩,⟨(R u38 Z2031 38),Z7034,(R u38 Z2031 38),(R u38 Z2031 38)⟩,(R u63 Z2814 63)⟩,⟨⟨(R u1 Z213 1),(R (R Z4784 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1129,Z6264,Z1129,Z1129⟩,⟨(R Z2186 u108 108),(R Z7276 u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3008⟩,⟨⟨(R u1 Z424 1),(R (R Z5203 u22 22) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1483,(R (R Z6683 u44 44) u108 108),Z1483,Z1483⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7558 u44 44) u88 88) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3208⟩,⟨⟨Z693,(R (R Z5393 u22 22) u86 86),Z693,Z693⟩,⟨(R Z1844 u44 44),(R (R (R Z6864 u44 44) u104 104) u108 108),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2656,(R (R (R Z7824 u44 44) u104 104) u108 108),Z2656,Z2656⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z967 u81 81),Z6000,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2047,(R (R Z7132 u44 44) u108 108),Z2047,Z2047⟩,Z2871⟩,⟨⟨(R Z294 u86 86),(R (R Z4818 u26 26) u90 90),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1201,(R Z6388 u88 88),Z1201,Z1201⟩,⟨Z2300,Z7359,Z2300,Z2300⟩,(R u127 Z3051 127)⟩,⟨⟨(R Z484 u26 26),Z5244,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z6731,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u49 Z2510 49),(R (R Z7655 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3233 63)⟩,⟨⟨Z715,(R (R Z5424 u26 26) u90 90),Z715,Z715⟩,⟨Z1885,(R (R Z6896 u44 44) u108 108),Z1885,Z1885⟩,Z2682,Z3517⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3848,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z984,(R (R Z6083 u44 44) u108 108),Z984,Z984⟩,⟨Z2116,Z7170,Z2116,Z2116⟩,(R (R (R Z2910 u88 88) u104 104) u128 128)⟩,⟨⟨(R u79 Z331 79),Z4894,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1343,Z6579,Z1343,Z1343⟩,⟨Z2351,(R (R Z7479 u44 44) u108 108),Z2351,Z2351⟩,Z3099⟩,⟨⟨(R u79 Z556 79),(R (R Z5325 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1765,(R Z6765 u88 88),Z1765,Z1765⟩,⟨(R u49 Z2546 49),Z7738,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z742 79),(R (R Z5562 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1929 38),(R Z6947 u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,Z2698,Z3591⟩⟩,⟨⟨⟨Z173,Z3882,Z173,Z173⟩,⟨Z1016,Z6163,Z1016,Z1016⟩,⟨Z2155,(R Z7212 u88 88),Z2155,Z2155⟩,(R u113 Z2958 113)⟩,⟨⟨Z375,(R (R Z5087 u22 22) u86 86),Z375,Z375⟩,⟨(R u12 Z1404 12),(R (R (R Z6635 u44 44) u104 104) u108 108),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2380,(R Z7529 u88 88),Z2380,Z2380⟩,(R u127 Z3153 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z5346 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1814 u97 97),(R Z6804 u88 88),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u49 Z2597 49),Z7764,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3357⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z5767,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u38 Z1948 38),Z6997,(R u38 Z1948 38),(R u38 Z1948 38)⟩,(R u113 Z2745 113),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z922,Z5863,Z922,Z922⟩,⟨Z2035,(R Z7084 u88 88),Z2035,Z2035⟩,(R u127 Z2834 127)⟩,⟨⟨(R u65 Z227 65),(R (R Z4789 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1154,(R (R Z6331 u44 44) u108 108),Z1154,Z1154⟩,⟨(R Z2212 u44 44),(R (R Z7286 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3015 u90 90)⟩,⟨⟨(R u65 Z440 65),(R (R Z5207 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1497 u95 95),Z6691,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7562 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3212⟩,⟨⟨Z697,(R (R Z5404 u22 22) u86 86),Z697,Z697⟩,⟨Z1860,(R (R Z6874 u44 44) u108 108),Z1860,Z1860⟩,⟨Z2664,(R Z7829 u104 104),Z2664,Z2664⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z972,Z6023,Z972,Z972⟩,⟨Z2055,(R (R Z7147 u44 44) u108 108),Z2055,Z2055⟩,Z2877⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4823 u26 26) u90 90),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z1208 u22 22) u32 32),Z6536,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2328,(R (R (R Z7378 u44 44) u104 104) u108 108),Z2328,Z2328⟩,(R u127 Z3062 127)⟩,⟨⟨(R Z507 u76 76),Z5273,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z6740,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R u113 Z2525 113),(R Z7671 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3241 63)⟩,⟨⟨Z719,Z5484,Z719,Z719⟩,⟨Z1911,(R Z6903 u88 88),Z1911,Z1911⟩,Z2686,Z3536⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z988,Z6091,Z988,Z988⟩,⟨(R Z2133 u97 97),Z7178,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u49 Z2921 49)⟩,⟨⟨(R u79 Z341 79),Z4899,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,Z6588,Z1370,Z1370⟩,⟨(R u38 Z2357 38),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R (R Z3118 u108 108) u128 128)⟩,⟨⟨(R u12 Z573 12),(R (R (R (R Z5330 u22 22) u26 26) u86 86) u90 90),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1785,Z6776,Z1785,Z1785⟩,⟨(R u49 Z2551 49),Z7744,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3318⟩,⟨⟨(R u79 Z747 79),(R (R Z5569 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1933 38),(R (R Z6952 u88 88) u104 104),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u49 Z2706 49),Z3633⟩⟩,⟨⟨⟨Z180,(R (R Z4752 u22 22) u86 86),Z180,Z180⟩,⟨Z1020,Z6199,Z1020,Z1020⟩,⟨Z2168,(R (R Z7233 u44 44) u108 108),Z2168,Z2168⟩,Z2976⟩,⟨⟨Z379,(R (R Z5114 u26 26) u90 90),Z379,Z379⟩,⟨(R u96 Z1438 96),(R Z6648 u104 104),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2387,(R Z7536 u88 88),Z2387,Z2387⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z5356 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1819,Z6826,Z1819,Z1819⟩,⟨(R u113 Z2621 113),(R Z7780 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3394⟩,⟨⟨(R u79 Z788 79),Z5776,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1984,(R (R Z7011 u44 44) u108 108),Z1984,Z1984⟩,(R Z2775 u22 22),Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3697,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z885 u17 17) u22 22) u26 26),Z5785,(R (R (R Z885 u17 17) u22 22) u26 26),(R (R (R Z885 u17 17) u22 22) u26 26)⟩,⟨Z2019,(R Z7018 u104 104),Z2019,Z2019⟩,(R (R Z2802 u86 86) u102 102)⟩,⟨⟨(R Z191 u76 76),Z4774,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z6216 u44 44) u108 108),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2179,(R Z7250 u104 104),Z2179,Z2179⟩,(R Z2991 u26 26)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5193 u22 22) u86 86),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1470,Z6667,Z1470,Z1470⟩,⟨(R Z2398 u102 102),(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3194⟩,⟨⟨Z676,(R (R Z5376 u22 22) u86 86),Z676,Z676⟩,⟨Z1828,Z6845,Z1828,Z1828⟩,⟨(R u113 Z2633 113),(R Z7800 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z948,Z5960,Z948,Z948⟩,⟨Z2040,(R Z7093 u88 88),Z2040,Z2040⟩,(R u127 Z2847 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z4796 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z6371 u88 88),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2235,(R (R (R Z7315 u44 44) u88 88) u108 108),Z2235,Z2235⟩,(R u63 Z3024 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z5225 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1530 96),Z6714,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2478,(R (R Z7592 u44 44) u108 108),Z2478,Z2478⟩,Z3223⟩,⟨⟨Z706,(R (R Z5412 u22 22) u86 86),Z706,Z706⟩,⟨(R (R Z1869 u104 104) u108 108),Z6881,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2671,(R (R Z7844 u44 44) u108 108),Z2671,Z2671⟩,Z3493⟩⟩,⟨⟨⟨Z88,Z3828,Z88,Z88⟩,⟨Z977,Z6036,Z977,Z977⟩,⟨(R Z2107 u33 33),(R Z7156 u104 104),(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z2883⟩,⟨⟨(R u15 Z308 15),Z4865,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1277,Z6555,Z1277,Z1277⟩,⟨Z2342,(R (R Z7390 u44 44) u108 108),Z2342,Z2342⟩,Z3082⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R (R (R Z5313 u22 22) u26 26) u86 86) u90 90),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1754,(R Z6750 u88 88),Z1754,Z1754⟩,⟨(R u113 Z2534 113),(R (R Z7681 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z730 15),(R (R Z5544 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6918 u88 88),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,Z2691,Z3553⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3868,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1000,Z6132,Z1000,Z1000⟩,⟨Z2142,Z7186,Z2142,Z2142⟩,(R u113 Z2943 113)⟩,⟨⟨Z353,(R (R Z5073 u22 22) u86 86),Z353,Z353⟩,⟨Z1387,(R (R Z6611 u44 44) u108 108),Z1387,Z1387⟩,⟨(R u38 Z2363 38),(R Z7518 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u63 Z3125 63)⟩,⟨⟨(R (R u12 Z591 12) u44 44),(R (R (R (R Z5336 u22 22) u26 26) u86 86) u90 90),(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,⟨Z1796,(R Z6794 u88 88),Z1796,Z1796⟩,⟨(R u113 Z2572 113),(R Z7752 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3325⟩,⟨⟨(R u79 Z755 79),(R (R Z5578 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1938 38),Z6972,(R u38 Z1938 38),(R u38 Z1938 38)⟩,(R u113 Z2731 113),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),Z5834,(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨(R Z2027 u104 104),(R (R Z7029 u44 44) u108 108),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z2806⟩,⟨⟨(R u1 Z199 1),Z4781,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z6227,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2183 u108 108),Z7269,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3002⟩,⟨⟨(R u1 Z411 1),(R (R Z5200 u22 22) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1480,(R (R Z6676 u44 44) u108 108),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7551 u88 88) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3201⟩,⟨⟨Z689,(R (R Z5380 u22 22) u86 86),Z689,Z689⟩,⟨Z1837,Z6853,Z1837,Z1837⟩,⟨Z2645,Z7813,Z2645,Z2645⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z964 u81 81),Z5991,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u38 Z2044 38),(R (R Z7123 u44 44) u108 108),(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z2855⟩,⟨⟨(R u38 Z262 38),Z4805,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1188,(R (R (R Z6383 u44 44) u88 88) u108 108),Z1188,Z1188⟩,⟨(R Z2240 u108 108),Z7340,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3045 127)⟩,⟨⟨(R u12 Z460 12),(R (R Z5231 u26 26) u90 90),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6726 u44 44) u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2504 u104 104) u128 128),Z7644,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,(R Z3227 u128 128)⟩,⟨⟨Z711,(R (R Z5416 u22 22) u86 86),Z711,Z711⟩,⟨(R u38 Z1874 38),Z6891,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2679,(R (R Z7848 u44 44) u108 108),Z2679,Z2679⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3832,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z981,Z6071,Z981,Z981⟩,⟨Z2112,(R (R Z7164 u44 44) u108 108),Z2112,Z2112⟩,(R (R Z2906 u104 104) u128 128)⟩,⟨⟨(R u15 Z318 15),Z4880,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6568,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2347,(R (R (R Z7469 u44 44) u104 104) u108 108),Z2347,Z2347⟩,(R Z3095 u44 44)⟩,⟨⟨(R u79 Z550 79),(R (R Z5320 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z6759 u44 44) u108 108),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u49 Z2543 49),(R Z7716 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z737 15),(R (R Z5559 u26 26) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1926 38),(R (R Z6941 u44 44) u108 108),(R u38 Z1926 38),(R u38 Z1926 38)⟩,Z2695,Z3575⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3878,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1010,(R (R Z6151 u44 44) u108 108),Z1010,Z1010⟩,⟨Z2146,(R (R Z7208 u88 88) u104 104),Z2146,Z2146⟩,(R u113 Z2953 113)⟩,⟨⟨Z369,(R (R Z5084 u22 22) u86 86),Z369,Z369⟩,⟨(R Z1393 u95 95),Z6623,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2375,(R (R (R Z7526 u44 44) u88 88) u108 108),Z2375,Z2375⟩,(R u63 Z3140 63)⟩,⟨⟨(R u15 Z622 15),(R (R Z5342 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1808,(R (R (R Z6801 u44 44) u88 88) u108 108),Z1808,Z1808⟩,⟨(R u113 Z2576 113),(R (R Z7760 u44 44) u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3345⟩,⟨⟨(R u15 Z760 15),Z5764,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1942 38),Z6993,(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u113 Z2739 113),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z914 u81 81) u90 90),Z5847,(R (R Z914 u81 81) u90 90),(R (R Z914 u81 81) u90 90)⟩,⟨(R u38 Z2032 38),Z7035,(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R u63 Z2815 63)⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z4785 u22 22) u26 26) u86 86) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1130,(R (R Z6276 u44 44) u108 108),Z1130,Z1130⟩,⟨(R Z2188 u108 108),(R Z7277 u104 104),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3012⟩,⟨⟨(R u1 Z426 1),(R (R Z5204 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1491,(R (R Z6684 u44 44) u108 108),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3209⟩,⟨⟨Z694,(R (R Z5395 u22 22) u86 86),Z694,Z694⟩,⟨Z1847,(R Z6866 u104 104),Z1847,Z1847⟩,⟨Z2657,(R (R (R Z7825 u44 44) u104 104) u108 108),Z2657,Z2657⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z969 u81 81),Z6008,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2048,Z7135,Z2048,Z2048⟩,Z2872⟩,⟨⟨(R Z295 u102 102),(R (R Z4819 u26 26) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z6395 u88 88),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2315,Z7360,Z2315,Z2315⟩,(R u127 Z3056 127)⟩,⟨⟨Z492,Z5248,Z492,Z492⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),Z6733,(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨(R u49 Z2514 49),(R (R Z7662 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3234 63)⟩,⟨⟨Z716,(R (R Z5426 u26 26) u90 90),Z716,Z716⟩,⟨Z1886,Z6898,Z1886,Z1886⟩,Z2683,Z3519⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3849,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z985,(R (R Z6084 u44 44) u108 108),Z985,Z985⟩,⟨Z2121,Z7172,Z2121,Z2121⟩,(R (R (R Z2911 u88 88) u104 104) u128 128)⟩,⟨⟨(R u79 Z334 79),Z4895,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1364,(R (R Z6583 u44 44) u108 108),Z1364,Z1364⟩,⟨Z2352,(R (R Z7494 u88 88) u104 104),Z2352,Z2352⟩,Z3101⟩,⟨⟨(R u79 Z557 79),(R (R Z5326 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1770,Z6767,Z1770,Z1770⟩,⟨(R u49 Z2548 49),Z7739,(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z743 79),(R (R Z5563 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1930 38),(R Z6948 u88 88),(R u38 Z1930 38),(R u38 Z1930 38)⟩,Z2699,Z3613⟩⟩,⟨⟨⟨Z174,Z3884,Z174,Z174⟩,⟨(R Z1017 u88 88),Z6164,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2156,(R Z7213 u88 88),Z2156,Z2156⟩,Z2961⟩,⟨⟨Z376,(R (R Z5108 u26 26) u90 90),Z376,Z376⟩,⟨(R u12 Z1414 12),(R (R (R Z6636 u44 44) u104 104) u108 108),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2381,(R Z7530 u88 88),Z2381,Z2381⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z5348 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1815 u97 97),(R (R Z6813 u44 44) u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2598 49),Z7766,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3359⟩,⟨⟨(R u15 Z767 15),Z5770,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1950 38),Z6998,(R u38 Z1950 38),(R u38 Z1950 38)⟩,Z2753,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z935,Z5864,Z935,Z935⟩,⟨Z2036,(R Z7085 u88 88),Z2036,Z2036⟩,(R u127 Z2837 127)⟩,⟨⟨(R u65 Z232 65),(R (R Z4791 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,(R (R Z6332 u44 44) u108 108),Z1167,Z1167⟩,⟨(R Z2214 u44 44),Z7290,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R Z3016 u90 90)⟩,⟨⟨(R u65 Z441 65),Z5209,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1499 u95 95),Z6695,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2454,(R Z7563 u88 88),Z2454,Z2454⟩,Z3213⟩,⟨⟨Z702,(R (R Z5406 u22 22) u86 86),Z702,Z702⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z6875 u44 44) u108 108),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2665,(R Z7830 u104 104),Z2665,Z2665⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z973,Z6028,Z973,Z973⟩,⟨Z2083,Z7150,Z2083,Z2083⟩,Z2878⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4825 u26 26) u90 90),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1235,Z6539,Z1235,Z1235⟩,⟨Z2329,(R Z7380 u104 104),Z2329,Z2329⟩,(R u127 Z3063 127)⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5288,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1712,(R (R Z6743 u44 44) u108 108),Z1712,Z1712⟩,⟨(R u113 Z2526 113),(R (R Z7673 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3247 63)⟩,⟨⟨Z722,Z5495,Z722,Z722⟩,⟨Z1912,Z6907,Z1912,Z1912⟩,Z2687,Z3545⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z989,Z6095,Z989,Z989⟩,⟨(R Z2134 u97 97),Z7180,(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R u49 Z2929 49)⟩,⟨⟨(R u79 Z343 79),Z4900,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,Z6595,Z1371,Z1371⟩,⟨(R u38 Z2359 38),(R Z7509 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R Z3119 u128 128)⟩,⟨⟨(R u12 Z579 12),(R (R (R (R Z5332 u22 22) u26 26) u86 86) u90 90),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1786 u33 33),Z6777,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2568 113),Z7746,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3319⟩,⟨⟨(R u79 Z748 79),(R (R Z5571 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1934 38),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u49 Z2707 49),Z3637⟩⟩,⟨⟨⟨Z183,(R (R Z4768 u22 22) u86 86),Z183,Z183⟩,⟨(R Z1021 u88 88),Z6203,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2169,Z7235,Z2169,Z2169⟩,Z2977⟩,⟨⟨Z380,Z5151,Z380,Z380⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z6655 u44 44) u108 108),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2390,(R (R Z7539 u88 88) u104 104),Z2390,Z2390⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z658 79),(R (R Z5360 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1821,(R (R Z6834 u44 44) u108 108),Z1821,Z1821⟩,⟨(R u113 Z2622 113),(R Z7781 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3395⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5777,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2001,Z7012,Z2001,Z2001⟩,Z2781,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3699,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z886 u17 17) u22 22) u26 26),Z5786,(R (R (R Z886 u17 17) u22 22) u26 26),(R (R (R Z886 u17 17) u22 22) u26 26)⟩,⟨Z2022,(R Z7019 u104 104),Z2022,Z2022⟩,(R (R Z2803 u86 86) u102 102)⟩,⟨⟨(R Z192 u76 76),Z4776,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1064,Z6219,Z1064,Z1064⟩,⟨Z2180,(R (R Z7252 u44 44) u108 108),Z2180,Z2180⟩,Z2992⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R (R (R Z5194 u22 22) u26 26) u86 86) u90 90),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1471,Z6668,Z1471,Z1471⟩,⟨(R Z2399 u102 102),(R (R Z7548 u88 88) u104 104),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3195⟩,⟨⟨Z679,(R (R Z5377 u22 22) u86 86),Z679,Z679⟩,⟨Z1830,Z6846,Z1830,Z1830⟩,⟨(R u113 Z2634 113),(R Z7801 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z949,Z5963,Z949,Z949⟩,⟨(R u38 Z2041 38),(R Z7094 u88 88),(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R u127 Z2849 127)⟩,⟨⟨Z247,(R (R Z4797 u22 22) u86 86),Z247,Z247⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z6372 u88 88),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2236 u108 108),(R Z7317 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u65 Z452 65),(R (R Z5227 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1542 96),(R Z6717 u88 88),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R Z2479 u44 44),(R (R (R Z7613 u44 44) u104 104) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R Z3224 u128 128)⟩,⟨⟨Z708,(R (R Z5413 u22 22) u86 86),Z708,Z708⟩,⟨(R (R Z1870 u104 104) u108 108),Z6882,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2672,(R (R Z7845 u44 44) u108 108),Z2672,Z2672⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3829,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z978,(R Z6047 u88 88),Z978,Z978⟩,⟨(R Z2108 u33 33),(R (R Z7158 u44 44) u108 108),(R Z2108 u33 33),(R Z2108 u33 33)⟩,Z2884⟩,⟨⟨(R u15 Z309 15),Z4866,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6559,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2343,Z7395,Z2343,Z2343⟩,Z3086⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5314 u22 22) u86 86),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1758,Z6752,Z1758,Z1758⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7685,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z731 15),(R (R Z5547 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1922 u97 97) u102 102),(R (R Z6927 u44 44) u108 108),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,Z2692,Z3557⟩⟩,⟨⟨⟨Z147,Z3873,Z147,Z147⟩,⟨Z1004,Z6139,Z1004,Z1004⟩,⟨Z2143,Z7200,Z2143,Z2143⟩,(R u113 Z2946 113)⟩,⟨⟨Z356,(R (R (R (R Z5074 u22 22) u26 26) u86 86) u90 90),Z356,Z356⟩,⟨(R Z1389 u95 95),(R (R Z6612 u44 44) u108 108),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2364,(R Z7522 u88 88),Z2364,Z2364⟩,(R u63 Z3126 63)⟩,⟨⟨Z618,(R (R (R (R Z5337 u22 22) u26 26) u86 86) u90 90),Z618,Z618⟩,⟨Z1797,(R Z6796 u88 88),Z1797,Z1797⟩,⟨(R u113 Z2573 113),(R Z7753 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3326⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z5581 u26 26) u90 90),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u38 Z1939 38),Z6974,(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R u113 Z2732 113),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z906,Z5835,Z906,Z906⟩,⟨(R Z2028 u104 104),(R (R Z7030 u44 44) u108 108),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z2808 63)⟩,⟨⟨(R u1 Z200 1),Z4782,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z6240 u88 88),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2184 u108 108),(R (R (R Z7273 u44 44) u104 104) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3003⟩,⟨⟨(R u1 Z414 1),(R (R Z5201 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1481,(R (R Z6679 u44 44) u108 108),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3202⟩,⟨⟨Z690,(R (R Z5390 u22 22) u86 86),Z690,Z690⟩,⟨(R Z1839 u44 44),Z6854,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2647,(R (R (R Z7818 u44 44) u104 104) u108 108),Z2647,Z2647⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z965 u81 81),Z5992,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u38 Z2045 38),Z7129,(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z2859⟩,⟨⟨Z275,Z4809,Z275,Z275⟩,⟨Z1189,(R (R (R Z6384 u44 44) u88 88) u108 108),Z1189,Z1189⟩,⟨Z2241,(R Z7355 u104 104),Z2241,Z2241⟩,(R u127 Z3049 127)⟩,⟨⟨(R u12 Z463 12),(R (R Z5232 u26 26) u90 90),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6728,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z7645 u104 104),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,(R Z3229 u128 128)⟩,⟨⟨Z712,(R (R Z5417 u22 22) u86 86),Z712,Z712⟩,⟨(R u38 Z1875 38),Z6893,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2680,Z7851,Z2680,Z2680⟩,Z3501⟩⟩,⟨⟨⟨Z113,Z3842,Z113,Z113⟩,⟨Z982,Z6079,Z982,Z982⟩,⟨Z2113,(R (R Z7165 u44 44) u108 108),Z2113,Z2113⟩,(R (R Z2907 u88 88) u128 128)⟩,⟨⟨(R u15 Z320 15),Z4881,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1287 u81 81),Z6571,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2348,(R Z7471 u104 104),Z2348,Z2348⟩,(R Z3096 u44 44)⟩,⟨⟨(R u79 Z551 79),(R (R Z5323 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1762 u97 97),Z6761,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2544 49),(R Z7734 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z739 15),(R (R Z5560 u26 26) u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u38 Z1927 38),Z6943,(R u38 Z1927 38),(R u38 Z1927 38)⟩,Z2696,Z3579⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3880,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1011,(R (R Z6152 u44 44) u108 108),Z1011,Z1011⟩,⟨Z2153,(R (R (R Z7210 u44 44) u88 88) u108 108),Z2153,Z2153⟩,(R u113 Z2955 113)⟩,⟨⟨Z372,(R (R Z5085 u22 22) u86 86),Z372,Z372⟩,⟨Z1394,Z6624,Z1394,Z1394⟩,⟨Z2377,(R Z7527 u88 88),Z2377,Z2377⟩,(R u127 Z3151 127)⟩,⟨⟨(R u15 Z634 15),(R (R Z5344 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1812 u97 97),(R Z6802 u88 88),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2577 113),(R (R Z7761 u44 44) u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3351⟩,⟨⟨(R u15 Z762 15),Z5765,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1943 38),(R Z6994 u104 104),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u113 Z2743 113),Z3654⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3735,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R (R Z915 u81 81) u86 86) u90 90),Z5857,(R (R (R Z915 u81 81) u86 86) u90 90),(R (R (R Z915 u81 81) u86 86) u90 90)⟩,⟨(R u38 Z2033 38),(R Z7046 u104 104),(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u63 Z2824 63)⟩,⟨⟨(R u65 Z225 65),(R (R Z4786 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1141,Z6280,Z1141,Z1141⟩,⟨Z2189,(R (R Z7284 u44 44) u108 108),Z2189,Z2189⟩,(R Z3013 u90 90)⟩,⟨⟨(R u65 Z434 65),(R (R Z5205 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1495 u95 95),(R (R Z6687 u44 44) u108 108),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3210⟩,⟨⟨Z695,(R (R Z5396 u22 22) u86 86),Z695,Z695⟩,⟨Z1848,(R Z6867 u104 104),Z1848,Z1848⟩,⟨Z2658,(R (R (R Z7826 u44 44) u104 104) u108 108),Z2658,Z2658⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z970,(R (R Z6011 u44 44) u108 108),Z970,Z970⟩,⟨Z2049,(R (R Z7140 u44 44) u108 108),Z2049,Z2049⟩,Z2874⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4821 u26 26) u90 90),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R Z1204 u22 22) u32 32),(R (R Z6476 u44 44) u108 108),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2319,(R Z7363 u104 104),Z2319,Z2319⟩,(R u127 Z3057 127)⟩,⟨⟨Z503,Z5269,Z503,Z503⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z6735,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u49 Z2515 49),(R (R (R Z7668 u44 44) u104 104) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3237 63)⟩,⟨⟨Z717,(R (R Z5427 u26 26) u90 90),Z717,Z717⟩,⟨Z1891,Z6899,Z1891,Z1891⟩,Z2684,Z3521⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z986,Z6087,Z986,Z986⟩,⟨(R Z2130 u97 97),(R Z7174 u88 88),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z2912⟩,⟨⟨(R u79 Z335 79),Z4897,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,(R (R Z6584 u44 44) u108 108),Z1366,Z1366⟩,⟨Z2355,(R Z7502 u88 88),Z2355,Z2355⟩,Z3106⟩,⟨⟨(R Z562 u76 76),(R (R (R (R Z5327 u22 22) u26 26) u86 86) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1782,(R Z6772 u104 104),Z1782,Z1782⟩,⟨(R u49 Z2549 49),(R Z7741 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z744 79),(R (R Z5567 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1931 38),(R Z6949 u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z2700,Z3620⟩⟩,⟨⟨⟨Z177,Z3885,Z177,Z177⟩,⟨(R Z1018 u88 88),Z6168,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z2162 u44 44),Z7225,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z2965⟩,⟨⟨Z377,(R (R Z5110 u26 26) u90 90),Z377,Z377⟩,⟨(R u96 Z1425 96),(R Z6645 u104 104),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2384,(R (R Z7532 u88 88) u104 104),Z2384,Z2384⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z5350 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1817 u97 97),(R Z6822 u104 104),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u49 Z2607 49),(R (R (R Z7777 u44 44) u104 104) u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3392⟩,⟨⟨(R u79 Z786 79),Z5774,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1977,Z6999,Z1977,Z1977⟩,(R u38 Z2765 38),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,(R (R Z5934 u44 44) u108 108),Z936,Z936⟩,⟨Z2037,(R (R Z7088 u88 88) u104 104),Z2037,Z2037⟩,(R u127 Z2840 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z4792 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1168,Z6348,Z1168,Z1168⟩,⟨Z2229,(R Z7308 u88 88),Z2229,Z2229⟩,(R Z3017 u90 90)⟩,⟨⟨(R u65 Z446 65),Z5212,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1500,Z6696,Z1500,Z1500⟩,⟨(R Z2475 u44 44),(R Z7564 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3220⟩,⟨⟨Z703,(R (R Z5408 u22 22) u86 86),Z703,Z703⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z6876 u44 44) u108 108),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2666,(R Z7832 u104 104),Z2666,Z2666⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3811,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z974,Z6031,Z974,Z974⟩,⟨Z2084,(R (R (R Z7153 u44 44) u104 104) u108 108),Z2084,Z2084⟩,Z2879⟩,⟨⟨Z300,Z4860,Z300,Z300⟩,⟨(R (R Z1259 u17 17) u26 26),Z6540,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2330,(R Z7381 u104 104),Z2330,Z2330⟩,Z3068⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5289,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1736 u33 33),Z6746,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2527 113),(R (R Z7678 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3253 127)⟩,⟨⟨Z723,(R (R Z5517 u26 26) u90 90),Z723,Z723⟩,⟨Z1917,Z6909,Z1917,Z1917⟩,Z2688,Z3546⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3862,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z990,Z6096,Z990,Z990⟩,⟨(R Z2135 u97 97),(R Z7181 u104 104),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u49 Z2930 49)⟩,⟨⟨(R u79 Z344 79),Z4901,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1375,(R Z6604 u104 104),Z1375,Z1375⟩,⟨Z2360,(R Z7510 u88 88),Z2360,Z2360⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨(R (R u12 Z587 12) u44 44),(R (R (R (R Z5333 u22 22) u26 26) u86 86) u90 90),(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,⟨(R Z1787 u33 33),(R (R Z6788 u44 44) u108 108),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2569 113),(R (R (R Z7749 u44 44) u104 104) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3320⟩,⟨⟨(R u79 Z750 79),(R (R Z5573 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1935 38),(R Z6955 u88 88),(R u38 Z1935 38),(R u38 Z1935 38)⟩,(R u49 Z2718 49),Z3639⟩⟩,⟨⟨⟨Z186,(R (R Z4770 u26 26) u90 90),Z186,Z186⟩,⟨(R Z1022 u88 88),Z6204,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2170,(R (R Z7243 u44 44) u108 108),Z2170,Z2170⟩,Z2986⟩,⟨⟨Z390,Z5154,Z390,Z390⟩,⟨Z1447,(R (R Z6656 u44 44) u108 108),Z1447,Z1447⟩,⟨Z2393,(R (R (R Z7541 u44 44) u88 88) u108 108),Z2393,Z2393⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z660 79),(R (R Z5361 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1822,Z6839,Z1822,Z1822⟩,⟨(R u113 Z2623 113),(R (R Z7788 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3399⟩,⟨⟨(R u79 Z793 79),Z5779,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2002,Z7013,Z2002,Z2002⟩,Z2790,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3703,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z887 u17 17) u22 22),Z5824,(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨(R Z2024 u104 104),(R Z7020 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R (R Z2804 u86 86) u102 102)⟩,⟨⟨(R Z193 u76 76),Z4778,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1065,Z6220,Z1065,Z1065⟩,⟨Z2181,Z7254,Z2181,Z2181⟩,Z2994⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5195 u22 22) u86 86),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1478,Z6672,Z1478,Z1478⟩,⟨(R Z2400 u102 102),(R (R Z7549 u88 88) u104 104),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3198⟩,⟨⟨Z682,(R (R Z5378 u22 22) u86 86),Z682,Z682⟩,⟨Z1831,(R Z6849 u104 104),Z1831,Z1831⟩,⟨(R u113 Z2635 113),(R (R Z7808 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z950,Z5972,Z950,Z950⟩,⟨(R u38 Z2042 38),(R (R Z7102 u44 44) u108 108),(R u38 Z2042 38),(R u38 Z2042 38)⟩,(R u127 Z2850 127)⟩,⟨⟨(R u38 Z256 38),(R (R Z4798 u22 22) u86 86),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z6376 u88 88) u104 104),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2237 u108 108),(R Z7318 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3035 63)⟩,⟨⟨Z455,(R (R Z5228 u26 26) u90 90),Z455,Z455⟩,⟨(R (R Z1551 u86 86) u90 90),Z6719,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z7614 u104 104),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,(R Z3225 u128 128)⟩,⟨⟨Z709,(R (R Z5414 u22 22) u86 86),Z709,Z709⟩,⟨Z1871,Z6884,Z1871,Z1871⟩,⟨Z2673,(R (R Z7846 u44 44) u108 108),Z2673,Z2673⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,Z6064,Z979,Z979⟩,⟨(R Z2109 u33 33),Z7159,(R Z2109 u33 33),(R Z2109 u33 33)⟩,Z2885⟩,⟨⟨(R u15 Z315 15),Z4877,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6563,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2344,(R (R Z7429 u44 44) u108 108),Z2344,Z2344⟩,(R Z3092 u44 44)⟩,⟨⟨(R u15 Z530 15),(R (R Z5315 u22 22) u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R Z1759 u97 97) u102 102),Z6755,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨Z2541,(R (R (R Z7713 u44 44) u104 104) u108 108),Z2541,Z2541⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z732 15),(R (R Z5548 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1923 u97 97),Z6929,(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z2693,Z3561⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3874,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1005,Z6140,Z1005,Z1005⟩,⟨Z2144,(R Z7203 u88 88),Z2144,Z2144⟩,(R u113 Z2947 113)⟩,⟨⟨Z365,(R (R Z5078 u22 22) u86 86),Z365,Z365⟩,⟨(R Z1390 u95 95),Z6616,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u38 Z2365 38),(R Z7523 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u15 Z620 15),(R (R (R (R Z5338 u22 22) u26 26) u86 86) u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1798,(R (R Z6799 u88 88) u104 104),Z1798,Z1798⟩,⟨(R u113 Z2574 113),(R (R Z7754 u44 44) u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3327⟩,⟨⟨Z758,(R (R Z5583 u26 26) u90 90),Z758,Z758⟩,⟨(R u38 Z1940 38),(R Z6975 u104 104),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u113 Z2733 113),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z911 u81 81) u86 86) u90 90),Z5839,(R (R (R Z911 u81 81) u86 86) u90 90),(R (R (R Z911 u81 81) u86 86) u90 90)⟩,⟨Z2029,Z7032,Z2029,Z2029⟩,(R u63 Z2811 63)⟩,⟨⟨(R u1 Z201 1),Z4783,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1075 u81 81),Z6256,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2185 u108 108),(R Z7275 u104 104),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3005⟩,⟨⟨(R u1 Z415 1),(R (R Z5202 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1482,(R (R Z6680 u44 44) u108 108),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3203⟩,⟨⟨Z691,(R (R Z5391 u22 22) u86 86),Z691,Z691⟩,⟨(R Z1843 u44 44),(R (R Z6858 u44 44) u108 108),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2655,(R (R (R Z7823 u44 44) u104 104) u108 108),Z2655,Z2655⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z966 u81 81),Z5999,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u38 Z2046 38),(R Z7130 u104 104),(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z2866⟩,⟨⟨Z284,(R (R Z4813 u26 26) u90 90),Z284,Z284⟩,⟨Z1192,(R Z6387 u88 88),Z1192,Z1192⟩,⟨Z2295,(R (R Z7357 u44 44) u108 108),Z2295,Z2295⟩,(R u127 Z3050 127)⟩,⟨⟨(R u12 Z472 12),(R (R Z5234 u26 26) u90 90),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u96 Z1644 96),Z6729,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u49 Z2509 49),(R (R Z7647 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3232 63)⟩,⟨⟨Z714,(R (R Z5423 u26 26) u90 90),Z714,Z714⟩,⟨(R u38 Z1879 38),(R Z6894 u104 104),(R u38 Z1879 38),(R u38 Z1879 38)⟩,Z2681,Z3505⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3847,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z983,Z6080,Z983,Z983⟩,⟨Z2115,(R (R Z7166 u44 44) u108 108),Z2115,Z2115⟩,(R (R (R Z2909 u88 88) u104 104) u128 128)⟩,⟨⟨(R u79 Z328 79),Z4890,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1341,Z6572,Z1341,Z1341⟩,⟨(R u38 Z2350 38),(R Z7472 u104 104),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R Z3097 u44 44)⟩,⟨⟨(R u79 Z555 79),(R (R Z5324 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6762,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u49 Z2545 49),(R (R Z7736 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z741 15),(R (R Z5561 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1928 38),Z6944,(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z2697,Z3589⟩⟩,⟨⟨⟨Z164,Z3881,Z164,Z164⟩,⟨Z1012,Z6156,Z1012,Z1012⟩,⟨Z2154,(R Z7211 u88 88),Z2154,Z2154⟩,(R u113 Z2956 113)⟩,⟨⟨Z374,(R (R Z5086 u22 22) u86 86),Z374,Z374⟩,⟨(R u12 Z1402 12),Z6628,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2378,(R Z7528 u88 88),Z2378,Z2378⟩,(R u127 Z3152 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z5345 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1813 u97 97),(R Z6803 u88 88),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2593,(R (R Z7762 u44 44) u108 108),Z2593,Z2593⟩,Z3352⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5766,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u38 Z1944 38),(R (R Z6996 u44 44) u108 108),(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u113 Z2744 113),Z3656⟩⟩⟩,⟨⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨Z917,Z5859,Z917,Z917⟩,⟨(R u38 Z2034 38),Z7051,(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R u63 Z2826 63)⟩,⟨⟨(R u65 Z226 65),(R (R Z4787 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1153,Z6312,Z1153,Z1153⟩,⟨Z2204,(R (R Z7285 u44 44) u108 108),Z2204,Z2204⟩,(R Z3014 u90 90)⟩,⟨⟨(R u65 Z437 65),(R (R Z5206 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1496 u95 95),(R (R Z6688 u44 44) u108 108),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7561 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3211⟩,⟨⟨Z696,(R (R Z5398 u22 22) u86 86),Z696,Z696⟩,⟨Z1854,(R Z6868 u104 104),Z1854,Z1854⟩,⟨Z2660,(R Z7828 u104 104),Z2660,Z2660⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3795,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,(R (R Z6012 u44 44) u108 108),Z971,Z971⟩,⟨Z2050,Z7143,Z2050,Z2050⟩,Z2875⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4822 u26 26) u90 90),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1205 u22 22),(R (R Z6515 u44 44) u108 108),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2326,Z7374,Z2326,Z2326⟩,(R u127 Z3061 127)⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5272,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),Z6739,(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7670 u104 104),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,(R u63 Z3238 63)⟩,⟨⟨Z718,(R (R Z5428 u26 26) u90 90),Z718,Z718⟩,⟨(R Z1897 u33 33),Z6901,(R Z1897 u33 33),(R Z1897 u33 33)⟩,Z2685,Z3524⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z987,Z6088,Z987,Z987⟩,⟨(R Z2131 u97 97),Z7176,(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u49 Z2920 49)⟩,⟨⟨(R u79 Z340 79),Z4898,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,Z6587,Z1369,Z1369⟩,⟨(R u38 Z2356 38),(R (R Z7505 u88 88) u104 104),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3112⟩,⟨⟨(R u12 Z568 12),(R (R (R (R Z5328 u22 22) u26 26) u86 86) u90 90),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1783,(R (R Z6774 u44 44) u108 108),Z1783,Z1783⟩,⟨(R u49 Z2550 49),(R (R Z7743 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3317⟩,⟨⟨(R u79 Z746 79),(R (R Z5568 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1932 38),(R Z6951 u88 88),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u49 Z2705 49),Z3632⟩⟩,⟨⟨⟨Z179,Z4751,Z179,Z179⟩,⟨(R Z1019 u88 88),Z6196,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2167,(R Z7231 u104 104),Z2167,Z2167⟩,Z2966⟩,⟨⟨Z378,(R (R Z5111 u26 26) u90 90),Z378,Z378⟩,⟨(R u96 Z1427 96),(R Z6647 u104 104),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2386,(R (R (R Z7534 u44 44) u88 88) u108 108),Z2386,Z2386⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z5351 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1818,(R (R Z6824 u44 44) u108 108),Z1818,Z1818⟩,⟨(R u49 Z2610 49),(R Z7779 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3393⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z5775,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1978,(R Z7009 u104 104),Z1978,Z1978⟩,(R u38 Z2767 38),Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z940 u17 17),Z5957,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2038,(R (R (R Z7090 u44 44) u88 88) u108 108),Z2038,Z2038⟩,(R u127 Z2841 127)⟩,⟨⟨(R u65 Z237 65),(R (R Z4793 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1171,(R Z6364 u88 88),Z1171,Z1171⟩,⟨Z2230,(R Z7310 u88 88),Z2230,Z2230⟩,Z3018⟩,⟨⟨(R u65 Z447 65),Z5218,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1510,Z6703,Z1510,Z1510⟩,⟨(R Z2476 u44 44),(R Z7566 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3221⟩,⟨⟨Z704,(R (R Z5410 u22 22) u86 86),Z704,Z704⟩,⟨(R Z1867 u104 104),(R (R Z6877 u44 44) u108 108),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2667,(R (R Z7833 u44 44) u108 108),Z2667,Z2667⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z975,Z6032,Z975,Z975⟩,⟨Z2096,(R Z7154 u104 104),Z2096,Z2096⟩,Z2880⟩,⟨⟨(R u15 Z302 15),Z4863,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z6551 u44 44) u108 108),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2338,(R (R Z7388 u44 44) u108 108),Z2338,Z2338⟩,Z3071⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5299,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1752,Z6748,Z1752,Z1752⟩,⟨(R u113 Z2530 113),(R (R Z7679 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z726 15),(R (R Z5520 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6910 u104 104),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,Z2689,Z3547⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z998,Z6100,Z998,Z998⟩,⟨Z2136,(R (R Z7183 u44 44) u108 108),Z2136,Z2136⟩,(R u49 Z2932 49)⟩,⟨⟨(R u79 Z346 79),(R (R Z5057 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,Z6607,Z1376,Z1376⟩,⟨Z2361,(R (R Z7515 u88 88) u104 104),Z2361,Z2361⟩,(R (R Z3122 u108 108) u128 128)⟩,⟨⟨(R (R u12 Z588 12) u44 44),(R (R (R (R Z5334 u22 22) u26 26) u86 86) u90 90),(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨(R Z1788 u33 33),Z6790,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2570 113),(R Z7750 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3322⟩,⟨⟨(R u79 Z751 79),(R (R Z5574 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1936 38),(R Z6956 u88 88),(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u49 Z2719 49),Z3641⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4771,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1023,Z6211,Z1023,Z1023⟩,⟨Z2171,Z7246,Z2171,Z2171⟩,(R Z2989 u26 26)⟩,⟨⟨(R Z400 u88 88),Z5179,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1452,Z6659,Z1452,Z1452⟩,⟨(R Z2395 u102 102),(R Z7543 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3175⟩,⟨⟨Z669,(R (R Z5374 u22 22) u86 86),Z669,Z669⟩,⟨Z1824,(R Z6841 u104 104),Z1824,Z1824⟩,⟨(R u113 Z2624 113),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3412⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5780,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2015,Z7014,Z2015,Z2015⟩,(R Z2800 u102 102),Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25334 ok25334)
