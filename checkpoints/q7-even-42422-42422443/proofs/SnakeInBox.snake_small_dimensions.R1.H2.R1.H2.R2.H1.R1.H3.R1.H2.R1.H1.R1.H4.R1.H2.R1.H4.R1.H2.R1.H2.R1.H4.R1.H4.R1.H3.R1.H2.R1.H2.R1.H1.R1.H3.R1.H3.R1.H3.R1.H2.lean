import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s33774 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227913) (lf 9002947954557074407474) (lf 57349)) (node (lf 3557138473) (lf 963870386754863158) (lf 3557138473) (lf 3557138473)) (node (lf 1663171) (lf 119859250413626) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 91268592222216) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3408193) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 8855139796094808195088) (lf 1417261) (lf 1417261)) (node (lf 44535523139655) (lf 860290892316508172) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194287) (lf 11140382740) (lf 16175194287) (lf 16175194287))) (node (node (lf 114908697059465) (lf 3178861) (lf 114908697059465) (lf 114908697059465)) (node (lf 7852171285) (lf 8264979100320919928860) (lf 7852171285) (lf 7852171285)) (node (lf 48934106488855) (lf 122606955724842) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 127554489745446) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 819744752848519196) (lf 1286173) (lf 1286173)) (node (lf 35738222026805) (lf 102266124582956) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843423) (lf 891820491177246788) (lf 1843423) (lf 1843423)) (node (lf 139104664527037) (lf 129754720993336) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1204363) (lf 3277077) (lf 7748542339243313807416) (lf 1204363)) (node (lf 100616656707719) (lf 1080966176089964602) (lf 100616656707719) (lf 100616656707719)) (node (lf 127008023109831) (lf 119860592590926) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175145129) (lf 9395404812) (lf 16175145129) (lf 16175145129))) (node (node (lf 24740957921293) (lf 3293511) (lf 24740957921293) (lf 24740957921293)) (node (lf 103365704237196) (lf 837748699420852240) (lf 103365704237196) (lf 103365704237196)) (node (lf 8781650092016033906830) (lf 990868890211549196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107241) (lf 14764703764) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013756563) (lf 3277173) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418983) (lf 9298167905236374257692) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398212635) (lf 13557555274) (lf 51133398212635) (lf 51133398212635)) (node (lf 17248886969) (lf 8707709970787567370278) (lf 17248886969) (lf 17248886969))) (node (node (lf 121508719730829) (lf 774711505823563816) (lf 121508719730829) (lf 121508719730829)) (node (lf 33538661785629) (lf 9298167914032467279916) (lf 33538661785629) (lf 33538661785629)) (node (lf 942181) (lf 122608834773062) (lf 942181) (lf 942181)) (node (lf 909407) (lf 120959433146436) (lf 909407) (lf 909407)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 882808886963765308) (lf 13221568645)) (node (lf 57728185999369) (lf 16107462768) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893197963) (lf 9298122896727891165262) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 111060070252556) (lf 1941613) (lf 1941613))) (node (node (lf 95118293082253) (lf 3162451) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071961176664260774) (lf 123154966773776) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 132506252353681) (lf 111057050353684) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986896947) (lf 990893079265738772) (lf 7986896947) (lf 7986896947))) (node (node (lf 1499287) (lf 3473791) (lf 1499287) (lf 1499287)) (node (lf 12416639145) (lf 1008898681950601256) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 15838576735) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 129753781469226) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564833) (lf 13087637548) (lf 1564833) (lf 1564833)) (node (lf 1135012671898730652) (lf 8265105211006091182126) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990851) (lf 945870277333106768) (lf 1990851) (lf 1990851)) (node (lf 1958079) (lf 13959364688) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355901063) (lf 3522863) (lf 8707908145663846449220) (lf 13355901063)) (node (lf 58827831894059) (lf 1080981571400237142) (lf 58827831894059) (lf 58827831894059)) (node (lf 15906513093) (lf 882810539452432392) (lf 15906513093) (lf 15906513093)) (node (lf 16980517101) (lf 8117396131735627300876) (lf 16980517101) (lf 16980517101))) (node (node (lf 11745239183) (lf 3293533) (lf 11745239183) (lf 11745239183)) (node (lf 1089973376418857106) (lf 7084333436405832597532) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8929206034056095482002) (lf 14966636582) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1675407238955417700) (lf 127550328864788) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1946378259) (lf 837759150552727568) (lf 1946378259) (lf 1946378259)) (node (lf 103916399648939) (lf 7084333445201925619756) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766813) (lf 1062954527366152242) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419772) (lf 111062620389426) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 4362346513) (lf 113260637044788) (lf 4362346513) (lf 4362346513)) (node (lf 11806492703664705601568) (lf 16912449588) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443580645) (lf 122610311200856) (lf 16443580645) (lf 16443580645)) (node (lf 2105537) (lf 134155988795496) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 90119) (lf 3195149) (lf 846777890921480248) (lf 90119)) (node (lf 1315106070263595048) (lf 1008906383028650038) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 178125514752004) (lf 9298167921729048674362) (lf 178125514752004) (lf 178125514752004)) (node (lf 9076870068535266164902) (lf 97865662087176) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033517067) (lf 3522881) (lf 5033517067) (lf 5033517067)) (node (lf 33538124898317) (lf 92368640737296) (lf 33538124898317) (lf 33538124898317)) (node (lf 100948774286038799349235726) (lf 909832137485139980) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040911023) (lf 891806189405683732) (lf 16040911023) (lf 16040911023))) (node (node (lf 720655664502898824) (lf 3342701) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 65424767508519) (lf 8265006121918684200988) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553951430) (lf 14966734898) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023607) (lf 801731999043043366) (lf 2023607) (lf 2023607))) (node (node (lf 33537050976269) (lf 10940022812) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504365) (lf 8265006130714777223212) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843297) (lf 936856481008582724) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131196) (lf 111063291478076) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 7748569360841078079544) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 927847087293972544) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1035941177349128326) (lf 119861129461846) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742763) (lf 91268860657676) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887652997286160605194) (lf 3244363) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 129754989961356) (lf 981863889644191760) (lf 129754989961356) (lf 129754989961356)) (node (lf 62127843434513) (lf 1062972117002059788) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419347153) (lf 846774590507466772) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 29139004465171) (lf 3449251) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651826838) (lf 6862963506918730334248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439179) (lf 14966980688) (lf 121510733439179) (lf 121510733439179)) (node (lf 135256306679992) (lf 8560226090190170095654) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 8117414157133615939724) (lf 864783498371137576) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557187757) (lf 981880382318608430) (lf 106115557187757) (lf 106115557187757)) (node (lf 13060808272824844976194) (lf 936859779543466058) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2105591) (lf 114362497499206) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2617319431) (lf 3309863) (lf 7674755365147364638780) (lf 2617319431)) (node (lf 128104447402121) (lf 16912449603) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634058124478159274122) (lf 9298167937122211463254) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314408036) (lf 120955675049996) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11610988677) (lf 3342675) (lf 11610988677) (lf 11610988677)) (node (lf 1466419) (lf 8265105194513416765456) (lf 1466419) (lf 1466419)) (node (lf 63227757748243) (lf 115455096930324) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577896691) (lf 990895278289027092) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 10939293748) (lf 12282159239) (lf 12282159239)) (node (lf 1581241) (lf 105564391079976) (lf 1581241) (lf 1581241)) (node (lf 68725987057693) (lf 16376389748) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 7305739408983605051434) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564827) (lf 1008900885470511148) (lf 1564827) (lf 1564827)) (node (lf 532543) (lf 864793387331960884) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 990906280049344592) (lf 1876069) (lf 1876069)) (node (lf 8658067569) (lf 134154378182736) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1188959098322862084) (lf 3424567) (lf 9003002010946742485066) (lf 1188959098322862084)) (node (lf 96218878664843) (lf 1080983768276009050) (lf 96218878664843) (lf 96218878664843)) (node (lf 15906513037) (lf 909801897895477256) (lf 15906513037) (lf 15906513037)) (node (lf 139104127590573) (lf 7748479264659274694668) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745222791) (lf 3408225) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864371) (lf 864776894657495068) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443482309) (lf 909818390569893926) (lf 16443482309) (lf 16443482309)) (node (lf 1675407238955302964) (lf 6936741474914936373286) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 6107127827) (lf 927831143100301328) (lf 6107127827) (lf 6107127827)) (node (lf 138001394393259) (lf 819749693805723692) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980386013) (lf 860290895269298232) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792886373586534460) (lf 127555295051826) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10805813393) (lf 119859854393396) (lf 10805813393) (lf 10805813393)) (node (lf 869299194305118368) (lf 1008923970718318644) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16443547845) (lf 134155384815704) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 7674674294856513683506) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3326221) (lf 7748515317645549535288) (lf 1106053)) (node (lf 1368103) (lf 1135014320695902262) (lf 1368103) (lf 1368103)) (node (lf 1876165) (lf 131954281152576) (lf 1876165) (lf 1876165)) (node (lf 13282160193960349040680) (lf 114358336749576) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624254603) (lf 3227973) (lf 13624254603) (lf 13624254603)) (node (lf 7315365933) (lf 6420241635954756255760) (lf 7315365933) (lf 7315365933)) (node (lf 131405666967751) (lf 936825694683004940) (lf 131405666967751) (lf 131405666967751)) (node (lf 70926084186217) (lf 12348489748) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 936836693155217544) (lf 3457393) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 65424633258007) (lf 119857237147676) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798001593970114710) (lf 12617244732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 7674674288259443916838) (lf 16577781943) (lf 16577781943))) (node (node (lf 85835946946058649289785356) (lf 963877533110681628) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570860077) (lf 131952938975276) (lf 68723570860077) (lf 68723570860077)) (node (lf 106390194929471083827036192) (lf 1044942872669577284) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 9445872510601273245884) (lf 120958896275516) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 8117513249515194957880) (lf 4630585349)) (node (lf 1384489) (lf 1135012670153392192) (lf 1384489) (lf 1384489)) (node (lf 58829979639883) (lf 123159932829786) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726091) (lf 6936741460621285212172) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743115) (lf 3359055) (lf 95117487743115) (lf 95117487743115)) (node (lf 11142328850567594852390) (lf 100065222246416) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15101206735) (lf 778260) (lf 15101206735) (lf 15101206735)) (node (lf 1085498367919587536) (lf 97862440861716) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1243022085866012676) (lf 3391869) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 31339772813353) (lf 8855211866882985787432) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003407855819) (lf 778328) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615731) (lf 107763548586026) (lf 8389615731) (lf 8389615731))) (node (node (lf 270351) (lf 1008898686447255592) (lf 270351) (lf 270351)) (node (lf 139100906021037) (lf 105564793733166) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876163) (lf 111057050468426) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 134153707094086) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4765048839) (lf 3244331) (lf 9002947960054632546364) (lf 4765048839)) (node (lf 127554691580040) (lf 981897981551394894) (lf 127554691580040) (lf 127554691580040)) (node (lf 14027415693) (lf 9298240000213807661152) (lf 14027415693) (lf 14027415693)) (node (lf 13429788193594314358828) (lf 7453286323483111211020) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 3154255887) (lf 3277145) (lf 3154255887) (lf 3154255887)) (node (lf 11289920813158069854226) (lf 92369446043676) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12470512451469747699730) (lf 127550328922132) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880275) (lf 107758045659156) (lf 16577880275) (lf 16577880275))) (node (node (lf 12416458889) (lf 131952334995523) (lf 12416458889) (lf 12416458889)) (node (lf 33539064422427) (lf 123156577386536) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101305051) (lf 1004410480989077554) (lf 15101305051) (lf 15101305051)) (node (lf 2072701) (lf 8117414162626811232298) (lf 2072701) (lf 2072701))) (node (node (lf 1826967) (lf 13087653934) (lf 1826967) (lf 1826967)) (node (lf 1581247) (lf 981890277923356724) (lf 1581247) (lf 1581247)) (node (lf 860261) (lf 1062963868517261392) (lf 860261) (lf 860261)) (node (lf 8657969217) (lf 134154512400466) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9731907719) (lf 3326265) (lf 9731907719) (lf 9731907719)) (node (lf 129204227498123) (lf 1080987068958376032) (lf 129204227498123) (lf 129204227498123)) (node (lf 15906611341) (lf 1004393985764278284) (lf 15906611341) (lf 15906611341)) (node (lf 1957999) (lf 7748524300655548481548) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 3539297) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 1008892084880834588) (lf 64324987412501) (lf 64324987412501)) (node (lf 16376283332) (lf 1004423674323501094) (lf 16376283332) (lf 16376283332)) (node (lf 16980549861) (lf 103365233573926) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550643867) (lf 1008895936393117712) (lf 12550643867) (lf 12550643867)) (node (lf 138001260109979) (lf 927836086473228332) (lf 138001260109979) (lf 138001260109979)) (node (lf 1810589) (lf 1004410481660166204) (lf 1810589) (lf 1810589)) (node (lf 139105067180221) (lf 107764488110136) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1581217) (lf 138549404860468) (lf 1581217) (lf 1581217)) (node (lf 1153027620231119008) (lf 9298023804341949300790) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7986798663) (lf 1099008066416705644) (lf 7986798663) (lf 7986798663)) (node (lf 3227907) (lf 9002839868166017318962) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138823) (lf 3490065) (lf 7674737348549831868472) (lf 1138823)) (node (lf 10847144907794660253702) (lf 963872585778118714) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12027664488512300269574) (lf 8855446067257749012544) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257833) (lf 129751499767816) (lf 15638257833) (lf 15638257833))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 8264916043329066860560) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092566125297862) (lf 945832893937762316) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312605488510992464) (lf 13556596756) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5570207763) (lf 3391859) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 8043708243428550230044) (lf 101717107957927) (lf 101717107957927)) (node (lf 23086235737) (lf 14966882372) (lf 23086235737) (lf 23086235737)) (node (lf 16577798329) (lf 7453331373773036159014) (lf 16577798329) (lf 16577798329))) (node (node (lf 121506572230797) (lf 1008913529384468508) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311925) (lf 8265105209906579554348) (lf 68723839311925) (lf 68723839311925)) (node (lf 9445746397716005126304) (lf 1004413780866187334) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1007735) (lf 108864805060676) (lf 1007735) (lf 1007735)))) (node (node (node (lf 172037) (lf 3178789) (lf 9003074058645175894072) (lf 172037)) (node (lf 57727112241161) (lf 14631067738) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175328513094792527882) (lf 138553498501216) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250187) (lf 101164465455116) (lf 16846250187) (lf 16846250187))) (node (node (lf 11610988683) (lf 3539279) (lf 11610988683) (lf 11610988683)) (node (lf 131403384971431) (lf 9298023783451228373008) (lf 131403384971431) (lf 131403384971431)) (node (lf 132505178595473) (lf 105015708942356) (lf 132505178595473) (lf 132505178595473)) (node (lf 7986913395) (lf 891813885987192852) (lf 7986913395) (lf 7986913395))) (node (node (lf 3691175955) (lf 3539325) (lf 3691175955) (lf 3691175955)) (node (lf 106115288719529) (lf 837761893560385576) (lf 106115288719529) (lf 106115288719529)) (node (lf 8191345281055680184474) (lf 15570821224) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255332411) (lf 115460130095146) (lf 8255332411) (lf 8255332411))) (node (node (lf 86441664369572614215221262) (lf 819749701120606252) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 139101174472861) (lf 119858445107246) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892547) (lf 1044946171204460618) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 127556905664586) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355786375) (lf 3359023) (lf 8560280145480326545468) (lf 13355786375)) (node (lf 32438747504683) (lf 1135020366734786638) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906611403) (lf 860280996443275272) (lf 15906611403) (lf 15906611403)) (node (lf 139104127639725) (lf 6936804511016068513804) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5301723143) (lf 3539291) (lf 5301723143) (lf 5301723143)) (node (lf 133603213598867) (lf 8043555121041219354652) (lf 133603213598867) (lf 133603213598867)) (node (lf 14430134419) (lf 134153237331988) (lf 14430134419) (lf 14430134419)) (node (lf 16309182643) (lf 945866977925742612) (lf 16309182643) (lf 16309182643))) (node (node (lf 12349259912) (lf 774708755769425936) (lf 12349259912) (lf 12349259912)) (node (lf 94902964506261946789871642) (lf 8855364989270316662824) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16980353243) (lf 122607492595762) (lf 16980353243) (lf 16980353243)) (node (lf 68727329366077) (lf 1062942977796276266) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1318945) (lf 105564055535668) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 13825065012) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 990907373118521426) (lf 7852564549) (lf 7852564549)) (node (lf 17249050849) (lf 127558113624156) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 92918464454789) (lf 3506491) (lf 92918464454789) (lf 92918464454789)) (node (lf 8633913991695816810658) (lf 702640710196887568) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1062970472298791052) (lf 9396019212) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 7449731119) (lf 9002947933666353479692) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035389081661512728588) (lf 3342691) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64325255864341) (lf 100066027552796) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587207) (lf 860285396771553322) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 114360350015526) (lf 2023543) (lf 2023543))) (node (node (lf 12550627467) (lf 756694358065217564) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 1135001672419278892) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794719) (lf 990896933999181884) (lf 794719) (lf 794719)) (node (lf 141304224653533) (lf 115461069619256) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15101075617) (lf 864791194952532022) (lf 15101075617) (lf 15101075617)) (node (lf 614467) (lf 138550679928886) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 7453115184498247565320) (lf 16577798375) (lf 16577798375)) (node (lf 3326211) (lf 9002857882564526833714) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90117) (lf 3293449) (lf 1044932977064869938) (lf 90117)) (node (lf 3557138437) (lf 963877534855512118) (lf 3557138437) (lf 3557138437)) (node (lf 1728707) (lf 131953878499386) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 7674593206973476683784) (lf 16577781959) (lf 16577781959))) (node (node (lf 2885787659) (lf 3440961) (lf 2885787659) (lf 2885787659)) (node (lf 4094009387) (lf 9297861653864642740240) (lf 4094009387) (lf 4094009387)) (node (lf 61028331806795) (lf 882810539720867852) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040943823) (lf 846767993437601812) (lf 16040943823) (lf 16040943823))) (node (node (lf 88520417976457) (lf 3195245) (lf 88520417976457) (lf 88520417976457)) (node (lf 1499191) (lf 9297996768450533867548) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 990885382885965866) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023667) (lf 129753513033766) (lf 2023667) (lf 2023667))) (node (node (lf 51129237069845) (lf 878301993364799516) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738222026797) (lf 8264979109117012951084) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827035) (lf 909834889686761540) (lf 1827035) (lf 1827035)) (node (lf 139104664395965) (lf 134152767569976) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1335435) (lf 3293461) (lf 909828285704781880) (lf 1335435)) (node (lf 100617059360903) (lf 1135009371618508858) (lf 100617059360903) (lf 100617059360903)) (node (lf 127007486173319) (lf 123159127523406) (lf 127007486173319) (lf 127007486173319)) (node (lf 1080992019110461608) (lf 828739301008375820) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 80999653353768227677749252) (lf 3342663) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129754989961386) (lf 864770297587728400) (lf 129754989961386) (lf 129754989961386)) (node (lf 1712209) (lf 1004423672578670604) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 15570108436) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161240211) (lf 3309941) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 9298239962830412316700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626072694859) (lf 13556768842) (lf 67626072694859) (lf 67626072694859)) (node (lf 140753999134952) (lf 8707745999584586399782) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 846764701413228684) (lf 92369915904040) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723570810925) (lf 864786790262145070) (lf 68723570810925) (lf 68723570810925)) (node (lf 876647) (lf 1062958376529264710) (lf 876647) (lf 876647)) (node (lf 909375) (lf 127556503011396) (lf 909375) (lf 909375)))) (node (node (node (lf 13221601413) (lf 3326245) (lf 8117450201319434911804) (lf 13221601413)) (node (lf 10920940896786378440712) (lf 16107044931) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14698504331) (lf 8265123242996786741326) (lf 14698504331) (lf 14698504331)) (node (lf 68727060930667) (lf 114358605185036) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10537279629) (lf 3195219) (lf 10537279629) (lf 10537279629)) (node (lf 1071961176664260750) (lf 131951059927056) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1080987069898670224) (lf 114362027737108) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8255332403) (lf 891816085010481172) (lf 8255332403) (lf 8255332403))) (node (node (lf 1761431) (lf 3506559) (lf 1761431) (lf 1761431)) (node (lf 1515703) (lf 1080956277062271016) (lf 1515703) (lf 1515703)) (node (lf 68725987057755) (lf 15839518828) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598971) (lf 134151828045866) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826977) (lf 927836092177694764) (lf 1826977) (lf 1826977)) (node (lf 9298023808194401632412) (lf 864791188308672564) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1990819) (lf 1004418179583852624) (lf 1990819) (lf 1990819)) (node (lf 1827007) (lf 120960238452816) (lf 1827007) (lf 1827007)))) (node (node (node (lf 13356032135) (lf 3162419) (lf 9003056050843736145988) (lf 13356032135)) (node (lf 10994736874783114616842) (lf 1135024766928781398) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 14027366541) (lf 882780300131205128) (lf 14027366541) (lf 14027366541)) (node (lf 139104396091565) (lf 8707691942095406694412) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13892722831) (lf 3342685) (lf 13892722831) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 95667980976156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832787653) (lf 1004400584578973734) (lf 14832787653) (lf 14832787653)) (node (lf 1675407238955417652) (lf 134148203937812) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 3959660571) (lf 864780748316999696) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648923) (lf 95669054717996) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843421) (lf 1062972119552196658) (lf 1843421) (lf 1843421)) (node (lf 114852675792889672658288700) (lf 114361155321906) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6509830161) (lf 113262784528436) (lf 6509830161) (lf 6509830161)) (node (lf 11806492703664705568800) (lf 1008919572671742004) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638241477) (lf 127550328922200) (lf 15638241477) (lf 15638241477)) (node (lf 17248952545) (lf 134156257230956) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 155655) (lf 3244301) (lf 8117414170323392626744) (lf 155655)) (node (lf 1315106069726691332) (lf 1008913531129298998) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 1459221259480481796) (lf 113262583201856) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1908841) (lf 101164197019656) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3547567) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723179) (lf 7600815242275805528080) (lf 59927477723179) (lf 59927477723179)) (node (lf 100949364644900102929465358) (lf 909804096918732812) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 945849385739436052) (lf 16040714415) (lf 16040714415))) (node (node (lf 936828446616682632) (lf 3285391) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424767508503) (lf 9298023790048298139676) (lf 65424767508503) (lf 65424767508503)) (node (lf 999917328870719638) (lf 12819300408) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880279) (lf 9002812839971183280166) (lf 16577880279) (lf 16577880279))) (node (node (lf 51129237020685) (lf 13087506460) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064504349) (lf 9298023798844391161900) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555800657) (lf 945863680263340100) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445872513900345000124) (lf 114361826410556) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 872488965) (lf 3473693) (lf 8117504242315940200504) (lf 872488965)) (node (lf 8486285992611741450374) (lf 981890282822516800) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 123159664394326) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7181262891) (lf 6789149493632830849036) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887652997285959254020) (lf 3260747) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1433647) (lf 1008885487811067920) (lf 1433647) (lf 1433647)) (node (lf 62128917192721) (lf 1098983321835044876) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419314385) (lf 891810587452260372) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 29139004465157) (lf 3187075) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653868811560468630) (lf 7084324435803647606824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139091) (lf 14094426194) (lf 138003542139091) (lf 138003542139091)) (node (lf 140753999036600) (lf 8707854085975643488294) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 990895282651873420) (lf 11275624488) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557187741) (lf 1135002771930906670) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892581) (lf 1004417079669555274) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 13288276038) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4764803079) (lf 3326247) (lf 7748542341442337062972) (lf 4764803079)) (node (lf 128105521160329) (lf 16913031292) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027415749) (lf 8855446081551400173658) (lf 14027415749) (lf 14027415749)) (node (lf 13429734148749317144620) (lf 127552744914956) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11611119757) (lf 3424599) (lf 11611119757) (lf 11611119757)) (node (lf 32439284441139) (lf 8265123208911926280208) (lf 32439284441139) (lf 32439284441139)) (node (lf 63228026183699) (lf 122609640030228) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846332147) (lf 1098981670956531732) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642887) (lf 102265520676922) (lf 14429642887) (lf 14429642887)) (node (lf 1515689) (lf 113260972589096) (lf 1515689) (lf 1515689)) (node (lf 1567320846489067610) (lf 860288695843356722) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16846250171) (lf 7748461266753439596586) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826971) (lf 1080958479508570156) (lf 1826971) (lf 1826971)) (node (lf 516155) (lf 12482723892) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 990906273606893648) (lf 7315726437) (lf 7315726437)) (node (lf 8658067553) (lf 14093582418) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9740061023700435124228) (lf 3506487) (lf 9002956978249003581520) (lf 9740061023700435124228)) (node (lf 129204361732267) (lf 1135026963804553306) (lf 129204361732267) (lf 129204361732267)) (node (lf 15906611397) (lf 936853734980976648) (lf 15906611397) (lf 15906611397)) (node (lf 15906676909) (lf 8707709956493916209164) (lf 15906676909) (lf 15906676909))) (node (node (lf 13892706439) (lf 3473761) (lf 13892706439) (lf 13892706439)) (node (lf 4094074931) (lf 10469408796) (lf 4094074931) (lf 4094074931)) (node (lf 134155184259268) (lf 1004413778718703654) (lf 134155184259268) (lf 134155184259268)) (node (lf 16980549875) (lf 8707628905994274553894) (lf 16980549875) (lf 16980549875))) (node (node (lf 6107389979) (lf 963859940119330832) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393243) (lf 837764092583641132) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101304989) (lf 1004410481391730744) (lf 15101304989) (lf 15101304989)) (node (lf 139105067245805) (lf 129754318340146) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12953329821) (lf 123156241842228) (lf 12953329821) (lf 12953329821)) (node (lf 1153027620231151800) (lf 1008926169741606964) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 1062970465587028060) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 7748461271151486107698) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3375377) (lf 882806687940509752) (lf 1138821)) (node (lf 30239724216359) (lf 864793393975787578) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613957) (lf 138551351017536) (lf 1613957) (lf 1613957)) (node (lf 1621353597059760168) (lf 9127526408) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 11476787339) (lf 3260741) (lf 11476787339) (lf 11476787339)) (node (lf 7315234829) (lf 774698304234946576) (lf 7315234829) (lf 7315234829)) (node (lf 114912858267791) (lf 1004417075508805644) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722695761) (lf 12616957972) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 123155772080156) (lf 65424633159703) (lf 65424633159703)) (node (lf 189122443157590) (lf 14966816828) (lf 189122443157590) (lf 189122443157590)) (node (lf 16577650871) (lf 8117396146029278461990) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280084) (lf 981874339434151964) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 138550008840236) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564942032) (lf 1062957271447494724) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1056891) (lf 127555966140476) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1409392645) (lf 3473695) (lf 8707809059874974351416) (lf 1409392645)) (node (lf 3825541159) (lf 13825761358) (lf 3825541159) (lf 3825541159)) (node (lf 50033081278475) (lf 131956025983066) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726059) (lf 7674611223571009454092) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731940491) (lf 3408207) (lf 9731940491) (lf 9731940491)) (node (lf 11142328850567594852366) (lf 102264245534736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16174948559) (lf 1826836) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011731837136) (lf 1044932977064558612) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10182836931262867980292) (lf 3416479) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953558569) (lf 9297933724652820332584) (lf 35737953558569) (lf 35737953558569)) (node (lf 120410684874907) (lf 14765514844) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 108863060230186) (lf 8389615707) (lf 8389615707))) (node (node (lf 221199) (lf 1080956280485314600) (lf 221199) (lf 221199)) (node (lf 139100906021021) (lf 9298023799943902789678) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876131) (lf 122609103208522) (lf 1876131) (lf 1876131)) (node (lf 2056431) (lf 114362765934666) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9597689991) (lf 3309867) (lf 8707809062073997606972) (lf 9597689991)) (node (lf 1044936279962468488) (lf 1008919577168183374) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14832722117) (lf 122609640030271) (lf 14832722117) (lf 14832722117)) (node (lf 139104396091627) (lf 8117369110137863028748) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301739535) (lf 3359067) (lf 5301739535) (lf 5301739535)) (node (lf 11289920815357093109778) (lf 774704901304713244) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 12470512453668770955282) (lf 129755190755348) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880243) (lf 1098986069003108372) (lf 16577880243) (lf 16577880243))) (node (node (lf 101165808402568) (lf 138549404860483) (lf 101165808402568) (lf 101165808402568)) (node (lf 67624059232299) (lf 131952670539816) (lf 67624059232299) (lf 67624059232299)) (node (lf 15101305051) (lf 1004411580500721714) (lf 15101305051) (lf 15101305051)) (node (lf 68727732019293) (lf 8707709972986590625834) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1564815) (lf 1008913530592428078) (lf 1564815) (lf 1564815)) (node (lf 1564859) (lf 1008911876090232884) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 1098992671106433104) (lf 7852630117) (lf 7852630117)) (node (lf 8657838145) (lf 15570108504) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 92918464454791) (lf 3359035) (lf 92918464454791) (lf 92918464454791)) (node (lf 102816082649227) (lf 1135030262339436640) (lf 102816082649227) (lf 102816082649227)) (node (lf 1062970472298791108) (lf 860280996711710732) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7584211023) (lf 7748542315054057996300) (lf 7584211023) (lf 7584211023))) (node (node (lf 44531361898509) (lf 3162467) (lf 44531361898509) (lf 44531361898509)) (node (lf 4094107701) (lf 1080949679992504348) (lf 4094107701) (lf 4094107701)) (node (lf 134155184259268) (lf 1062972118746890278) (lf 134155184259268) (lf 134155184259268)) (node (lf 2072821) (lf 107763280150566) (lf 2072821) (lf 2072821))) (node (node (lf 14698127515) (lf 1008913528579162128) (lf 14698127515) (lf 14698127515)) (node (lf 138001260044443) (lf 981879282806980652) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980353181) (lf 891817742196850748) (lf 16980353181) (lf 16980353181)) (node (lf 139105067049149) (lf 108863999754296) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1843361) (lf 138546787147828) (lf 1843361) (lf 1843361)) (node (lf 1597507) (lf 113261912113206) (lf 1597507) (lf 1597507)) (node (lf 7986798631) (lf 630578715964833800) (lf 7986798631) (lf 7986798631)) (node (lf 3285391) (lf 7674692309255023198258) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3522833) (lf 8117459206319666413624) (lf 1204359)) (node (lf 10847144912192706764806) (lf 963877535123947578) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12027736546106338197510) (lf 9298167925027583557696) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145189) (lf 134149546344456) (lf 16175145189) (lf 16175145189))) (node (node (lf 1155085) (lf 3211591) (lf 1155085) (lf 1155085)) (node (lf 130304812884139) (lf 8855211853688846254096) (lf 130304812884139) (lf 130304812884139)) (node (lf 8191291231262545068174) (lf 1004418175020449804) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132323242064) (lf 13959299092) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5570453523) (lf 3539315) (lf 5570453523) (lf 5570453523)) (node (lf 101717107859607) (lf 8265069172313467502620) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 13289119814) (lf 1794139) (lf 1794139)) (node (lf 17248985321) (lf 7674692302657953431590) (lf 17248985321) (lf 17248985321))) (node (node (lf 121508719730843) (lf 1080953531236483100) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221912093) (lf 8265123224305089069100) (lf 35738221912093) (lf 35738221912093)) (node (lf 1153045214564843680) (lf 936857586962661446) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1007727) (lf 114362363281476) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 7305793462074738245692) (lf 4630683653)) (node (lf 3825541129) (lf 14631329882) (lf 3825541129) (lf 3825541129)) (node (lf 12175328519691862294538) (lf 138554572243056) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250155) (lf 103363488743436) (lf 16846250155) (lf 16846250155))) (node (node (lf 86321394720901) (lf 3211601) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971407) (lf 113259361976336) (lf 131403384971407) (lf 131403384971407)) (node (lf 16175079633) (lf 105015977410580) (lf 16175079633) (lf 16175079633)) (node (lf 7852679251) (lf 936849882931986452) (lf 7852679251) (lf 7852679251))) (node (node (lf 5838921751) (lf 3359103) (lf 5838921751) (lf 5838921751)) (node (lf 12953526455) (lf 864783491727261736) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675162) (lf 15570108511) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 11409227818) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319067) (lf 837764099630121004) (lf 1319067) (lf 1319067)) (node (lf 139100905906333) (lf 123156980039726) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892515) (lf 1062960569982378058) (lf 1892515) (lf 1892515)) (node (lf 2023647) (lf 129755928952906) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11208351879) (lf 3408175) (lf 9003002003250161090620) (lf 11208351879)) (node (lf 25841543503883) (lf 1135020368882270286) (lf 25841543503883) (lf 25841543503883)) (node (lf 14832722061) (lf 12818907144) (lf 14832722061) (lf 14832722061)) (node (lf 15906726061) (lf 7305739392490930634764) (lf 15906726061) (lf 15906726061))) (node (node (lf 5301985295) (lf 3178845) (lf 5301985295) (lf 5301985295)) (node (lf 837769598262853778) (lf 8264916049926136627228) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16309248211) (lf 134155384815636) (lf 16309248211) (lf 16309248211)) (node (lf 9224480056519836713138) (lf 111056580591636) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101165808402568) (lf 89619861766160) (lf 101165808402568) (lf 101165808402568)) (node (lf 94905178124558541550665770) (lf 8855446054063609479208) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853149) (lf 990889780932476978) (lf 14832853149) (lf 14832853149)) (node (lf 68727329235005) (lf 101167015591986) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 2214830097) (lf 1335348) (lf 2214830097) (lf 2214830097)) (node (lf 11806208975238779568160) (lf 14630469684) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 958565) (lf 1004423677276291154) (lf 958565) (lf 958565)) (node (lf 17249050817) (lf 129757136912476) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11342520453) (lf 3522875) (lf 11342520453) (lf 11342520453)) (node (lf 8633859947400709554314) (lf 7084252365015470014480) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970471896088716) (lf 860285394758287372) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175194347) (lf 8117513225325939146764) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035389081661512728584) (lf 3211625) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 4094074901) (lf 9297978754052024352796) (lf 4094074901) (lf 4094074901)) (node (lf 65426915254355) (lf 882798991828877354) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986896983) (lf 115459861659686) (lf 7986896983) (lf 7986896983))) (node (node (lf 14698111115) (lf 774708756574732316) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 7084369473998944649260) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778331) (lf 990895278490615868) (lf 778331) (lf 778331)) (node (lf 141304224653501) (lf 12348751928) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1368227) (lf 12215148598) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 105565599039546) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 8707493781512778776584) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 882803389405626418) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 1098976173398622258) (lf 155653)) (node (lf 6778429485) (lf 981884785264377910) (lf 6778429485) (lf 6778429485)) (node (lf 1613893) (lf 138550948364346) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 93467615510536) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033271307) (lf 3473729) (lf 5033271307) (lf 5033271307)) (node (lf 3020251149) (lf 6346436645261274316816) (lf 3020251149) (lf 3020251149)) (node (lf 44535523139599) (lf 882782499154460684) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943791) (lf 91265370996756) (lf 16040943791) (lf 16040943791))) (node (node (lf 114908697043081) (lf 3244397) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772796967) (lf 105563585773596) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 1062972119015325738) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023655) (lf 134151559610406) (lf 2023655) (lf 2023655))) (node (node (lf 51129237069837) (lf 837759151358033948) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026781) (lf 9297996777246626889772) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827031) (lf 909834883244310596) (lf 1827031) (lf 1827031)) (node (lf 139104127525053) (lf 107764756545596) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1335443) (lf 3326229) (lf 8707773031077955321912) (lf 1335443)) (node (lf 127005875364007) (lf 12886237248) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575865442498) (lf 131955220676686) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925227) (lf 891789696731086860) (lf 1925227) (lf 1925227))) (node (node (lf 9887580933094851559428) (lf 3162443) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 129753983303820) (lf 9664102416) (lf 129753983303820) (lf 129753983303820)) (node (lf 62128917192783) (lf 1062954524816015372) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419347177) (lf 15838576660) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161436819) (lf 3342709) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 774711498374479912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961242) (lf 13960208464) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153056760913526968) (lf 8707773021182350671910) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 990879889489084556) (lf 819747502097350696) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570810909) (lf 11677368366) (lf 68723570810909) (lf 68723570810909)) (node (lf 942183) (lf 1099000917913403462) (lf 942183) (lf 942183)) (node (lf 115457138689183988937637950) (lf 129755526299716) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1105927) (lf 3162407) (lf 7453376421863937851452) (lf 1105927)) (node (lf 101716168335497) (lf 16107724912) (lf 101716168335497) (lf 101716168335497)) (node (lf 15772246155) (lf 8265123247394833252438) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930661) (lf 115458116829196) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11611021453) (lf 3227987) (lf 11611021453) (lf 11611021453)) (node (lf 1071961176664227982) (lf 138548129792016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 114355585286164) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 936852081955274772) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282159251) (lf 3539327) (lf 12282159251) (lf 12282159251)) (node (lf 12953526441) (lf 1134999473396023336) (lf 12953526441) (lf 12953526441)) (node (lf 53332555816989) (lf 16376127604) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315739) (lf 6936777505910978658346) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269911) (lf 963864889196724268) (lf 1269911) (lf 1269911)) (node (lf 1135011022429847708) (lf 12214255668) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1597603) (lf 114355585351760) (lf 1597603) (lf 1597603)) (node (lf 9445859000902036996286) (lf 127557308317776) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1122313) (lf 3359031) (lf 9003074065242245660740) (lf 1122313)) (node (lf 10994736881380184383498) (lf 1008926174237950042) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 15906611409) (lf 891817738707189768) (lf 15906611409) (lf 15906611409)) (node (lf 16175177901) (lf 9002839847275296391180) (lf 16175177901) (lf 16175177901))) (node (node (lf 11745222795) (lf 3318163) (lf 11745222795) (lf 11745222795)) (node (lf 3825639475) (lf 819740897712701468) (lf 3825639475) (lf 3825639475)) (node (lf 16443482323) (lf 882796792805621798) (lf 16443482323) (lf 16443482323)) (node (lf 1675403390463279156) (lf 1099005860212703252) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 6107144219) (lf 10939924496) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393267) (lf 8264925065921484406828) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980386013) (lf 1098983324385181746) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672121417788) (lf 11946098738) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6510092321) (lf 117660831105076) (lf 6510092321) (lf 6510092321)) (node (lf 106115557171361) (lf 1080977167783411764) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443613413) (lf 129749620613208) (lf 16443613413) (lf 16443613413)) (node (lf 17248952513) (lf 6936804531906789441586) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 155659) (lf 3260685) (lf 9002857885863061717048) (lf 155659)) (node (lf 1315106070263562244) (lf 1080963977066709046) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1459221259480481796) (lf 119859653066816) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129454243881) (lf 103363220307976) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10403029131) (lf 3178821) (lf 10403029131) (lf 10403029131)) (node (lf 59926403964941) (lf 8264898028930557345808) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929432590) (lf 1004413776973873164) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855513644349823500462) (lf 93464394285076) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 936836693155233932) (lf 3375473) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 30239992635415) (lf 113260167282716) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951382) (lf 12348809272) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880247) (lf 6936804525309719674918) (lf 16577880247) (lf 16577880247))) (node (node (lf 51131384569877) (lf 927831143905607708) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860085) (lf 113261241024556) (lf 68723570860085) (lf 68723570860085)) (node (lf 106390194929471084095537184) (lf 107758515585092) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445872513899808129212) (lf 115461338054716) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 8707800052675719594040) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 1008911880586788928) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466157489704943750) (lf 131955757547606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 7748380185467472363532) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887652997286160605188) (lf 3293515) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 25841409253391) (lf 1080943082922737680) (lf 25841409253391) (lf 25841409253391)) (node (lf 1513262256791076880) (lf 105014769303572) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 9445818464107210014928) (lf 936846584397053972) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1243008891726479364) (lf 3219847) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1515577) (lf 94569274638376) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 14966997074) (lf 121510733439131) (lf 121510733439131)) (node (lf 140753864818872) (lf 101166478721066) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 990895282853224588) (lf 13087604776) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 139101174472891) (lf 100067235512366) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925349) (lf 945866978798223434) (lf 1925349) (lf 1925349)) (node (lf 2105567) (lf 127556637229126) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2617434119) (lf 3424553) (lf 7748569363040101335100) (lf 2617434119)) (node (lf 101166412513416) (lf 963883583041880142) (lf 101166412513416) (lf 101166412513416)) (node (lf 14832771275) (lf 9298167939321234718810) (lf 14832771275) (lf 14832771275)) (node (lf 13429788193594314407980) (lf 129751768203276) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 6346382602072256233604) (lf 3178841) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 63225878470707) (lf 756690502795198492) (lf 63225878470707) (lf 63225878470707)) (node (lf 12470512453668972421186) (lf 14965997588) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16443662547) (lf 891820483057057812) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905047) (lf 105564055560256) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 117659019165736) (lf 1531963) (lf 1531963)) (node (lf 1567305453124927516) (lf 860290894866645042) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846119099) (lf 828755795830571050) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237135) (lf 1135001675037114412) (lf 1237135) (lf 1237135)) (node (lf 516151) (lf 1135009369000722484) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 1004423677142073424) (lf 7852597349) (lf 7852597349)) (node (lf 8658067521) (lf 120960372670546) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1188972292462395396) (lf 3178809) (lf 8560280156475442823248) (lf 1188972292462395396)) (node (lf 102815948431499) (lf 1135026965952036954) (lf 102815948431499) (lf 102815948431499)) (node (lf 14832672909) (lf 1062954524547579912) (lf 14832672909) (lf 14832672909)) (node (lf 16980484269) (lf 7305793435686459179020) (lf 16980484269) (lf 16980484269))) (node (node (lf 13892968591) (lf 3490145) (lf 13892968591) (lf 13892968591)) (node (lf 3557187605) (lf 927827290380206108) (lf 3557187605) (lf 3557187605)) (node (lf 14765670596) (lf 1004418176765280294) (lf 14765670596) (lf 14765670596)) (node (lf 2007283) (lf 97867675353126) (lf 2007283) (lf 2007283))) (node (node (lf 10537361555) (lf 963877532305375248) (lf 10537361555) (lf 10537361555)) (node (lf 102816351084699) (lf 864785690750517292) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218653) (lf 122607895248952) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245757) (lf 134152364916786) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15100813469) (lf 123158389325876) (lf 15100813469) (lf 15100813469)) (node (lf 9445602264933595545760) (lf 1080987063388209204) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047274567) (lf 1062972122370768988) (lf 7047274567) (lf 7047274567)) (node (lf 3195139) (lf 828760193877082162) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3408145) (lf 9002893914660080746552) (lf 1204357)) (node (lf 30239724199943) (lf 12483584058) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630279) (lf 8265123235300205346880) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 120955406614536) (lf 16175145191) (lf 16175145191))) (node (node (lf 11476885643) (lf 3293509) (lf 11476885643) (lf 11476885643)) (node (lf 59927477723149) (lf 94567664025616) (lf 59927477723149) (lf 59927477723149)) (node (lf 131405532717255) (lf 945832893065191436) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991999184976) (lf 13153894420) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1812111379) (lf 3506545) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 131951865233436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 189122443157590) (lf 13154902084) (lf 189122443157590) (lf 189122443157590)) (node (lf 16577896681) (lf 8707691956389057855526) (lf 16577896681) (lf 16577896681))) (node (node (lf 85837127663781805736280076) (lf 981891931620196380) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738221977645) (lf 8265069181109560524844) (lf 35738221977645) (lf 35738221977645)) (node (lf 1013431976714698912) (lf 1098986074036666436) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1056879) (lf 129754989428796) (lf 1056879) (lf 1056879)))) (node (node (node (lf 106501) (lf 3490079) (lf 1062950674377670712) (lf 106501)) (node (lf 2751782921) (lf 13826023502) (lf 2751782921) (lf 2751782921)) (node (lf 12175328519692063694914) (lf 138553095848026) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943819) (lf 765688908372852748) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293049483) (lf 3457359) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142328850567594819598) (lf 105562780467216) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14027448465) (lf 105015306240020) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011731804368) (lf 1098976173398310932) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1243022086335799300) (lf 3441021) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 35737953542185) (lf 783718697629237288) (lf 35737953542185) (lf 35737953542185)) (node (lf 138003407855771) (lf 14764728412) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615675) (lf 111062083518506) (lf 8389615675) (lf 8389615675))) (node (node (lf 778267) (lf 1134999476013858856) (lf 778267) (lf 778267)) (node (lf 106115557073053) (lf 113261375242286) (lf 106115557073053) (lf 106115557073053)) (node (lf 1925351) (lf 990902975072010314) (lf 1925351) (lf 1925351)) (node (lf 2056415) (lf 13556711498) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10134560903) (lf 3326251) (lf 1044938474623008828) (lf 10134560903)) (node (lf 127555698237576) (lf 1008919579315667022) (lf 127555698237576) (lf 127555698237576)) (node (lf 15906463941) (lf 860264503768612872) (lf 15906463941) (lf 15906463941)) (node (lf 16175177963) (lf 8707664920497642422284) (lf 16175177963) (lf 16175177963))) (node (node (lf 3154239499) (lf 3391835) (lf 3154239499) (lf 3154239499)) (node (lf 102816619585683) (lf 7084324429206577840156) (lf 102816619585683) (lf 102816619585683)) (node (lf 14698602707) (lf 129749620613140) (lf 14698602707) (lf 14698602707)) (node (lf 16846315731) (lf 909835981346619412) (lf 16846315731) (lf 16846315731))) (node (node (lf 10738647176) (lf 734172510832263184) (lf 10738647176) (lf 10738647176)) (node (lf 32439015923739) (lf 138549740404776) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103322218715) (lf 1004413779524010034) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889492573) (lf 7674755355251759988778) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1826959) (lf 100066497314868) (lf 1826959) (lf 1826959)) (node (lf 1564855) (lf 1080969471201902644) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 1099000918584492112) (lf 7315693637) (lf 7315693637)) (node (lf 2105597) (lf 15838576728) (lf 2105597) (lf 2105597)))) (node (node (node (lf 11342520455) (lf 3391803) (lf 11342520455) (lf 11342520455)) (node (lf 129205167022219) (lf 1135030264486920288) (lf 129205167022219) (lf 129205167022219)) (node (lf 990906280788394124) (lf 1004396184787566604) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7584210991) (lf 8707773006888699510796) (lf 7584210991) (lf 7584210991))) (node (node (lf 44531361882121) (lf 3228003) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825639445) (lf 1134992876326256668) (lf 3825639445) (lf 3825639445)) (node (lf 16376365252) (lf 1099000915765919782) (lf 16376365252) (lf 16376365252)) (node (lf 2007269) (lf 108862791794726) (lf 2007269) (lf 2007269))) (node (node (lf 12550627475) (lf 1080953530431176720) (lf 12550627475) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 1008900880973856812) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353181) (lf 936853738470637628) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719085) (lf 111063023042616) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12953329809) (lf 138551552344116) (lf 12953329809) (lf 12953329809)) (node (lf 565315) (lf 123157516910646) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 76974940848136) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 846774592386596914) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335431) (lf 3178773) (lf 8707755016679445807160) (lf 1335431)) (node (lf 100617059377319) (lf 981886984287633466) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736550504384708614) (lf 9298239982621621616704) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789388457) (lf 8117414143935113560072) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 15944059559947) (lf 3227975) (lf 15944059559947) (lf 15944059559947)) (node (lf 130303739125901) (lf 783705503489703952) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125297806) (lf 122604942458892) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380161132323209296) (lf 14093533204) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12013723795) (lf 3178869) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 8855419025868775440412) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398278219) (lf 13288333382) (lf 51133398278219) (lf 51133398278219)) (node (lf 17248985273) (lf 846767995316830246) (lf 17248985273) (lf 17248985273))) (node (node (lf 103914654638221) (lf 1134996726765027356) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311917) (lf 9298140892434703007788) (lf 68723839311917) (lf 68723839311917)) (node (lf 843877) (lf 1004417079401119814) (lf 843877) (lf 843877)) (node (lf 1007711) (lf 115461874925636) (lf 1007711) (lf 1007711)))) (node (node (node (lf 565253) (lf 3227941) (lf 7674728343549600366652) (lf 565253)) (node (lf 7046897705) (lf 15033720928) (lf 7046897705) (lf 7046897705)) (node (lf 14698537163) (lf 8265105228598277226574) (lf 14698537163) (lf 14698537163)) (node (lf 15772246187) (lf 107761535320076) (lf 15772246187) (lf 15772246187))) (node (node (lf 95117487743109) (lf 3244369) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384938639) (lf 117657408552976) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206673) (lf 107764957872148) (lf 15101206673) (lf 15101206673)) (node (lf 7852679219) (lf 945857082320945172) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237139) (lf 3383707) (lf 1237139) (lf 1237139)) (node (lf 12953526455) (lf 11274715176) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029609626) (lf 15571083368) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 120957688315946) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319063) (lf 864785697394393132) (lf 1319063) (lf 1319063)) (node (lf 864795044787617948) (lf 131953073193006) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1990891) (lf 1062972121162809418) (lf 1990891) (lf 1990891)) (node (lf 2023615) (lf 134153975529546) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355835527) (lf 3457327) (lf 909834882774548548) (lf 13355835527)) (node (lf 58827026571307) (lf 981902379597906006) (lf 58827026571307) (lf 58827026571307)) (node (lf 15906463885) (lf 860285394489851912) (lf 15906463885) (lf 15906463885)) (node (lf 139104396091621) (lf 7674674273965792755724) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731956875) (lf 3244381) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376620322978) (lf 9297933718055750565916) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14698569875) (lf 1004396186532397094) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 990906273405468692) (lf 2007157) (lf 2007157))) (node (node (lf 12349341832) (lf 107212047810576) (lf 12349341832) (lf 12349341832)) (node (lf 94905178124558541550665754) (lf 783720896652492844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 1004423675128807474) (lf 16980353243) (lf 16980353243)) (node (lf 68726792364093) (lf 103366038880306) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 4362346525) (lf 548916) (lf 4362346525) (lf 4362346525)) (node (lf 11806492703664705601592) (lf 15033172020) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 827461) (lf 1062972121699680338) (lf 827461) (lf 827461)) (node (lf 2105585) (lf 134155183489116) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11342585993) (lf 3350935) (lf 11342585993) (lf 11342585993)) (node (lf 8633913990596238000266) (lf 85771570872336) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1062970472298741900) (lf 1004400582834143244) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16175194343) (lf 8707809035685718540300) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035389081661512712200) (lf 3260777) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 7852236853) (lf 7084387479601361141788) (lf 7852236853) (lf 7852236853)) (node (lf 48934106587159) (lf 891817740988891178) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986896951) (lf 11140792358) (lf 7986896951) (lf 7986896951))) (node (node (lf 14698373275) (lf 89620667072540) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 100067101294636) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778327) (lf 1098983325056270396) (lf 778327) (lf 778327)) (node (lf 141304224522429) (lf 120958627840056) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1400995) (lf 13087719478) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 8265006138411358617658) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 9126969352) (lf 15638257831) (lf 15638257831)) (node (lf 3178761) (lf 8117477217419641045042) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 548869) (lf 3178765) (lf 9003056040948131495986) (lf 548869)) (node (lf 1315079681447624708) (lf 981891933365026870) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 178127595151426) (lf 8265105217603160948794) (lf 178127595151426) (lf 178127595151426)) (node (lf 15503777959) (lf 7231889363602151653384) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885902347) (lf 3506497) (lf 2885902347) (lf 2885902347)) (node (lf 7315234859) (lf 756683905725431824) (lf 7315234859) (lf 7315234859)) (node (lf 43435743043599) (lf 891817738975625228) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 11408850964) (lf 16040911055) (lf 16040911055))) (node (node (lf 114909770817673) (lf 3260781) (lf 114909770817673) (lf 114909770817673)) (node (lf 31339772698647) (lf 8043645193033766928412) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 12819251250) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023639) (lf 6936777503711955402790) (lf 2023639) (lf 2023639))) (node (node (lf 51129505521685) (lf 864780749122306076) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723839311931) (lf 105564659515436) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827023) (lf 936856487451033668) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131228) (lf 108864268189756) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597587) (lf 3375389) (lf 9002920936257845018680) (lf 1597587)) (node (lf 6715398561535624495238) (lf 13087801408) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 963883583311200390) (lf 138552290541646) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742795) (lf 945832893064839180) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887652990688889487364) (lf 3195211) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1062952877763674252) (lf 927820693310439440) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412305) (lf 1062926485121916940) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057856721) (lf 16375513108) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 945853788618670227) (lf 3252619) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 9076653869361651925142) (lf 6715389554328785485864) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357895706) (lf 13959422032) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140753999134904) (lf 8117504232420335550502) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 990895282853224602) (lf 837761900606865448) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570745373) (lf 927837185984856110) (lf 68723570745373) (lf 68723570745373)) (node (lf 942187) (lf 936859785985917002) (lf 942187) (lf 942187)) (node (lf 2105595) (lf 134153572876356) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1543577607) (lf 3227943) (lf 7748524327043827548220) (lf 1543577607)) (node (lf 128105521160359) (lf 16912769148) (lf 128105521160359) (lf 128105521160359)) (node (lf 129207314800843) (lf 8855446079352376918102) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930605) (lf 9395961868) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10537246853) (lf 3277139) (lf 10537246853) (lf 10537246853)) (node (lf 8781505959233624260750) (lf 8265069165716397735952) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 63228026216531) (lf 122609505796116) (lf 63228026216531) (lf 63228026216531)) (node (lf 111830139851395719213236274) (lf 103359999082516) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14429642899) (lf 92369916026920) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 102265856147496) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605853) (lf 16375513183) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315707) (lf 6936804527508742930474) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269903) (lf 981879287706239020) (lf 1269903) (lf 1269903)) (node (lf 1135012671898615964) (lf 1135007169977434164) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 8929278100447367282850) (lf 122609505861712) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105473) (lf 129756331606096) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9740061023700435124228) (lf 3408183) (lf 7748569370736682729546) (lf 9740061023700435124228)) (node (lf 102816082665643) (lf 1008926176385433690) (lf 102816082665643) (lf 102816082665643)) (node (lf 14832771213) (lf 909832137216704520) (lf 14832771213) (lf 14832771213)) (node (lf 16980484325) (lf 7305757406889440149516) (lf 16980484325) (lf 16980484325))) (node (node (lf 13892706443) (lf 3375457) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579221) (lf 837755296490618908) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443400389) (lf 1004410480183771174) (lf 16443400389) (lf 16443400389)) (node (lf 13724936101522781798452) (lf 93469628776486) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3959644179) (lf 13087408144) (lf 3959644179) (lf 3959644179)) (node (lf 103916399583387) (lf 9297942734051098345516) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101304989) (lf 1099000916571226162) (lf 15101304989) (lf 15101304989)) (node (lf 114852565098911132447113276) (lf 120958225186866) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1319069) (lf 119857706909748) (lf 1319069) (lf 1319069)) (node (lf 141300197728417) (lf 981902372551442484) (lf 141300197728417) (lf 141300197728417)) (node (lf 15906676933) (lf 129757338239064) (lf 15906676933) (lf 15906676933)) (node (lf 17248821441) (lf 7305739413381651562546) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 9518817189505810874372) (lf 3293453) (lf 7305793459875714990136) (lf 9518817189505810874372)) (node (lf 1315106070263595012) (lf 1135007172595253302) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1459221259480481796) (lf 123158187999296) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621357445551800420) (lf 107761266884616) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11476770955) (lf 3195205) (lf 11476770955) (lf 11476770955)) (node (lf 4094009357) (lf 8855193839290336739344) (lf 4094009357) (lf 4094009357)) (node (lf 114912858300615) (lf 936853735249412108) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 11945787412) (lf 1974385) (lf 1974385))) (node (node (lf 936836693155233928) (lf 3408241) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 65424633258023) (lf 117658213859356) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553853078) (lf 12819333180) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781975) (lf 7453313359374526644262) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569869) (lf 927848736091652124) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064438813) (lf 123156845821996) (lf 33539064438813) (lf 33539064438813)) (node (lf 106390194929471084095471648) (lf 990899676537126980) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9335178535360133824700) (lf 12617187388) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 73733) (lf 3522845) (lf 9002947957855609290808) (lf 73733)) (node (lf 8486322024707295297670) (lf 1080969474624847936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 138552827412566) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 93467883945996) (lf 16846266603) (lf 16846266603))) (node (node (lf 86321394720907) (lf 3342667) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026049810471) (lf 1134986279256490000) (lf 61026049810471) (lf 61026049810471)) (node (lf 1513271052884099088) (lf 1564692) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1153054011731837160) (lf 945853783786012692) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1243022086335799314) (lf 3375485) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 35737953558581) (lf 8264916056523206393896) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733373595) (lf 1564760) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056315) (lf 103365502009386) (lf 2056315) (lf 2056315))) (node (node (lf 270363) (lf 981877088682983464) (lf 270363) (lf 270363)) (node (lf 103916399599773) (lf 102266258800686) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990885) (lf 1004418179181199434) (lf 1990885) (lf 1990885)) (node (lf 2105535) (lf 129755660517446) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4764917767) (lf 3162411) (lf 8117504244514963456060) (lf 4764917767)) (node (lf 127555698237606) (lf 981897979403911246) (lf 127555698237606) (lf 127555698237606)) (node (lf 15906513099) (lf 9298239996915272777818) (lf 15906513099) (lf 15906513099)) (node (lf 13429788191944845590572) (lf 134149814779916) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1171471) (lf 3211609) (lf 1171471) (lf 1171471)) (node (lf 63225878437907) (lf 7084306414808068325404) (lf 63225878437907) (lf 63225878437907)) (node (lf 12470404365078690807826) (lf 127556167467028) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443662515) (lf 945863679390810132) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416376969) (lf 113260637044803) (lf 12416376969) (lf 12416376969)) (node (lf 33539064487979) (lf 119858042454056) (lf 33539064487979) (lf 33539064487979)) (node (lf 1567320846287716380) (lf 882810542271004722) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 9298289549712696230074) (lf 7674692304856976687146) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1564823) (lf 11678277678) (lf 1564823) (lf 1564823)) (node (lf 516143) (lf 12885426228) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 1044949469739343952) (lf 7047258181) (lf 7047258181)) (node (lf 8657969249) (lf 129756465823826) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1188972292932182020) (lf 3211577) (lf 9003074071839315427408) (lf 1188972292932182020)) (node (lf 129205167038635) (lf 1080987066810892384) (lf 129205167038635) (lf 129205167038635)) (node (lf 15906414733) (lf 105012755857420) (lf 15906414733) (lf 15906414733)) (node (lf 9298240007368016167084) (lf 7748515293456293724172) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7600842263877932630150) (lf 3514795) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852171315) (lf 981870486713958428) (lf 7852171315) (lf 7852171315)) (node (lf 16376365266) (lf 122606687289382) (lf 16376365266) (lf 16376365266)) (node (lf 16980549875) (lf 101166210285606) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537361547) (lf 981874338628845584) (lf 10537361547) (lf 10537361547)) (node (lf 138001260109995) (lf 11543150636) (lf 138001260109995) (lf 138001260109995)) (node (lf 2072797) (lf 1099000916973879352) (lf 2072797) (lf 2072797)) (node (lf 139105067180253) (lf 103366441533496) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319057) (lf 131952334995508) (lf 1319057) (lf 1319057)) (node (lf 1153027620231151776) (lf 1135030259721961524) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047274535) (lf 1062977062656868447) (lf 7047274535) (lf 7047274535)) (node (lf 3219847) (lf 8117396152626348228658) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3457297) (lf 7453376419664914595896) (lf 1335429)) (node (lf 56628540203047) (lf 927843788759089210) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736550504854511682) (lf 9298140903429819285568) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132506789404841) (lf 127552476479496) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624500363) (lf 3342661) (lf 13624500363) (lf 13624500363)) (node (lf 11068532865973856059404) (lf 7600833256674315042832) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 113813078204559) (lf 945860934504169484) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323242088) (lf 13288128532) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3422724115) (lf 3539313) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 138548935098396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 23086178390) (lf 13154115652) (lf 23086178390) (lf 23086178390)) (node (lf 16577896633) (lf 7231970444888118886438) (lf 16577896633) (lf 16577896633))) (node (node (lf 103914386186381) (lf 1008895937198424092) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977629) (lf 8855364991469339918380) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564941984) (lf 909835989198389318) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056863) (lf 134153036005436) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 8707854095871248138296) (lf 4630618117)) (node (lf 7046766631) (lf 14362894422) (lf 7046766631) (lf 7046766631)) (node (lf 12175256455500754599946) (lf 131956428636256) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943787) (lf 97865930522636) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537246859) (lf 3490127) (lf 10537246859) (lf 10537246859)) (node (lf 96218744414351) (lf 8265006115321614434320) (lf 96218744414351) (lf 96218744414351)) (node (lf 132506252353743) (lf 122607492284436) (lf 132506252353743) (lf 132506252353743)) (node (lf 1153054011597586640) (lf 846777889042399252) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1237015) (lf 3473789) (lf 1237015) (lf 1237015)) (node (lf 1405154423445291048) (lf 95668786282536) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 9224371956933029675210) (lf 14967079004) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255332443) (lf 114360618450986) (lf 8255332443) (lf 8255332443))) (node (node (lf 188431) (lf 94568939159596) (lf 188431) (lf 188431)) (node (lf 139101174472877) (lf 117659421818926) (lf 139101174472877) (lf 139101174472877)) (node (lf 1990887) (lf 1004423676739420234) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 120959835799626) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208302727) (lf 3391789) (lf 1098981670956761148) (lf 11208302727)) (node (lf 1400875) (lf 1080977171206242382) (lf 1400875) (lf 1400875)) (node (lf 13624713357) (lf 105012487421960) (lf 13624713357) (lf 13624713357)) (node (lf 16980484331) (lf 9002812825677532119052) (lf 16980484331) (lf 16980484331))) (node (node (lf 5301723147) (lf 3490139) (lf 5301723147) (lf 5301723147)) (node (lf 133603213631667) (lf 94568469331996) (lf 133603213631667) (lf 133603213631667)) (node (lf 16309215443) (lf 129757338238996) (lf 16309215443) (lf 16309215443)) (node (lf 16846315699) (lf 108857557303316) (lf 16846315699) (lf 16846315699))) (node (node (lf 12349341846) (lf 756694357259911184) (lf 12349341846) (lf 12349341846)) (node (lf 67623924949035) (lf 8265069178910537269288) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810651) (lf 1004418177570586674) (lf 1810651) (lf 1810651)) (node (lf 68727329366109) (lf 8117504234619358806058) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8191210140627507527822) (lf 102265520603188) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564847) (lf 1135012667535654964) (lf 1564847) (lf 1564847)) (node (lf 893029) (lf 122609640079442) (lf 893029) (lf 893029)) (node (lf 17249050865) (lf 16375513176) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9731907717) (lf 3473723) (lf 9731907717) (lf 9731907717)) (node (lf 6862972516324592599178) (lf 1135039058432458864) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062963874826322060) (lf 12818939916) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7449927727) (lf 8117504218126684389388) (lf 7449927727) (lf 7449927727))) (node (node (lf 10035389073414974177288) (lf 3309923) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7852204085) (lf 7084369465202851627036) (lf 7852204085) (lf 7852204085)) (node (lf 1761367) (lf 12819185706) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 111061815083046) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111123) (lf 1134996725959720976) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 1080958476085526572) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 122608163684412) (lf 1826911) (lf 1826911)) (node (lf 141304224719037) (lf 114361557975096) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15100813457) (lf 837769597188259894) (lf 15100813457) (lf 15100813457)) (node (lf 581699) (lf 131953610063926) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 7231754255613330292744) (lf 16040927463) (lf 16040927463)) (node (lf 3318163) (lf 8117414167024857743410) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3195157) (lf 7674755362948341383224) (lf 1597575)) (node (lf 127005338443943) (lf 1008908582051905594) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821735768159698950) (lf 117661569302606) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241449) (lf 8560226073697495678984) (lf 15638241449) (lf 15638241449))) (node (node (lf 15944059559941) (lf 3260743) (lf 15944059559941) (lf 15944059559941)) (node (lf 130304812884109) (lf 95667175669776) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092566125265038) (lf 990896930777956364) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577380161132188991568) (lf 720916) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 14161207443) (lf 3228021) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 8855446047466539712540) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626206978123) (lf 14966898758) (lf 67626206978123) (lf 67626206978123)) (node (lf 16443580601) (lf 8117414160427787976742) (lf 16443580601) (lf 16443580601))) (node (node (lf 121506840682637) (lf 1135014318951071772) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311901) (lf 8855446056262632734764) (lf 68723839311901) (lf 68723839311901)) (node (lf 876645) (lf 1004418178912763974) (lf 876645) (lf 876645)) (node (lf 1007679) (lf 13154058308) (lf 1007679) (lf 1007679)))) (node (node (node (lf 9463472261) (lf 3260709) (lf 7748515319844572790844) (lf 9463472261)) (node (lf 7046766601) (lf 15033983072) (lf 7046766601) (lf 7046766601)) (node (lf 15772278987) (lf 8855401038958056620110) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 108861046964236) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731940485) (lf 3342673) (lf 9731940485) (lf 9731940485)) (node (lf 855780147877691534) (lf 119856431841296) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16174948497) (lf 107758515421204) (lf 16174948497) (lf 16174948497)) (node (lf 7986896979) (lf 101160975794196) (lf 7986896979) (lf 7986896979))) (node (node (lf 1237127) (lf 3408255) (lf 1237127) (lf 1237127)) (node (lf 12416639145) (lf 981877083783725096) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956382669815962) (lf 15839256684) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 127554758180906) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319055) (lf 11544059948) (lf 1319055) (lf 1319055)) (node (lf 1135012671898730668) (lf 138550143057966) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1925283) (lf 945870283775557712) (lf 1925283) (lf 1925283)) (node (lf 1958111) (lf 115462680232016) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208417415) (lf 3506479) (lf 945863679793578052) (lf 11208417415)) (node (lf 32438747488267) (lf 1008923977362178134) (lf 32438747488267) (lf 32438747488267)) (node (lf 14832771269) (lf 860290892048072712) (lf 14832771269) (lf 14832771269)) (node (lf 16175177957) (lf 7748461250260765179916) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956871) (lf 3277149) (lf 9731956871) (lf 9731956871)) (node (lf 1089971177395601554) (lf 783712100559470620) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16309182611) (lf 12819152934) (lf 16309182611) (lf 16309182611)) (node (lf 68727329415221) (lf 1098992666072973332) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1269787) (lf 819744752043212816) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 6862972516317008347180) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853149) (lf 1044940128856637490) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419804) (lf 107764085456946) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6509830173) (lf 1597492) (lf 6509830173) (lf 6509830173)) (node (lf 96718788228421268288241696) (lf 16107044916) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906709733) (lf 1099000918718709842) (lf 15906709733) (lf 15906709733)) (node (lf 2105569) (lf 129757942218856) (lf 2105569) (lf 2105569)))) (node (node (node (lf 756683911430455428) (lf 3375425) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8633913991695749628042) (lf 8264843985735028801552) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 860288693293219852) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 9003001976861882023948) (lf 16175194319) (lf 16175194319))) (node (node (lf 79724190736521) (lf 3309929) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325524299797) (lf 102265050841116) (lf 64325524299797) (lf 64325524299797)) (node (lf 65426915254343) (lf 936853737262678058) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986798647) (lf 120957419880486) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618171440365453450) (lf 107212853116956) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548349) (lf 7084387488397454164012) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 1099000917242314812) (lf 778319) (lf 778319)) (node (lf 139104664527069) (lf 127555697705016) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1466531) (lf 927841589735833654) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 9298023806540972556346) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 882780298318872584) (lf 16040911047) (lf 16040911047)) (node (lf 3211529) (lf 8117504239017405317170) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p33774 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8b430082c2a39f00ec20651cd91ea10328e5c1192339208e472882302612136494884c90d324a443451c9a37e1b928e3c6810d5d47160f7810ea38705c40d151c18dca10348dfc895124546f608b919ca37707ac1f751b983e20fba8dbd08912450af63e282bd03ad46d60318607085946ce07480e5005110361fa840ca3630f543848141064d46be7508f91031239228d6c3d701c242ea8d5c163032546a60bd80dd03ad469e0ef88f1032620be445882ea34b1d0c1bb45918af216428d1c67d0cf6171a8d0c3d502820c8a8cfc7a90f621e1a8cec3f5007604c447a840ca337100c1fe84f0816b05bc05a81a2a3331614423918f0e1e143a8cbc4010c7a171a8cac5b9003e08b21bcc3d306f1215643e8854a32746248c8c1e7038a069a8c7c0570459463630286010f89462e1338376a313079c0a951878e860de2887c7d7221d0fb63ed83eca30b17b4025861300da460e47f880391ca200a8c0c1ef02b545fe0a08328a2fb0ffc2fd8428a16307ec2fe822890b342c442c517b81a20ad2360c5f30d820c3c2d4821b0ff623e21bdc3d306f545e61e9874306f545de0b881a8a2d318f404b827c858b0f5c16240a3810618a4051916922d545d67178e3b051639328b9c5cf0c2545c6160916f8d121a142e3516d89f2145a8b5c08304c9103e146840ea1e318a404190f104ca45a68578806a2cf1ec43d3872aa2cb1f243b151638286143284dc3f90c56426c8af440b806e102a8b0c1bb038a05528afc08904c9103e2ea862907ea020c01b8265109e103a44ac8e5112945760dd81c502b5456e08c8039060243448acd0c902614226472882291eb225c412c87d104921462da85b70e9d211e3039088902f1f6c3c641398956078c3e785790cea0f3c068834d11ce23ac49e89131062216449d88171222455c15a80f901f61a6c34e82570bde0124041802b0c52172c132885310a2239449387f511ea211c00785a9043604e437e81b90f4a057c397837aa2af19d41e780d10565243e4988933121d45561dc91538fb60fba1f0c7cb079207941ce83e0a2a319d4323869a87bf1f341ef514f8af21f3c255858ea29b07d41f7514b87ea102e2ea840aa1e3020c87850ab8ba642aa8a4d0af1071451e35e811702620b448a2c1111039450e89687d50f89166e3f3859aa2831c6439087c490c7022413141119256218a085c111037e042a2cdc58103f2166a832c5db0bae41920aec2351de505660ac81bd02b944fe09284e0862b0f3418a513d8ffe223a88bc3c9222d44ee018840aa2730c64844511987921f3c88c9121226f21fc89ac93d10b144ce11a8e80a26323a4897c933105144b639f873d0b8d44ae77c82351c2108ae0fd822aa11307ec84443f187a21f8419e83f0a2530f441f851278e8215843c6512582ca149a891c6750d39448633a8213056912762c380ed0939447e3a284db0a7544762bc81e5222e163c88dc88711db23bc4765119879a0ccc88bc1e507c544560a081f10676056a889c73b02d60d72888c3d30e96443e33d87c4a21b160c1e9874d0f89442e379878a835b1b6409282de835706ac0dd81aca1db16a4876864ea2130bc408b8132a20f174410651058bea014420e5103812a16ec2dc85b504fe05d40145101841601ac87fc83b0fff24b43ff50fd820a01fa87dc6810d6543e617e8291041d1fbe025806c8e5b223c02587ef0ffe01b2394c72d0f521ca287bc905107943d611f820aa1e71d5c32750f1805603d405350ef8fd62232876c901125623ca875c0350526083a874c6270c95439e0f881569043079c0ab47f391261fcc410812ca1cb0d9c0eb50e38816193c870c891120b249c48250dd833a040c066484fa1ba213a86fc713029a0c9a452c8a521bb24ac44650db914a24ac41c50d98bb200ec20750d78d4a1a843e250d58dae1d3417050d3823204ca868c5db0602083a867c713029a1432866c3fb0d76046426950cb8266432641f90c792162082862c0ab218722944958806a1831c5438d87c4a17f12cc85ec67f0d6542ee34082c4a1731d0429d46b7811e0332328c5810b350c6e2fe82470636017c116464d8ca2167c32646b18d621eac35b50b78c4e193a85ac5a30c211276345849ca1430f5c16147918b0e1a2c250478f8f1e1e9c3c84007800e000c850484b8b0e12723fdc7fb1095228647288a0a1671e9434e893b216324f44864899925622923f5c7eb113142be495884ea15b226c453509d8c524272855c7590c9d42a60a181d690e31fec43848c78fe6231a853c007000242962f6841aa147184c47dc7ef11f5226e3f7889aa143189c21c509f9152249c462509d9202193a84dc4390fee214a456c8a51256240215fc3d7057d1fde3fb88ac908b24ac422486d908a24ac4365099924e214284bc0fd212b23ac849c913102d42460a481450051423e09f813d00510fbe1e883eea11b034407d508b8d66177c35a508980c608b2843c583096610f424e508590e624f4497508387920f82840ce2f05263d0283fc2931c9d40360de81c503513fc67f8900d05ee0b947fc4ff185e63fc283cc2f320f141f63d787a702e20de283dc2ef1eb940368068ff185fa0bac7f8507985fa3e0a806cfe505de403283bcf950d263e4a83ac05b00be075a204c3f5081137ce0178039006a37ca839c295051638ba838c1e507bd) (ReplayFast.packedGroup 6 0x19de39a8163079615243e581df0af2239c4748873225e24841af835d032606543b2876321e6020c31486bd022e192c48090af022216a413182d10dfe19dc47b526783de0422932c4ab24214836339920ca4c7005416f526181a2497e841922101f149763a3817505b20df292dc67524a94966070925784ce428292ad22524a7481434d5251868a44a2927c82f127138ce1498e329eb305ac39d835e9c6b38d41498f58a49b1bbc3c3524b82d6149a924c1bf039a0552923c1ef0219491602b822aa3bb47742c75243835e0d7a920c5fd045548fe2b48598a38307b48e0523d82e614f291dc673091548e60b28547246f1ccc2935235887a14f2919c78109e948c687b864ea42f077c90b522f83ce06928ffc735214a19d412c890d226a21cc8ff82b2a45b038c061810ca457245434e5229887a489e0be874d0a791e563dc850e8d3f0d7c12b90a08d331a7c3ca8698a44b0774911c7d12105488640c8886a43f0384850521d8fa6420a90dc6670dee1e1a90cc18b1d45485e8a791310329485633090bea42703848fb52118fa6420c907d11b0b1d4836069848aa417038c843520992221a728dfd1bf0dd1481e062847ca40b222448b520383ee12f42cc5201a3f216428ffc1b306bd47f68da807ea3f7163c8fcc8ed122947de34090a0a3eb1a2c85051f383e6165a8f8c1f323d947be33c82b4a3db158c2cb51eb81f645ee8bd869ca3d3424c41551e7918e224a8f2c7330a49478e06987f8a3c3243c3b251df839a056a8eec76523b7248447451d9a29e475e84a80faa3ab030c0d251c18ad6166242ac855106d46d6029805503ad46a63fa8834a33307c489450978956425c8a7518b837223e28bfc0f90d3645ee40d8916a2e319fc24f51518bb2470289dc0b70051449606980faa23b244434d510f8d020b02885c87b11e1442609286d905c143f63808316a1e71d8c2e9876482730f4c09c42bd87ae0af2871c3f521c50b0e0fd82c2a1e30f548bf50dd87ae45c2051c28d014543460fd9198a14b1f248a8509b8ba643ca846c3c9223941c62c191a8928b0a3487849438e7e443a4a0c089213524fe1e7917a927b0f5c8c543df87920f7a49dc3f52275218e315886292671f9435949318af64492496c3f7214924ae01c90d0925300fc86e492780764422489c03f21f923be3ea910a87c70f241f142b3879e0aca472c1e12119163e2bc858e882f0fdc20b441d87ee107218bc3cd062d0ad61e782b488730fe421c435b87960d6a158c3cf0561235e1e4907087bb0f241ee43db87920f6a445c03b0811101e1fa840689a30fec268441987ee106220dc3f70835107e1fb841e899b0fec26644cf87f6133a293c57b0a4d122e2bf848a9063222c41848899116222243dc88b10f5218644588609037222c40d41b991de06e2416c8ef105922de47788b690fb23bc46b481991de2062007c87d001d210e43e8842902321f4408480590fa20123fac8e50fe9238647288e0901f239440749119226244245ac91311692176489885c919724a446548f3926623ca490c9331261235649988d490eb24cc43a48579266215a47bc93d11ed1fe649e87f891a724f446948b1927a22c2439c93d10e5219649e88649217242c49048df9216237a468c90b11a1237649388dc917b249c45e48a9924e22a2405c9271015233e49688ce917724b445d486f925a21ba2d4c92b0b511fa649587e8918324ac46047a592821e9248dc9450f49246649f87a491f3250c3d248f792761e92363c91b0d8d23ce48c86c68b5323cc2d4483791f216a241ac8f70b5106e641a81b8906720cc0dc4831906e06e23fcc8310371003e3fc800e8feb1fd400747f18fe2003a3f6c7ed001d1fa63f4800e9053077c2bc858f11d224cc4148163032624c439a876311ce24f443982f106b9123e224848f08f943e62e990f886b30f2c1ac435d87960d721afc3cb06bd14962bd85248a0715f428144898afe1222246c57f091910de1fc843688770fe421d443587f210d2269c3fb09a516362bc858ca34b0f4c8d250b98b0642e21f6c3d107d9463e0fd918ea2c716148b1519783fa465a8c3c3d3230d44e63039138a29f078c8a751178fa6445a8afc62b22bd44fe36c913ea1b30fd486c50eb8bae43aa86ac1ff21a9444e1e59112a20b0fdc882511f8b06447a85dc3d721750b061eb82c0858f0f5c16344a18b0e128213bc1fd04ed09ee0fe827a84f307f413c45378b0614da224c4010891126e2c3849a8933161c24c449f8b0e127a192c3d506490ca61ea832886570f54195437d87a60df21bbc3d306ed0dd61e98374845b07ec116422983f608a2117c1fb045d09f60fe827c85b707fc16d42df83fe0b7a270c40309c1089e0fd822688570ffc21545118b0a1442287c5850a1d14362c2850c86470f54191432787aa0c9a171c1ff05c50b760ff82dc85c307fc170427f83fa09fa216c3ff085910a61ff8428884b0ffc212442787fe109a284c5850a11142e2c2850a87d70f441f543e987a20fa22cbc5810b2d421e33f90868a7f160c29f453b8b0614ea29cc5830a7114f62c1853c8b2b16042ca45938b02164a2ccc5810b3146c61ff91b4a32b0d0c8d8516983fa45a22e2c5c5232945560f59154a19f161486741ad83fe06b286fc3d521bd0c6e0fd831aa3a71a0435a51d1821e016c11542c3844e)) (q (ReplayFast.packedGroup 6 0x4f429f1c3d307ae4a429f0c6bd022e4f7e09891b70dc94f7625f810ca7b71b3c16e53d9870a2f329ebd2bb01554f5604180aaa7a7202c41e4ae795d22b9c1c38af4a7a3023c13b53cf8262432488353cd8bda012c20e53c782324f1a9e2c039278945ce2f69172a79717ec21553c98d8a046c26853c78072176c9e2d15904194f0e10786e52783242c41f53bf87a60f4432780ab277b1d440c083c0a7771af437253b98f020efa9dbc7af0f7a1c8a9dac3d507ae4ece02b8226a76319d434d53af897245c29d6c39907bd4eae1e5873511ed4ea69d48bcf070e2f2a9d4c38d07322fea9d3c38702761c04165832f062a0f7c432887ea74b1f4492fc1e124bd2aee9d28abb184612a45604abb8956129455d53a5958630942538c36a7472bac5f0839317954e8601e939f880e4e7693c820aa73707f40fd82c08da71b5c36953998e6a1d929cbc039040d4e563f181f7098216629c9c7a90a1d4e460fb84c10fc6194295ac0db25694e3e0a18154a3b7150c39987cb03be4a6c1d291da8353030c0f481a8a71b07c41f4538b80da4e2687f820ca70f0124018806d270b44f4204538382fa1d3429d53818faa1bcc393458d8f9616329bfc0dd01be00a29bec5670fbe4dd20b7c16f02da4b1603b92c4a47f07cc3ec923ea6f748841f1537982c61cd41ae53778f96150c2c7537583da165a9b9c7df23d94b4e0f184a725a54dc60fa936f868e4da294ac3a704b24a529b6c54903294dae43a8918a6d31f848945367847a3f7a9b2ce0b047e3dfa9b1c4a516294c0e0ef9302973b0a4c71c4ad995b22e742a28adc95b3150c2a48ad8a6c31ccc8ee507fa0fe3f8a9afc123023e075a9aec4d50a1145de0d4917702de09f29adc547087523661e9817103ad140e3d387470e96422c2e342e98e661f4c0b5852711b2234c444887b125e235c88982e90ec5125e0e38415092e140c2628538a65315c4941932900514b9613d868325c94d6634580ed093d4d5e71d82851e5d4c5609d9314a6ab0e0c9a9c2591eb14d461af934f2105487612c83830e7605ac90e835f269f21d4440534d811e4d2a975d2eb08194d2e319827aa69344dc15952c187664b029a3c1e52439492e39d924aa68b05c48c3534383c2455c3e8913510fe0f8a9a0c73b26014c0e0b1873b0a8a0d7c9818194a58723dc961533f81a6076c253933da536425684a80f8a677114429e52cf8f9e078c967486b82761c040dc886b0629088e0748223058920ce41980f8a67300fc066533789aa1432996d32d02ee0b6a99ac04904354c5e3459316a6670afc0e6832aa65b06b499682dca66318ec13e469f8d161a7a997c7330ec94cb636b853a916b22d4475532b81960ebc8bb532982da0692993c2cb22254c96165835ca647053428753218286143a2c6c58d23b7476c3b151dd8f96477298fd1b305894c762b883b52637032c0d5531985963d7298bc0ed05894c0612c915726020d7a89dc571038a04fc09e922f250644ea98ac70106294c4e473858ea623110c0bd853ca61f056403d908f02ad4c2e21e930aa2ff1f240ed8647014245fa986c17703ad4c2e3d387ab261314f4983c1c710954bf63d487ab25f9493e9278194a60b155c9145303905a21e2980c87510b520a62a48828a5ff071c29e52fb843a0b0415f87b925f51fde246848b0bda1fdc21d52fd843a0b1497dc1cd06514be68448852a5ef181c031842aa5eb084c1988eeea5e7135421552f182ce0d72977c26723eb03b48fa52ed9022225a0b0c12902c14bae30992e991f6223a959c3d325654b9e0e3810ea5cb18f442552e38c0610aa91ac74124694b8633186b2a5bf21f40b28733037213f429252dda25e065296dc14102ad48460f292109c3f03740864e039c3e08dc70152d991aa23a296bd221222d4b568418195105a221a969c0d301f14b4693c840ca59f19cc069917ea59b3e2c1478e42a5971ecc92b514d8fca4532949c16325254b260b6816f00514b1e0ba81d6a5270e4c94952c580e200a28a9c1f522a520ce84988329167235445952c3921a1a6a960c17122f14abe33a80d1117222c440d8861121a4aba95fc67501a2239c475913521262444957d157255e03e295ec7a90f621e3295dc81112114ae612c8f2ea56f1c2c3e252b58cf2122a959c74706f21b4e36987c4a56319e415952af851a1a6a956c613255723ec41d47f78fee20d2954c63b04fd4a9e3a5837aa54b1fa441c820ea547034433a917ea5430e7c3e69082a53f076c94d8677872619da94ec0d101f14a6e2a487cb0b1d4a663ed91b8a24723ac488909311ce44d40688675224624fc11c80faa4db0e7c93652978f660dea94ac16325271cd41af52918c6609e2854c585215147063f191c0a51f1f34946d0830eca4a2e4908880a42b1f5c90a528984b20d7a404c0ab0c2623ec404469f819e06cc34f528782e648d2942c173245d4806900869aa507031c0d25281885e122a93bc0a124ed49563e892548ad31f642b49202a4ff0afc162868504f949f62ee927b807a101c10692799086225a93bc0d104b203e48ab9275a26a204a939d091065149c606d848ca4df193c0368805121149b60ee854924c949ae3f292508a7f1d3429f525183e249420b0c1610325485e0ef84ab0142453c90b88eb0366424c07c40bd817a02c4014526980fa042a37fc6650d61) (q (ReplayFast.packedGroup 6 0x42dc652877f17e22ecc166800707a60f5c10b8215106e1fa4312808104fd36061e983d116d62db41c28ad29ae70a04141829118e64f8c6524d69841e0a0414193d119ed33fe314864e99fb0e1c5b64cdf9216241a661c6410545323e8e68132991320940984c87908a0862641c6e5236e04ca635c2c918d617742ed8d9498d7345465793ed18d60c0486c889312161b9435d8d2a98ff18a43254c6d881a43843254c6b9a8a31961e983d527b5318601082da98b30a4c1054c558c52426a396c0850a3a10ea003c0071a0e509c66f4209a1ee192a003d0a70ba2001c396820918aa118c22b846d18c20fdc2f68c59041620e441e883b120a23ec6328c5f1b4e372431390b70b521d5c3628dd309ce36fa632c72d28a23152630c72d18aa115c231846f0412001c85385d119be50146d18d9b1b2e1a4c313864b1212210c1058231047e4ed46324c5599be501462c8c551a3531668538cdf046208fc6354c55a14e315410480070ba2082c41c8841107a20ec44c880f120a23ec62f8c5504121cb400390a70ba231dc692844b08be348462c8d3298bf17b4349861098b342dc313935a98ab34fc63b872d08c211542358209000e429c2e88cdf07aa0f5c62c93b500ae08c4117820b0b6a20e44208899101e317c67b93d51986020c66f94051a3631546904c5f8e5a11ac104800719be0f4c1eb8d73053609fc04080ab1a66063c6874c598e5a11841048007214e17441e983d718b608fca08820b1082203ca1280a718b20204a004c598412001c85385d119be50146398cfd18b233fc025823f01ea4402104c2090e5931761438cf698af01ac8c186108413101466f8c5f0412315a396c72d18ba31dc62fccdf050235cc1428cf698bb001c85385d119be501462e823f04162104401889512761fbc6c04c5d8e5a001c85385d119be0f4c1ea83d718da082c1078c5d046208f4175822704524ed463f8c5f003216d4630827f081a316444b88910c52020c4088905277d31b600390a70ba2210444a840d1a291cb63968d1498cf35a4420472d8e5a001c85385d118ce08fc9ce893a98cf1cb400390a70ba2337c633820b046231ae9da8c5a98cf429c2e892d098bb429c2e8943719be082c107823118ba4ed4636472d800e337c1ea83d71a2a1cb49da8057046208bc2da941f214e1744a1b8cdf1a7e31742069279220d1cb60038d1519be0a046b990a70ba25014206888d11321cb46328c59050e31b422e846918ce31ac0448c558c56120421c472d912e210c66f82811ae6001c85385d1286e501411f872d220e33f462e82872839001e01e8035000e315c62a8d1498af337c1408d7318e60a1ca1f4c55807a337c104c46f08ae5084a1f400798ae00bc01a803d214e174466f800718aa228c4218209046208f49da8c7f08de318262accdf214e00bca118035007a0004a028c551b02320c22e84691b06515c6c34c5599be429c0179423006a0004a02846f08c211546438c8f28ae3222003cc5719be429c0179423006a00f42e88007276a08c4104883b11f631dca269452800f00bc01a803d214e337ca028c6118aa3194636846308ae31ac0038c6698af315c66f942f285931fe62a942f18fd515e240841aa8ab021421c50a7a86e34e2003c481000e42b485354539a2a51462378d3ea89f31cca0d8c88a89b172c309544b8bda1842a24c0ab257642daa23c4810c56201ca22c8990871510e8568438a883214c40793d4a233036c88c543f99be0a046b98d151a7e33dc237943d850a31daa16d427285a32e41768d4aa85b0bd4a164c57807200bc62b543b823204c2a1cc75727fd50de1ea8cdf07ae42c412381cf038209240ad54358eba4ffaa19c3d307ae50a2a18c5bd04fd50b61729427196950ae17b820ca27b00c4206913d00d550a615482a1280318cc13f4835914220d242ac62b10aa457a9cfc8050fdd35ce1e983d507ae09e4a0082769ad3200c3f74d4fa762216449f4cbd807a50a41064c5da84e31746a782ed197931761e983d1007a50ac62e82eb05da0b94a1693b71ae635a41df8281273d35a601e94051ad135ce01e94050f0235a66b98d69081a1cb462f942f848a4ed2a0bd417081950b611893b5199e08fc62d4c5da84e35946af942d046208fc9da8c5ca85b4e841e983d105024f8c67c828327723532a15d42705de341aa14c83b11f645caa13c3d307aa0f5c16e82db0b6e006c1174d9587a60f546ca93db1a9d509604180a6a84750141ea83d70bd617b4117805718c950863db83d30f820f541eb8281283e16d431f822f003209daa0fc3d307ae0a04143827919ed1cb6017872ca83b441c1768cd2a8370f4c1eb94198c7a025c13f5417912e201403654158c5216a2a09c62b0871330e6e4818b1985504607a8d24a81f173417893baa81b231c44f540b8ba24ab488350ffa1fe082aa04c57f01b606e29e7c11705da4f3aa03c7b70392139c274853aa80b0f541eb94038c0e018c11754018b6a006411753ff8bae083c87b90b6a6b702149ad80aaa7fb20e4420883d1132203c4828439014e12a432553ef810a4fba9fdd2d1041d4fe62f68416a7ef016421553f5811218ac21d53f3810a02aa1e1c78503420f0a9f8c89508194fbe420880f01554fb61e983d5024a1b6417153eb840e4fa69e980a6a7cf218448d53e58972043a9e8c3d307ae) (ReplayFast.packedGroup 6 0x89c16f82dd0b6a45cc155802106c211241008d0110c636ca679d16d1a5933c608c81171aad1e7e292879f0ff133be2c2858319db1b342704ceb8d9e31ba673c03921960832671c2f5041933861768d088e5b14746ca872c98e31efc3d685810b0e1154a118b128f8733bc6388ce70f8632ca638ccb3007a173c68f840d1126242c4688ce119e231c48b68cec98e316142c18403227e13946384ce1807a347c2e7840d112e209444687eb28ea16042c2858319c230a4615841d0a8a002c0964ce19a3e173c2c2858309f233b4201913f19c6337608b82ed233931f6000840c98e3338ca078cf48f871f0c3d687bb0c1613a439147c39a3e16140e181cb19e231f467a87c309ce31c40d28ced031613e45874c7d8f5a1eec30586dd0e451f0e22b8ceb0b0a160c2368cf109ce523467640a38f86075418082fb05ea0bb40518cf51afe35bc6b38057048a0c6464485b728fd028e17682f505f6521c0518ce71ae235ac6a882450d9e3372051c1d10386055c68f82ed05f6139c2748c7d0146344a66ec7bf03aa015ca4240a3814609146704c7d8b0a070c0e58d5d1aae13e46798d5508ae069466e8c7c99e716142c1948a81470d0c0514cdd83162c3a051c6cf09d2010401c85830b0e0b7c16e802100360d341b0948908ae115422485b500fe32240788cf119ba31c4679818b0145522627484e71a3e16142c1948919da33c4675948d89f2522e28e8c28a9131b3c16e836105be006c3e181d50585521e17682f505f61efc0ea8d6d19de35dc6ac824500ae1b3ca42c319044e0b741b090a09a3f16142c38d1f23623382a41c1d103860552a40c3b30f1543268649476a8ff0b741b082c2a8fb006c16f54758bda17aca3a547b847e08329e0d3c1041951e637983c6903f1ffc40f5477807204c2a3acd1f0b0a161c2125473848a463aa38c08f04f551866e394611b4151be40288a2a71701249c5546d86320b72646c5871bba370c6d78d9f0d2612046124c7598ea50bc646509783c6425aa0ac5cb282936f6a0f8d2c989f36f428e8ddc9647313c591546b8d26162c61b482f905e246a207c34d081d313e627854518a1341614982851a0951a633083c6a8cf1204a2b52eda5da02aaa2dd45b111d43d62e890f4a8cb18cc13e44cb8fd2132c2d454638d1e130aa30c5830b0e1204610545f8f5a1eec391545d8c6619ba10bc51d042d516e47d860e98bb177462e4cad8d9e32b2a2cc5810b0a30ac2528c2ca8af01442fa841aa8a714745884b198b06161c240851d16315146452914aa18b431421d544f8c4e147421a544d8b0a161c96a543f88e213b262ac28d18a950de1a683c0a85f160c2c3942d812e18f422454278d9e0b82a11c6ad1bed222e00c80cc81b3431c449888a81af035c06c87e8a84324843b0541f8b0a160c99a541d86c20ef2a08c235270d4ac606d92b0a80b077ca00d1f90b1d4ff628a88cf111d4fc62c085870b0a2af461584a7183d4efe25f86b4a693036c33c9348a7731f4433981e109524eb690483e2a73b1f3c255914f23f347e434e536b8e764dac99353758fa20f72904d20911094d8e0f287d30e66150c1cc93ad26b74a2c3b148ffa7e223fa99ac403227d4ba6180820ca5ab016421352d18f961da2946c7d90ada4dd293cc7cd0e664a328e0c627236f175463650e189764702361c6c30e6a0b4a853c1f1069244a284dc1fb049d37de9b18b0c9ba71f743954dc9867e0ca26dfc1170d7a0bc4098914505a5184697486109b4f1f7c9014da38b9a1b9210cc0510431366e2fe8c889b2f0a4c4954d958b4e134a6c3c0850c4e4ff26afc6331abd33661478cd89b07431c4064d738266134c6b4c8c110393596412812c9ac30bf4147820e9abf0d8413e4d4b8e8214da67cc5b70459336617d81892196083a669c27b0b6a08aa62fc5cb18be32ee955820a996b11fc2574cad86c20b82652c085193f189c21c4c978c520a348b54c89863208b2640c5ef266931ee2f6861298df0c6416f48c999122322635d15921d5317601e820e976700d40178df6906f09b40bc8374878700f4204408198d6345401e85dd078620dc5d98c7b18de32046b982ed022e083c41c8841107a210c0889089120a04cc0c68081193e0b4c27286c5192d2ece5d98c5d05d60bb465d4c5d9a1e177401e8ca49767177401e8cb51a9a0bec65248378bba00f45d98c5d106e32946a64cab82aa092c0ab48378bba00f441b8d7d194b4b446b44c738fa6163a41bccaf1a1e045c35e85dd007a20dc6b44c5d9766177401e8c7b18de32046b98cab022e083c35e88379072210441f81112112242c169892707261b9a1e1cc771a2a31ac41b829f19b213d414f83d307a20f0a41bc837176634fc65285dd007a4b4462e820e976731cc65a83011ac920de6528d4b106e334c1768d60906f177401e840d112e210c41b8cb5195a0a1c5d9483785da20dc67c4d4b8bba00f49688d4a906f0a1c41b4d4b87a60f4410782810de60efa66cc3d307a24ee2667c5db0d7a08341688111107132e60ee92d4994b0a649e84c7385de0bb466c42178236085a5d9c5dd007a001c107820b05ca08dc65c871f199d20de2ee803d000e103444b8843041e082c17a82371a961c7c6af42cd8f060f0210bc6c509a50856a0488f881030d3ca278c73022e0fd41ea83d707a206341c98385193e)))) (q (q (ReplayFast.packedGroup 6 0x73408654998cc25262a86c4bf0215542e1cb8b86aa13135c286550789b610f429b55058c5a19baa81c5710355540631b94709adf1a1c6b754ff8f561ee4376834b0e4d53e6a7c85c695ab0e9456a54fd900e02aaa7dc4d702971434284814b085153e620183ff0a1153de0ff84030db2171aa7acb8f094a2e32a79c2ed261953c60fe81fb170953be2a084f4a9db135c8b154eb8cbe5382a74c0ef03ad539e0ef8a7a8abb157429e54e582864cdaa71c09304f5538625f86b086b71cd41ad51d1a48a47422b0c56124794dae2bd936aa9bf008400d80eea9bb0534195536b879a4daa8d3d1a70b1d2a5e2558a96a9b70cf43924a97894a2a5a968c92125a1536602c849aa9af154c2c954d5837614ea3ffc1c506551fb63ff87eca41f1f4c90788d6a9a71f3c2c854a588d24712a4ed4a503ad4e269c48066a897012ca4e944aa9a30db40eb54cf8242075aa66c5f5083d35fe0248d7ea997053419454c9807a0832643cc871071381e017803d1c0d531e0f98650843317d410c54c5869244a2a56c1212959530e0ee83df873e0f7a46ac8d5110153062b8922ea97f112c22f853ca97700d4a5d9424a97b00d405494bba7a6082a9b6c165249e4cba86dd0db087520be2bc882f26d92f96180930c90531f2c4144aad885203a415f4a8f97ca2ab42538bec95172a3c5458a8d894a2a32a5cc05f0459228604688a0a96f442419554b58aba1e1aa59c17d06f952c6031822aa95f1eac92854a5838e529415f54ad86c60b82a55c55709aa13aa445c011111552a61be83bca94f118c08748a1832e0332424c84911424412a52c367012a49faa51c36704f952862b18d00a93f0734084549da30601aa894c1f52251526e01080cca93315bc3c35497a6be1382056c21d1b9102a605680030151525602c917c972f129c5cb4b8581c20afa34ac8eb12221a525bfcb7f07320e045c24b7f96fe0e345c5549381c207a408754918376071c084548f823a0b7a8a8c6bd22a101be0188897100a01baa45c05908510b4e08882d28c2318442064491892237b2a44c133001a02aaa3ec31928fa32226bfc02f1afd4bae2e792ea98d700d4635485587f221529f0c2f927c121ae2be886a85d30e6417445038f66140a871c5d521c537360f08dcca4f7173c93d4ccf85de333a66cc03519b14d862a19360a74317749d053cf80724f3a6a7c6751a9d32f62e78cbca59f12a4967536d83be4db289dc1bd2275496e3e8925aa3ff0e448ff526183c24982414c38d1051451e1789146a90f17542034eb38bee3aca6b5c1e31ad52c662a28b18a8f71744a3d4c59806a3162671c03919c552162e791cea8ff00dc2065409879e5022941c5712505486e2b7921aa8c7078494e526583c64992890c3cf2241098e1468262a1eb00bc87a4c81847232026e4c1411b912ece01e8bb2a6f30e4c9bc52a183ba4a8294dc1df253548d62ae9234a50f157c943440b87ea102a46bc7d311ad35b62588d6ca69b0a749a653af81c64ebaa30c1bb038e0432a29d45328c2288c1c2899ca8c30e1c1cf8984a8a7284c5188393130d508e0ff81fd27f70efc1e3817106f94c8e2e7893aa61b17746794263810618a4131513f8bb21032880d27f04ed432e3899322a14f17dc2fc87c4a11b156c84648b5811e022c850448d8b1e22d4246508d89aa423284acc31157e129c610508d82e614ea803c1ed0b2940060f381549dcb07140de81a49dbf18d42244eb38c5a177c2e34ded8bfe10a26f0c05d03ad122606984a70911376e17d82eb1d6137361ed9137127d36de0f480df03ad339e08b8ce69b5736ac1768301200136ae76f82ef1d5936566ca900706023aca6cac2ef05da3b926bfc2352201316e003823518b535de36982e09ae3161c07181d6918b23744624d6f8d06171a6b6c553087a4c2c2cc81bb037e14f43d9884a9ad703442559095229d35763e9908c9a3f191c3e4869a9a27034c2548673091934060fc87e70b2d33d6652862708fe518c3254cf3807a4fea677c08f04f933863d587b30f0d328e3ea8722991b07bc83892c50b064c32638c7e1214d30fe339939c963305943e14b0f83c6129c9bb47c383be0652356c1d503864f72051cd1f0386072c3e184e70d5a028c64e8dd709d206946598de10316160c587844b28a636ca587c60b1b8e2c646388db281471f0c2738b0f014613a46ed40a39a3e1f0c27c8cb3023213a465994751a3e1f0c3568b0f080a328ca4180a3006631ac0988ded103a115423087eb1b6e37342408416961f347c3568c3f09f215042c281c3039632340d28b0e991b13e42c085850b0630a42a28c2a987f1f0c2738d2c8d5b1f0c2738d1f08da338422b87bf0f5a16142c3860b08de118c3568c8d1b9a376c6db8ded0d26120427c8c3e991b33bc3df87ad0c161ab420a85850b0e323427c851d183e51646d54cef8b0a160c67784f9185133be3df87ad0c161ab42c085831bba370c349858b189533863e1846d1bc2115c6d984e71bae147468f841508ae36cc23194608f871f0c659486389f24f223e1cd190f86218ca0f85cf0076103444988d119e6347a431cd190b9e218c670919c90c7044c6778cf08f8734642e787c319ba35623e1c7c32906015c68c8d1f0b9e00ec206888f11f6223485785830b0e507c3678dd70232467417a82fb1ada35dc12283191912) (ReplayFast.packedGroup 6 0x33b4276564183c2420ab1fcc13070230129f3c57f079e19e49f382b4ac7b4dec07c41538282054ab1dd15b1f7d58e667e8498aa2f16eca8b5637ac6a2dbc5c38399172558d6b1a8bcf073a2f82b1ac3950746304ab19c40309d927064df89c1005158c63ef8596ac5f16dca9b562d8b5616d4337562b80fe014c02c849eabef57dc7bf4cfd885601744254b6b96fe2dac67e8b78ac53016403f5627877619b43c756258c5e19bab11c3b7253158863d987a70d5d587e2b7878ea96f053486590cf296252dab0ec5651a0141de83b8f8aac371ecc3d386b2ac33186c30a912ca6a30e0c12c87d10cea586415981b103664d42b0cc85b226a21d443f835f035e488ab0bd2b1256a22dc42f5349a6924d1ab0ac0a31a79584e0f996118fbe1942929c7d124a60f72b07c621026b1f7435a412f826a0014097560d8bf6188ab05c62f228150163e79404abeb062c0c78e92a4334864725555b87fe57d2590cb212ab5582615c95e4983b1f3c3e58c1cac0f312c6288547163d581661c8c0f073e2c4ab01ce4b050a3cfab00d08f191957fe016840ca43b079490e559b8c82566aa84c70b2a1149c633c9270a8f700bca3d4c598bae31622b0c7410ac153b638594eca9971c4ca6554b18c0e52c29a2c3b32689132e1fd84caa5bf15ec96f48238232208aafec2331e0157ee1198b2cab531a84ad455f9986e30cc2a28b14abef08dc77755f58bfe171a324c6491176240a9f5c035046e4faaaf9c1050d6139ae7188e6aa103573c84082851c9957c611b8f02abdf17dc2f18622abdb04141545073909a220a718d07305260a1c7184ded80b237b2af5c14f03ad41569868f9a9e3b415411b8f1cabd33f4c11b8efcabcf45a423a44958bfe1254a4555e580ae56faaf1c7b30f721444af0c1c50a75237646e8890abbf062c099800d014946fe2ec803b237d577672582371c51576eaeb8f92abb33f1411b8ef8abaf08dc77855d583ba4812ae9c601045147ee3e791fb0d35481690295848d2b1f3c34a858ea9eb53d45c84e33850e38caae8cb871aba2e3aae7c287210157367ef823f1c31572e08b8c6a97fb527c8c04b0196022ff2ae4c1ef293e0552ae3d223240b481490054138112504a8dfd1bf081946a602891a8ab8b07f415155c3a11e4602700c23b1c0157062ed8fe2a0c317442eb85dd20c156fe300822aab7b17bcaddc237281556e62ed85dd1f4d56ce1438e869c2f56dcad98e16ab6f08fc11a8f00ab6b08f470b55b3847e08dc70055b18d761b9aad7c8a5087156b61438e04ab573f1c1438f36ab5317dcad3c5df0c45569679f82831f25568ea8892e7021e35c4a9b55899c2608fc7e95401870a5622794c7cf2801380e701823f046a3ca271ac2871c69568644a914a92770ae4a9a406f80de24eaaafc1ff2abd48c61499230a7d7020c14293ea9bff00e46ff559f8bae0832acec03927fd566e2ea906497fb2ff458455998526390aac6d58f2b19565e79f82871fbd56561438f30ab270a1c7995591ab162c145c3838f17f5563e14882831e810a2614490731e81563679782871f2948263e8920924492ff65fe838f1711562eac5839b070a2e02ac5cad707062bfaac4c1631971561e43b885d256139ae73582851ea5302e6078c0b182130262e88c08ab0b1f441f152018fa21a6a605c4a51815446e3e79200970707943e9859122364d1a580cb8316020e0c56d54bba40a488a5c1c39b070a2e0a604c28529752c865908387073e2c02590cc09070a2c82ac1c12509e14a4e39981650a8e1492885d29b22164a4aa7cd4ed29f156060e281cd0132423aabfc7c10f7e18dc13f954b0126075aabec4a7181555ee3329544aaf307f41504ab995720e94551557780a2086aabac4a7176942168429292aae70e2c1c68b0aaae312c42cd4b078a862c1aab7ceb705da3f92334c6690b8d1d7e490875eaabf557c014556d84aa093c03a822eaad715543c354cd80a25332246c7cb09192a0e5418399073e29e2541ca83072e2abaab4cd0108ce166a87fd0ff00d9559e2ab84e109e10fbe15183ef011e06ecaa95565871a2bfaab1c4bf08ed55861c58bfaaabf1f043df811d299d55761368098aa970254aa5468d8b7616fc346555b96122ff41c98c1a885b17fc21655598d9e0b7aaabc0e3093555562ee913caaa71ecc14c83792a95554626c850caa9f2f845ee854317b555365778af10a862bd2aa5c63704fd55262ff8424a93f06f4a4f4c179616151460b554787020e5c1cc8b02aa2306f4a88552f8d9e54baaa2c1fd0549550e062810a8def1bdc67055418baa44f236dc7b30f72170436d84df005154fe56f839f175554c63e087b30f7e1eaca98408b811a022c0eb553d80860332a4ec7c10f7e0ae415d949ca1cb1f043df952529c64392a9dc011002603baa9cc12106c60b6aa9bc05d085154d631b827aaa670b2c98a5531a31a08ba973c1bb25cd54bea7b84f0aa5b071c1be552b83fa07fc51594b3142515b62b69394aa1f06f4a875085a10a4e62a94c1370655549e0b281b8aa4305f4a9055258c6e09e2a91c01901d249faa90c557223d547e3d987ab0f1211c43c5533383fa07ec0ff9332aa3b27044df85c6aa3722dc44355198bee188aa8bc01d085154560fd824caa27078c253859082930c9c1928149045552663d987ab293154460e6810eaa1f)) (q (ReplayFast.packedGroup 6 0x171c31990a0a43f1164276431f863e53425cbc70927012d6e3168633243d2a6e54d8b97173d2d665ac84a716b55ccea6e8125219d5cc62ca8593037e1eac850572f85ea49f2b96c1472e1555463839550ae571ee43d5872aae531bac37885c6ae4f12ac414572584f609dc31d8378ae4715bc27a57218e120caab8fc7dd2db55c4e3199712ae3b0a6c9a5571b8fae1ad2ab3d56709e95c66154808f0545036606c8130ae2f1ea43dc86b4ae2b198c1515713a8ca09e404982c4ae2306b47b1442d8cfe10b2b87c0e105895c36071867f0972212ab85c7070a195ab60b292d8acdf077c2a2858e921f18cc14e8cee8d2f243c34b51cd828252e28bad1cd025d0a261bf828922e9549e148828f1c99537638994dca8833db41768ea68fd3510464b45658aca1f642cb44c980960fec3f587e909924f329dcc61b0cd13fe6b56889e9d970c046354c67a1ea08fc6334ea985de0bf41808ea89d6b3ad417682fb1ff13ad676582eb1d69122e06981dd079215fcac293b9110e549c245566d8e1259b2245c8851222221c45b88190fa20784b37867301a6172c24580f90c4e028404e864f115a5a5a910d22101ed0d161a2938ca44b0e14912557382c60e4c0ca536d8a8e4db28dcc7e123714b660ef85452d2a4b64292552584ee039ca924ae795ce551cab98afca503221c45b84a90ce6034c94080d30952221c4428819122203e4b37809b0c8211e29a7c2cb1fc90d660b1934f06b14ade2c292b6ae1303849eec1e901864f729efc6d305c535ce25495c69ac31aec08c93de82ef05dc26e853899b3176c6b041b18bba51fa07ec11919b20bec2d08d7281ef03dc0d880fcae0f1f340b2854719711e663cc835c902f1d0c40b43eb876e0faab82c7e522515c0eae990b10d695c0611982351c1538067008eeea3f319d43e79665095647e2b7fc7cf2cca12ac95f527783b649dab61c5d72d855a6e08d969aadfb186430f85c6adf707f4153565b88ea596c23e56c3806a0a4cb61564983fa5922803c56b200d5be686594b12995533e31087dd06821caa0a2c3d5028a533c3848326adef1c2487856f5a592068ab79d1a30d5d5bc60198189015508262eb820918b15bbe3ee86b2abeb57d4710818d1c7507560ea85810386161c0868abaaddb11bc35956eb9122241463f56e9890213e460f55afab5e0f0a9e0c5db278256c2b73c6f319455b960bb8126adc71744b70c23f21ea4aac63d4c87990e082ab6fc1f302ad16362a481df0b195b7637a86ed0b8d5b6e8d186b4adb317ec21256cd82f65b32b58c03f2d615b5e3f58416a49f493c3b143e983ea0fa20fbc1f70b295b569459082a61310f49844447ad82171c223853ca2b3045c8ac56d3887a11cab68c17d0e9a0de2b63c5fb27ed5ae63669162a60f10042f296b89adb128cb63930729ae128cb6393071ada1ea42a89337037a16526b6c57f0afa307c9838d6d2d8d5b360bb8028a60f15e42bf8c232d8e4c1c26a96ccad9f1eac33f951904961c9ab66c57d0af230aa983d6c7087a128cb638557260d5b2e21e884aad8f5b1cb64c4a32c255b1e2bd857918615b160f795a2a5ff126424d87b325fd4c1e29b85390f664c1ab61cd8721d514fe0be853ead831d143a485c6ad7f038c24f56bd81c6491ab5dc5f90e16171ab5ac57f0af65ad2b5cc6310b8d22f645e889c989315f42bc8c0717320e4462456a1917e5a842a556b79176229a47ec8d111f950ae11e942aa8f70c04a3d56b5913a1fac454888d086e000c20656ab8afe15ecb5556b3860204ba69ac54b1a69567e180959e918b15ec2be86bb0a962314266454b8af615e42a556b1812200a28f3c57b0afa1aec8f3914a8a971d5c2a551e7a3ce1332b57c8c1119922fe2bf857b0c4e10d2035c06b100a22fa9fcc57f0afa4fe2671c23d19c55ab64688514ad57021421b56a983165a94462854cad4f062c2a656a58af615f408c84cead4710dcb50c89911b55a7e3839162ad3b012c20c4087a15e021c13281670fd15a6e36282d0ac4f15d4b1343eb8fb60faab4cc07123015a5e313843aad2b1f3c2c74be3895612a45f1520f83ca483aa92d5252832212ab49c6eb0de235bab48c3d50e121f12b44c0632d115a3e0f98594ad1b186c30a85c6a0eb41d4117568b8aa23402b44c60708515a1e8a4820ead0b1c3c287533186d24cc2b3fc681217659fc16056838da60b729e1c5db27855a0600c80e5045a42ea368c6d50da21f12288c70b0f8a1b54288567f81ca09f2a9bd17d0bf654dc03190baacfb17f4116567b917a2242b3cc4bb0d691b2636586c90f8959de0ed83a701420652a83c7452a0d59d63a1837cace70e7484150fb8fba43ea8f7c0db23dd59c633c8213127d19a638287030b8d196632c8668acdf19cc254869aa6f707849bd51eb83c2034c3e88673095247aab36c34321e14dee9bd80faacd70d2c12756698fc244a2b32c7cf2cc9599e3ea8786accb078c2558590acc712fc23c522d83d212e491656618dd6328ab2fc1a501360202b2ec7070a1d57f61cf8cb8abef57dc11e95fcacb718c42245659884a5524b2bc6030f8958fe9d4963eacab45840d25653838e48bab28c6730cea2ed2b27d2f7058a1a2caa4564d89624d62b25d39b005246cc02b82c4ac9307ec1635647802e007403f564597be2a942548bd8ac870784ae34ced89ea) (q (ReplayFast.packedGroup 6 0x1f4492d90830c82121c0688477096a25ca242c39f0ade29d21f9c0d72eb2159c2a0898307e62934242839f10cd12161ff8401090a25b4aab84a324211216932921114c2128c93a43f38ace035c4c183f3146a5d744e843f383be150424284fb072e0fcc4f1869501c6257234ac7d50de60ffc200849b2eb6128425187b90ce21ecc65187890c16190434a8a4489f715041ff840109f6033c90884a3093628d2291c3ff0806399c27c8e6889f71f4c1e481df02ca420c243c57b07fe100c443887f03721e7c27e9046890b077c2a080d1036215bc52541b187924b7c24240d7aeb2159c2a0856f01ae260c0d88a3689070e7c3e981df0b1e23a48cd89210dba3b1a0d8c7d30792077c0b2857b07fe100c1f989350362121c82384fd0a461fe42419312890f1e7c2409312836324d41ff84030362121c291904687e70e7c1cb89f4836306dc3e983c903be05942bd84832421035e0b283f307fa0ffc52f8a750e66260c1e481dd073e24d4242882d10fa4b7c0c981950a4a121c01981192076035c44681b0890b221c9504483926a0ffc20184810906121482381b909f623e24c1d1b9144d24d61ff84010806411427c904a8acf5d642b348678ade298a432c1dd02ca064a2b3ce89065a466c3c18e8b232a219c1a4837f144e3abc52e8a6d140e4c54432887f11ae530c53385671329219e4ef8e8923361b743c18e8b232a0cb41bf8349144e260c49a8a6310ce4c5249ac54126c63b1c49a893910d2222498a94c314be159c4c849838a8228449b18ec7141624e42b388892986260a433c54110ce2194490887f11ae3b1c2b18a749d8f1ccc3e687629d5f1004201853f0ab60f02745c5c1004e5df2744c9df0b82009c1fe8401080615c475782df05c214fc744899114ba2e5c531919b2eaa1b740f781f303e225b452f8a27078e49b48ed8a610946199423b4e898b82009c1708361069a0ffc7458ec71d123b444278e5b05ea3892768c3ff08023b5417a90169d133d2417a8e889d8f0ff41ff900f05ea3b32745c4f91d8e0ff4200840305ea389c7678ed9109e3a2a763c3fd0802100c8108e5f1e964044427c085050a18ac132884f07853abe4ef8eaf13be15c4763919b0f06298c36e9195140626440ef8ed10c8231c4513832f07bd3abe1ff84031d560bd47f384f91fd53aae1ff84031d5e13e47554ed187fa10042b885630aae11dc4c88a5f14ba128c8ed4ec78ac6297a3cfc8d30afa13e4280879e9d7f08ec93e4cbd814232e22c6d43b11ea1022102cf3b050a391a101c1cb0f89007ebbb801f1ef63a7c201871f1f96080c70983fd0b720ffc7cf8fab1fa632f4a4295e9111a51cc08883032d35080e00f858d07fa0ffc1018201040a0bb41778ee31da23afc76b871f1dc223fc8b945c587fa58ca00fc2e50b8a3b1c2e282310592007c2dc91950459376e2ee94c88b8b376c70983ff08063f2c7d585dd197a53247e9883902225a6c18183051dfa09242e24ec784663bf2758c17106e93a3601a808525493a1619a930c9bb70ff47cf4ae795ce4f622c6d77f0b1a376a4f6c349144d16361fe84030b1a15bc276458d87fa100c2c684ec93d331c41e0458d8ac6155c1bf85c1004e0ff420084031d0a417482f919b0dba3b442c682ed05ea3fecbbe90128b1b25fc4fa89e913da148c2c64e8587fa100c9d083c3261a223485784f11c2616e47468eb105ca0bb475f871f06863b84a3982371d093ac670985b91d620bd47f6871f0686400ca3982371e113a362e0802708020b8416f834d06c20d0c76382f51db6457c7464ec7a046457c7a64ddb803e0ff42dc8ddb20824e841e18231112e210c62e90571d8e0bb417a8ff52012322438f8f1ca1ab435429b577f88060ff42b884eca0af415c4958ec69bb7277c17d977f274208c417d82f3003e16e46ed919b1d7e322438f8e85046e3b82bbfc3fd1da15df61a182de827304e42559122aef313c43c184eca99f1c24a674e1387fa0ffc709977904623e7c0188fab270a1fbabbdc2f724f95de600f85b9135a08d411f823b1dfa3f4c7bd8c890e3e3d94bbbcfd705de277abbad0ef08195dce3d887a70e4d55de2fa9576ab9f1904ae75771896649d61ff840124e95dbe06282a0a0fb15bc23d4eb5875641f2754cea91d695db631391a8aed70334840431d863a08b2bb4d1e916315d9e3ed9198a733191c9cc576581960aa291dd081138124c66388a268cef4a6c4148676916748ec4598930aec712ecb09537383e64dcabb0c1f30ac958c60f99630aebf0e4c9cc575d8d160ffc20080ed09415d6e1ff84010cfe1282bacc4032d3d49d633f8498a3774b4c93a92b08f2303b43c8507da0fa46ea1f8c33d0e120c9c0de83f0aeaf16ac2db86152de55d561a192daaea7211c98b57518abe0692aa3c1e711b12b9e1cf8ae6a7b32b9caa393d8a02b19948e34ed3a02a0bd4769574f85fa3ad23bcc7790ede1f12ba6c4b508b2212aba5c29b078d5d261e082a8ae8f506423d5745875e470aba1c33b23415d0684089a0aabb05e4aae573f894a2d2a8d3c1df0a8a469ab00c0772c0147762a481df23b94b5625a92d4ae7b180c38393f6ae7718ec1b4827ea5a319fc6f643df8a920f7c1cf92d111015ce6316862f0f8953a604594e8ae371a04b8d57379dc60bbc75857358cd6196c2e352c7856e4b1ca3254d1a2de) (ReplayFast.packedGroup 6 0x295a734c5b30b7608c40fd86232bb1399e4e794f114ce29b40fd8a5314de25c470f912b1df2019411b8c7123d628b270fca67139e29b47338e1f12e1399e53389cf14da12ac2548a529c4f258c4b0838512a9389693292111c3f12944b44e138a9248423c6c78d08fa030c1de4e0183ca12948fd4d73870e26ea679ccf312f60e144dd4cf387060e6c4c24b97937a28c41c88a12956f07fc0fe837506ee071c3d9964894eb27644f8838713ad0ffe0f083fe94e30e1cb204a6d81da1a2cb244a67939e4e6c0fe81fb057e06fc3d591ec94c70a147214a618ce612949004a5f897e49a252ec2ed0321296e0fe935694ab07f415182a10c82026c9b64a518c825512526c0cb0cca5bea525c0c12af529160ff905b05de3fda51fc1ff03fa0ec48d24a3b894611e251bc0cb2af128d62a38ec6944f07fc0fe83af1d61286e04d954494230304abc4a0b876e07f4b8a4a0783fa19b41514a0383f63bc23ccc1fd2edd0c563cc831492e71f249cc476982fa25ca06fc01f03de037c03892c5017a387a06fc01f0216471406f80bc8ecf1da43c9876693fb17f4124918e93eb0de41ba863b28e127b607193e493cb30e458985471861184e2f785d1046e184a3f9c03b0fe5278e11b93ce93bf1ee43d5872293a73efc7e4915b1d3527463828608935b00ec08c87f38fe610324cfc4f11333010403f49958f9a4d6c1ee4991a0f63e5a4c7c01f0e8e1d2cb46498b85de4f0a4c1d5f5235d25fe0ef81dd03b62ada4b9c1ff03fa1d341be496d89aa5a7a4b3c1dd03b6258a2e0c95f12c6256c4bb8961274e25aa29fc5490ec903f60e68156814b062407e40278fa24eb200fc0a5003e14fc2e080271ef65df47b2495d89564a8a1a3c3470c42093a49ac7dd202924c63ee91c690df1f74a62486785324cc2432c665054512f625e96128fdb119c0d147a38942130a29fc7a30a7e029403e8e128a7f24c40528e1300ca14fc9b98a3e8a7f259c0f080a50a7e1f4c2c8879f11d628d4849975d11ca27423d1c9ad12620cd44ef479f81a6129c8eb95128f375c04700475f8bea04648d446c590de20ea34ac031282d171697c81308b731fb403645b189561a6a2b3c1e7034514fe4b384a7095628d4bb88a448a4715cc27944fd8cea501227dc3ab1d61130679682871f01121e0f196fe890b3cb41428e3889071f8c26086b288070e4c8d542158cf20852200c75f11d10ffe3398d72814b17142b183ff014a026c2a08c71144e1f4c2b8856f0aae262c5258a3b02ca57f21ffc0a50ae215bc2ab8a7514ce2664241809b18e25c1c51343fd86862e5a0c9c1e70346046e0e2815681af45b427c811b0d8a5abc26840a581ae0ffc0c9857d014a0b242a083fd080246542b785710aae27f4525898b14760f3409d87cb03be120c20184770c8231c493c8a26880705940ef84a3096612fcb378a3509f6259a1ffc1930ac6035c2a0856f0ae2155c53a899914ce0ff420083ff08ee558c259897314aa31c40ed80d30362289a1ffc4830c8231c451381dd24f1064e2b180d7014a291424283ff0806121c2be82c90a8246542b785710aae282c53a899914ce1c043e481650e6623e448c882d10fa2484292848322ca064c36e81dd13da1ca2241c37f073e260a0c9c7c921e606540c9916500660bc46b04403879224c21ffc0d7014a0b241ff87cf0afa46542b785710aae27f4525898b14760f34380929b03be1ccc4738403090623da1ffc3ff0802128c25284ab146a555c4b344fba3c6239a269c7d10d3912162b18485147d121e339867514aa5d744e944858c16035c2a0848512ce078c8a784ab11ce4e7433a8c3f090e2744bae8571131d121e2a094050cea120c4e8975d0aae2942241c6710f461e6c2be854107fe10040b292d909fa1fe406784a10ade296c241893088071f3c2528673080512162d885b90c4607bc1a5848481af5d6406b440391f223b4b3743f38666483a06bc0d726e6297a06bc0a501ae15bc6388a2705920ff420189e51d5e0fcc36e84f087e729745319363232a0cbc50140d78ae22644052854101ae289c43382c913ca0fcc8ca8a0287e71f341cf840108060b2c1978a1b298614fc443888114ba20b4490873310ca0bc43b140d787b2260a052d75901ae02942b88990814b035c05285710ade267a052c0d70ace158c0528571090d02961f98523006e24d404285410ae226642ab8409132a46e444688970e66289c44c881103ca0294908928f094e3292243d1b9144e0e644bf448580fa10eea4f815a81af158cbac85410802100c06b843b14be297429f85591436298c39a93790f960e4c439892f23361b743b1443b81ae159c1ff84030876148c242848709f20bec712448785f6389a242c3fd0806121c27c84851cdd121e1fe83ff1cda1216986839b126110ee21d81890b82009c1fe83ff090a13e47558ecd051e1774679839705e60b7c513833d1d7112160c485c1004e0ff42018eab1d9e0a3c986839705e60b7c513833d1d7910ee1ff8403126a02141f980370812223444c88c108765a5c21b85a7090a411c829848108ca4132242c4f909a6046476143f387fa0ffc201903f09f240ea06bd7590ace15041ff840102ca035c1f98a5f14aa5d744e983cf2372289c0ee84852ee229c43e884fb2106128c24380cf093513ee0ee975d13a60f3c0b283fd0802))))) (q (q (q (ReplayFast.packedGroup 6 0x28c40ff81fd1d060964511876906ea1ffc0b88a6b02be283c4ce857b03ba27c41978a35110e0f6a741c1ff03f607f47748f451e8e0c148d08a0e9ae73b3c4fb4a75910a24444438819069e07f49008eaf28c525061c08940946b0d3c1e781ff03f607f41978fe51e1a3d1c18682ad0371289e43f9135110e0f3c06881e1127e0c4c0dc49818f9a5904950895486bf283c1af8981127324e444492a086bf26044fb8a350ed22812130c35d04c20d7a4a0c32f269d0c4618886978b8616cc2df85bb2a390c4618891b903fe07ec0fe957905460d2c126909b1ae6250434b807d0c4228dca29845d08d20ddc1ba96130f66071c4258abb1eed25068dc87ff1d051a5e6b9869712820e641978a0e928346e434b8d7313e229d451389409ae70c441a581fd054655e40fd846f046207fc00e85bb14e23dbc1728ef11f0a0c1462e8839108a55dc7c3842b29ba27ea4a0c399073e25f234bc311237226f44a0834b237228c4abc8d7314261da45158ed703fa0a8c320909b0c16188434b4ed78a8e032c4c34ecf83fe07ec7674d73a37207fc0fd8d7313f23b3e1a091a09ae746e453882cb13b129c60ff8f5c928346e44de8e83237226f45188a27130e0e944ec4311a37225041888a31137a284c538838d13b129c6abc91b91352031453843119d9e1e641a78311128246e40fd89cd1ae63bc4109966d13713b3e188894123723b3c4e689bb12b235cc3e681e12c82344476b4ecfa37255e453880cb28a529c600e81fb002e3bc411a807f1c190c464a0834f079e07fc0fd81fd136a26844d38ecf0f9a1e644ab8ef11a223cbc7ae80d103c229c41578355110e21fc0dc93ab026e0c4437c832b13491a5e1a78a2f145619d434b4d739ae626f276dc1730ab648ba76cc6232bb53b5e443887f069e0f3c0ff81fb03fa3bc47978f5d04260abc156835513724eac0dc8ed58df254a2768ca230a862872767c9b5070e269a741ca3728a5330e0f381a694a307fc0fd83dd268e0cb452889b0932b032c4c246978f921a5a4a0c941136a1ffc50781ff03fa0dd40b8899d069e084c8dc8a3103f63bc41cb89f0928307fc0fe837502e246e44a08995130e0e644be4a55806e4f524cac34f237207fc0fe837502e225044ca87ff14aa084c3b4839f074a26f4515854719860a840fd8e8308e23bfa741c34d03f607f47758f2b08b63c948af90af107211b462e8f22998746e41cf89bd03fa330a52ac9f9073e26024cac9a9073e25e24a0d1b9069e26544a0821314aa26824cac1ff03fa0dd40b883770e5e1ffc3b489f9137228144c081dd0a8e3b3a4a0c1fb03fe3c1c0fe8ee906ea05c41bb872f0ed20d348dc899514aa25041768e8294ab07fc0fe837502e21da44d489af12f21f340ee8a549d9f5c1c757928e928346e41a6876903fe07f41bb837502e207ec77481bb02be1e9c1a78ecf130e264c3e6833307ba221c43f887d226a47bc7688941246d3b462a085430b2e265a767c1fb03fa3ba41a68ecf1e423b4478f845908d63c6478b915f22923172768c1fb03fe07f41ba81bb06ee1e9c3b485410a92151c532930d0b32118478b4ecf83f646e41a6876903fe07f41bb872f06ea05c47748f07198626564de89a1138e25ec199854703ba5c1c4ca9279006a0bbc2ed9687192d1ffe0ff81fb03fa0ddc1ba87b10ffd3b360618a5a9d8707f4ac64ebd8c82257234bc697265d3ae675589809d5f190404d82a69d5707fc0fd97428d832614050896084c309843604e8b846a3832432c1fd10c939be0668a5a94a30ccc8d08a08939f026c528434f939e07ec0fe8b85069d399e7338e6f13760e844c24e6f87120e2c4bd4e67936e275c1c7897c9c4f0cd41c089a69c3f050cb2e4ab78f9e19cc8bd92d294db0a0401181fd002e5daa533c4ff12d517060659544869f273c5368a67069e39bc261434f939e3abc1a794f11c3e3af42538e6f12e90d3e7578e67139e0d3c2e046718a8a48422e0c1ff03f607f4a78939b221e0afc4ab87b90ce21eac3d98975019e071c0e6933306fa49444b087cf03fa258c0f285c112b20e0c79b82872b8d17064b181e512c2257c2bc8ab71c4e3aac4bb895b0b820cbc90785431d153aae0f283cd0776256c4aa832f0596058c907886b0a8a25ac745d33712dd389e1e681ff03f607f47f98f4f1d163c6a55bc37f146e389a1a7ce67139e07fc0fd81fd27360afc3dc87b3038e4ccc1be834f134e26944d182cb1ec527fe3379080869f273c1a78a25295e4e6a1a7ceaf03c603c42bc89cf14da07ec0fe87d3156e3b0c1a78e25268e3ae49cd82bf0f7219c406793331d5627fa1a7cab703fe07f47b1834f1e6d3b0e7378a40956f273c7578ab703fe07ec0fe939b221e0afc3d9952d14413af653681fb03fa443c52b4ab78fa6078c53681ff156e48449a38eb9142e1da452785450a8626349a28a589d7315049404ab794da07f41bf8ab7142e3ae44dd95790546026c32092ce9d730a3c14892ce9d5f299c4e78a6d14a6399c4d88e6f14de19cc2bf81ff03f607f4a78939b057e25c470f87b90f561ecc06781c726660df45048a1f1d5649445164eab879a07fc0fd81fd0fa207847b18f371df23a2e1aa8e8986ae0c34187918a9cdf07ec0fe910e9ccf273c0fd81fd221e399a736d675077939a637c832a9ccf273c53694f11cce39a470f8975094e) (ReplayFast.packedGroup 6 0x48da191c2af0646292c1a781ff03f626e41098355892e3bb2191c2af02d60dfc1a7830d268e220c4348a4b138a26e4109813b066643f2186c1ff03fa292c4dd84fb13790abe0fd966c835305ac1dd85c30b6616fc2dd951d069e07fc9a281a904b2285214bc1fd04b7198484041a9846200740fd81fd002e06a4773823500fe38120d4c1ff268a05ac1dd83b906fe0d3c2b6922d0352096c14b89bd2692270a14bc16b077215b491682010351096e118816b06fe0d3c50f8a2d14a60cd4958885b226a21d443f8a5107b61e4c92141a982d60dfc1a789eb13b24d244f0416b869e07f41578799257206a43cc82af04b60a5c1a783cf03fe07ec2ba8a4d0cc2215c41792bd0af605ac191895901a2078c1aa809b06ee270c33c84a725a620cc4098137226a21cc195893f22260c344dc43778352485414b4355852e096c2ba81aa86470a5c0d487d704b619848938575004616fc91680c30892598a0d4c799055e096c1aa837714220c8c1f08599137a26e42b489c9268e21fc43981a902e6271c99389b68ad315a41aa4599855e0d54766825a87c3096c2ba829686470d5412d80c307c207fc0fd825b052e15d4806832287c30d5412d8a110b320abc2d981fb0b763b644d0437787c20d5612d829722aa0d521abc16b26810d560fe8377055e29c42cc8799069e0f3c0ff81fb03fa25644e589bd01a219d40f087d124463cbc7788d1110fe0d541ab87f91d1223dc09b8e69137116663cc82af069e07f495c42af8b321a5c3cc834f04b20abc12d81fd01860a3c717479983fe07f414b91a5142916663cc82ae8ad7038c42542af855e16642b58383070221944db4857852e1f5c12d8a4d0cc2449c4e3456b8ad616641578865137a0e244ec482f84b62934360d0e1139116660ff81fd052e4694157859913761984ac645b1850638ba2ccc25b030207fc0fe8297234a198c4ca82a6855f096c14b9155055d15ae14b915504b50abe12d8297251a1664157838113b50abe157859903fe07f414b91a5069e258451089d7143e078433a8395095626ec53a9585065e35ca157c59903fe07f414b91a5069e0abc4b08a2113ae287c0f08675072a389c25589bb14ea5612157c599069e07f41c1838113d6256c4db89ef055e15aa2ccc25b03fe07f414b91a5142627641c48a37137915ae0f295790546026c75e45698ad20a5a12dc25b2ec20a5a1bbc2a30cda0a5a187d347226e0ad2157c7cf13dd0ab65098163130d096e12d82970cda571412dc30f03fe07f414b91a5069e07ec12d89bb12f627240b181df06ee29c47788357055e0ab424b89b904ba4a644de4497859626da1bbc1ff03fa0a5c8d28e6684bb15e41a783cf03fe07ec3e99347110e21fc0dc8ed511ed096e18781ff03fa0a5c8d2834f04b2287c0ff81fd052e46941a7825904b6097473381fd2b1a07fc14b91a514b61174237866108d23e247c28a211f161294ad7430f852e4a641bb830e86470cfc191430f83fe07f414b91a5092e0c3c4de4497940e0a5a1f0d153052d0dde14081ff03fa0a5c8d28e67092d0c4633a87cf22ae21642d8430f99e63cba14bc023002e0c441408a3506ee39bc14b85411b4e0ddc14b830f14060c441a783e1130a152450f4527930e1524516449783fa3cba1bbc34f06220ddc1f0c25903fa28d47974377862246e41878a1314061f3414b8541146a0a042d985bf0b3219bc8708a1f07c23b44441888702e6232c40c81a912c2296c2a0834f03fe07ec04d845d08d2498496985390a7a162c50b84d50f621ecc84384991432073424b832b027627da14bc31103fa3ac48dc830f06ee284c14b8a3514063e442b5855f143e28740f2927886ef28d4188834f03fa32e214bc30f146a0c441a781fd052e4ae44c2429786ee0c3c51a8a03062246e41a78297142609640b1929510f221dc439882d10ba24bcb3b897312c628bc90592b114510a5e5018311069e4a8443f8881226a21cc42b9295052e0a1c188834f14064a8443f888110e64a544908b97146a280c3b386dd061e29144eb429786ee0c3c51a831105020d3c2d985bf03fa3d449588a170a4e3d4c14b866f24161b02293c30f14060c44140802303fa005c3238e311442033422d970c86ef0c3c51a8a03062246e41a78527105e46e41888a03146a0c3c293834f03fa0ddc5098cb984b23d445cbcb9708e21662293c34f130e264c4c2873304b24d540b5935110f221dc439899b10fa217443f852725622604217970d131920be5158a1d0f9a0964842829328010dde0b28a3514060c443e681dd19720a4c93c430f9d0607fc0fe83770f4e0dd40b8876914060c3c2a092030fff20bc2a487fe861f07fc0fe837502e20c445cb809b1d060c3c50187cd02be0ddc3978a3519723abc758c6412b193abe94781e5097a265a741c31103fe07f41ba8171146a0a0401180171cdd20be4c98543132d1ffe2a38a64861f2e5c18785999d860c42187c1ff03fa0dd40b8809b2372261c50187691456151c3ff89f90376057c1bb87a70e5e28d41a783cf03f611c423485991fee3d4478f8a2d061e0abc3e5882e972f28d452d8310946b280c1888281237207fc0fe839d074e2e5c758898694070c448dc81ff03fa28c450183830736288c758899c94070c441a781fd146a26d45018213141e1ffc95c8a22946b0d2c188834f2372)) (q (ReplayFast.packedGroup 6 0x96c4bb854312de05cc3b4853912c2135453393aa84b705ac1a783b3077615844b08959243a25ba0b4c16b069e1ae43f8816914e6294c1d983bb143e272412c9617256210bc42d856110ea4d545324169869e05ac1bf81fd0fa6498404d816914b20eec12d89c282d30d3c0b5837f0fa649849a3888710322394015887f226a22dc9088b83030219e495a9271256247bc04281690a3e09763b187fa82d3012c1fc816b06fe4d1c44487d303c615e41a780d1079e246c27f91051146227400788a927ea05a412e8a2713f51fc60b5837f069e28a451883b30776284c4de82592c2e4ac4217885b0ac221d49a98a2a8d731ae451e8a250f9606040b5837f069e4d1c9089261110e21fc2a1809b103222dc89a88e50fe21fee015806501360d3c0fd81fd256a49c495891ef01124fd445787fb102255dc05595b722561a9c84046b982d60dfc1a786b9145a294c3e69641110e21fc40c913511ca59c403289b103f6188412846b9869e05ac1bf87cb0d724d1c9089261110e21fc2a1809b103222dc89a88e500561d8c3f8cedb149d1d8e95a9271256259c49fa939f115d1ae60f1816b06fe0d3c51486b914260ebc3b489bd14564ddc9b088e711d644d484992b1051a4b4a35cc34d0ea205ac1df86650b810e36011834f05560074077937d2ec61a3452b976114ee25d44cd81db0afe0d3c0688581079e170c01280230b7e27bc35c83d103f21f9c3b18a2102c65a2c534817f0e9e075c09b81b910f20e34b488a0c8ecb1fc445493f48ec7076c0b5834f0ed20ea453489cb02ca151c050967723d24a7235cc9ef14ee25d44cd81db069e19e42bf895102d60dfc1e783c1145e1da43e6898114d24984443887f11021ccc2a3809d013e20b443e88b7226a248447b87630eca0584879923924e247bc2f986b92ed9297652e8e3693cf0d3c33c857f12fa076c4f8816b06fe0f3c1e383c113b20a041a687690f9a4a844f3888710fe2204399854724f221f445b913511ee24843b185d3247249c495885f10d7221527e9cf5304a13f2e12889a09ea707ecb3596469ea34df44b84f4fa3fe25827a6d1ff143d3d2e0e481c12cbd3d2648e8154862b157c0b983149e8f177c3374de180c237827a2c0a124bd3cae3a084dd262200a2792c1e9018615c4791ce3103493c8604b863d04f50c560f491d4836f06cc0db83149e3f03ac0144f1d8736484278dc55b02e6330a78cd3812dce1bcc8a08da919c13c5ea58849d2d113c3602c89989e1712ac0f191d8951b12a4546470b8a12432c38582de906b00040058130883720d420d4f098c36263c757817e86d70dac1e04f078f721eac3924eeb8aa2165c0de933690932124abb4ee9805a01b2771c5ff2cad007e00f971e9dc3007cb004ed9803e534276bc01f2e513b5600f97348cb3007c32c4ed1803e5d5a766c01f263d3b0e00f93b89d7b007cb7e4eb3803e5b72758c01f2d61111e00f84469d5f007cb604e89803e5aea741c01f2de539be00f96cc9cd3007cb7a4e67803e5b6a71ac01f2c9538c600f92c89c5f007cb0c4669803e19a2713c01f24e5374600f96929b9f007cb464dcb803e570a6e2c01f2abd370600f95809adf007c6b74c8d803e32326d4c01f1d65365600f92c482df007c0b74d89803e4dfa6b9c01f2651349e00f916e8a07007c2814d11803e44ea05ec01f017933ce00f930e99c7007c8d14cd9803e4372648c01f2285281600f912c93ab007c848491d803e423a014c01f0051171e00f85c68ecf0e7ca61928b0ecd0e361c69326862b220c43f886910e60c52295c6d50a561382326c01f218218ecb6e43dd8eae1932169c2d307ba07ec74042d393aa1b0c1a781ff05a6084c01c82371ed2451c7f042d3869e07fc0fd81fd1e023bb47738f0500721af408b940f1316247412c82d293ab1b0c0ff8c91046e3652361c1fb2bee1bcc1af43dd846e3a8a1afc16b0e3e0cb436e834f068631c41ee821306be275450789f926fa28249b18a050ed2156c1df80cb25090f760b5837f03fe07ec0fe8ee71dda3c04740811700721744176813113b227c440e90c70f9a044441f83dd0d86083c4408287284133160b58a3f0776261265cc03913150d7e4fc816b06fe0f041a6835e93171af44c54c9183fe07ec18082ed1e15307685c83c0972f1da42704ae78f661ad2101c1c9040506a60d484a314eb030c538d4612981298e0ff81fb2e41125e2d7849689a719d42694a5b87b22b9a528c0e32e9929361bf974e94970e7cb834a458072567a51bc741296928d62e8942a943352741e64377811e0dda1aac70306a92846a11816a940f1d042ae4a03806a33624fbc5d119c5265609f969892e70784ac2492f8e065982465c7d3183921ae2ab950690cf023c43348659ada331242ccd6d1a4d215e6b68d88905f35b46e747999ada372a3c9cd6d19211b6e6b68dd08d8335b46d446979ada37022cccd6d1b8915b600f82ab069e46ca2b4c0332bbd13ee2e186da892f16dca9743e18c8238d21e6c63721c90ddeaa9950086ab16dca7d4323879a21aa174c54305d106a606181a903fa12fc186ca631e6d06a60d48a4b0d8106a60f481a902d60dfc1a781ff03f60c8ca6e8a4b139a26e41098377268e0d541864377869e07fc0fd94dd1372084c003888710fe21f489a91ef1386038cb86842f241642a44e3815f0a86) (q (ReplayFast.packedGroup 6 0x4df41a7867502d626743e48023075225f4b4589850fce16041e8816b06fe170c2df89930e9e1f1437c936b1d71008e34785b3004616fc0fe8017019a27fc4bd4169869e059c007804d02d60dfc0b483b9076e0eb44cb897b130a0d5c4c985551a0105a60b3804d13121d441a780d1001e19d40b5837f004a007401181fd002e0eec3f89643274a190404d923a82cf01347a8895482bf05ac1a783b507563d3c4ac404d869e003c33a804d02be25a44b8896101b65d844bb87c902ce0d3c0fc895b1d56257c165937910ee4dbc42e912112ad059e0b1834f01b615fc0b5837f03fe07ec4b389632106221c43f9409226a4eac09b82b50df20c4c195895e82bf059c026815f03020f140b54167801e01340af816702d20644b0e89c883230d3c93b961d143d05a61a789bd24ee284a0b3c34f01a205ac1bf8025003a008c00b87d11e8a27020afc16b02be0edc007812b2ec228b2095c34f01a219d40b5837f0255057e638815e82c33a9c1778e8e82bf01340c083c102d504aeb2189cf27490136026812b147e291a095c025003a008c00b89c1001e013409481db069e03440b5837f01424a749d28815225e04ac53994a1146104ae0118181002e03340b5837f03fe07f41d6967502be29744ec4129830205ac1bf834f004607f400b897707620eb4066895912c6573c92d404d809a256c026875103020d3c007867501a245fc4db816b0752279c4f0404d801e1d443b48181069e19d40b5804d078e04a4068917f29422722094c7c902d60dfc1a7896f12b21ccc2a3864723c24292026c00f0f921da41a6834f0cea05ac1bf83cf05020ea44b3804d12d225bc4b1857f01b60594399854724f2420c4598645110e21fc43e88b7226a23dc8f29271256217c4094404d8ed201342a38a38809b0d340268a2482531afc42a404d869e03443e4867502d60dfcb2193a52c82190c04e809f110e21fc4168819116e44d40b088e522ae0ad4024916b10a61fd41fb8d13129d003e1c68a41001e01340948167147a0a041a780d102d60dfc0f18169032204ac50583a913ae285c51186790a924a6c24688e711d244d4458912f256a058499f91ef013a027c4a5834f00a21fd4429915f256104ae0b5837f1452284c3b48a3f145628c44f38165025506460b5837f069e1f4c908934724c215042a48545110e026c45b8191142e288c50e92b50fae198c3a08a37085e11ec273853683231da451f8a6a82d305ac1bf8985198a1da41d4899d130e1ffc9084167825201340078a41071a05a40ca898903c605ac1bf834f02ce0644050929d212623ac442929b268e28c450987432a55059e0b5837f0a8a059c90889bc832b0d3c068816b06fe272450f8997145a02843b481db1e8a4a7453287c70f9a20540b28a73225e1d0c0ca86610a821bcc3c3416982520134007838d02d60d3c0b489c9143e265c0508769075a076c94e8a6514e620540b287ff035f44bcb3b41698046003c00b80cd02520134520816b06fe07f40f1816912f626143b483ad13262674ae7936082d3078c3f2834f02d20644050929d1026205484988b1225e23ac94d81af142e288c50e92b50e8210bc12e85410a6e198451b84e708f509763a0816b06fe1f0c0af855c835f05ac3b483ad14d506464dd8769138d05a60b5837f02ca059c4dd83ad139a04ac4db416783c605ac1bf834f01425da494e4129809a003c1c6816b06fe25544b889610ed225bc0b2854502520eb44bb895b02571f2c8ed8301234d04a60b5837f2422258a027c76912de15140b2816b06fe0ea451f896312ee256c3e9920f23b60be48d3404d801e29041c6816b06fe0d3c1e78167009a25544b4897103be058c0d7857f01b6258c5c193472422221c2a085490a8a22dc0dc897712de4ad493885010e8210bc0b4404d82ce0a040078a4102d60dfc1a783cf01a20d1c2bc81e3009a282c3329545013603e44098815212644d4458912f11d60a5c0b1825d25362c643fc819114b2254c0958129256a49c4958804f04be1d9214bc3d9069e263414b96711d710136007804d286e05aa026c34703c615e41a780d102ce0d340078a4102d60dfc1e7866306b60ab44c3894d14522764aa2809b01f220cc8dd8813102a097c89a88b1225e47bc95a81911632013409581290ec90d6e1a7816b06fe1f4c50d9260868f0e3451e4297930e49ac4bc425d93e2252494f41af9416256c414897682d314dc26a896a82cf003c520816b069a0f140118017019a0a5c4df400f82d605a41dc8a4702d605a41d583b514820e341a7837f035e003c52989c9143e27ac12c92b110b621d41ad82cb1d562822007c16b07560ed40c08a1514661cd43e58579069e0f3c0ff81fb0cf2003c42f88f9256209640b389c529ba26e4b3883471341059e3808eab1371003e1a786790e6a1f2c0f1857901a20f3c4768819116e2c3ca8992d3224a4ad4938802b0096003c0b384ff1236218412e4167a20a10742f893e6801f0fe4042816b06fe0d3c451889d1022003c45480ab02ce4fd4ac39288835f05ac1bf834f079e07fc0fd896912e225644b0895b0afe19e43e5873504b24ac442f885b10ba23b445b88750f4a49c41ad9289059606bc4af859129ba299a0b4ca41071a05ac1bf834f02d225a44b889630afe19e43e98b83268e4844443887f0a8222dc95a9271085e) (ReplayFast.packedGroup 6 0x9c0c8878101f607e44d9895713521f44930812b01365d020fcc0270b6616ec31186c281f7009c0c8816b0f020edc1dc8a6d13421b0c38f8eab01f626e20c8c027009e05ac1bf834f03fe07ec0c886c306be182c8d080fb141a257c50786750f921a7448b88892c8231c44fc419182d60dfc1a781ff0b6616fc4d98957136a19d40c8866f134247fc3238a6d134e590c75a89a8832326d44ab89b3001e064409589a8832305acab883b5075226c40c88978804f1bcc0138c710696079c0ab81c5039a050c0fc8253819653020fcc01d0b7610ac007816b0b86009450883bf0f661da424f84a109c2113422584ec804f1bcc0278027032a05ac1bf834f18e20f1c7a9860b0e3647c40fc9211145e13f44c341f994de25c40958a2c832b07ec0ca40278de6013c2a0963103f229cc53789710f92009c638852683f305ac129899d03f21ffa129c16b0a92151453581f98ed227a20cac2510e3e09320b4c1e7023648ba013c34f0cea03447678a0903f60784197802726f6182c032834b04a503e60f180f882bf0344785404f8946584c251800f009e057c33f960e82bf29044b284ab1479013e0ff81fb009e021c361871f0e2a0c9407d8a0d12be04a62558a0881f70d3c0fd92f4810f26cc4ab84ab1361013e251800f03f6005c33f87dd0d6a1c7cb15879b135501360fd879a80473bb41778f04801f008c5208965001e01342538a32809b5d8c51e4023801e25942548a32801f05ac1bf834f001e19d4011804d009e034407d80872c864e949a3830f110e21fc4428819226a2444472915709a600ac0248629051a04a207dc1e301a21f3c33a88b911624abc430881b121a455c15a80fb01f24ec434e8049005618a4094c5cb047249ba043c00f009a013c0af802303c60d3c3e785790cea4834689812904b6021c8fd911b0a3e14840fc4087869e0974218843307f203440b4914f1e1635ac61f88e70056012c2e585ed11a6193c87689010e6e021c264852482d30d3c12e81e30a8a147c290819525a605a484988eb29a506561fc81e3069e03443e785790cea05ac1bf83cf032a47e4a69879f0b96239c891802b009644d443988f70fd2098415a4195882a1f3c2bc834f0cea0f3c0ff81fb04be1a748598915121a1be427f9409226a04dc0ca82b484bf182c2e585ed05a642dc851890284bb10cc0f180d10f9e19d48ab91bb10be44d44768819121a59bc07d93b10d3a00ac2e5944884b7008c02781e3001e1f3c2c485790d1e0d3c0fe8487257e163c28f852102d2026c0fc84c31c6507e620a834f0cea0f3c0ff81fb1a9e1a6c96189150df213fca048137032b0c4c195850f140105a60f1834f01a21f3c2bc8675079e4b4c55b88331026182c280913511ee0b4c15a8313109104a6027800f009a057c0118129069e19d442f9157241a1f3c48a93b10d3a172c1438cff115a4fd20afc16b069e296451483b707720eb44e1898d24ee285a094c1e3069e03440b5881901f204a452c8a29076e0ee44e180a1131904a60f180d1103203e407d87cf11da163cb328579079e48346898085025214040dc81850a9e236c44c969727ea0c42094c0d10cea04a4486913522ae0ad49fa90ad220904a633a93b10d3a5a5c85693cc809f013400780230f9e05ac1a7896912ee013c4b183b9076e0eb44aa895912c2077c0b182592562217c47688b72812534cb379271026e14044b7841512d61354285404f809a25dc4b48023069e003c33a816b06fe38949a381e52b8e221c43f8885116e44d448892b52562134c21785cb04b62554094854512c24fd412c88992139013600780230f9e15e41a7867502d60dfc1e7804d12d2013c7128b83268e0794ae385430ea6221c43f896f11ee22dc37c9271082a13fc9ae896a809f0d3c4b1815f12aa4a6c4758911214a2564027895b10522582026c00f00461f3c1a7867502d60dfc06881e3009a05a434d895d26c224544868819116e44d407d802b18e20d3c51482af0ec627e20b4c1690c8e19041a785491ad6026c0688f0b00ca19d49ce860b03c61f3c94d912303f655147e541919052269a0b4c647069e19d406887cf02d20644915834f01a219d40f1819110be0ad48ab86430c8a191c3e7857903f6182c0fc88b9103603ec07c8065047201240ca8251128d07e61a780d10cea064442f82b522ae190c32286470f9e15e41e7920d1a260fe4044805103f208e40ca92d31ad6204c2a1875311ee1fdc37e86fb109107e61a7885f22ae48340688675056a17bc30586451e16150c16993f52146229a0cac87902d60dfc1a783cf005608e43f493d50e6a201c47c808704c10646321864703c623b440c88b726ee03ec07c802b241a0214862416982d6263451483b51385059e32286470cea078c068888710fe206489a80fb01f2455c15a802b0472020c2f78808809b0d3c0078675004603443e7857902d60dfc1e7926d2c864e947129347061e191c3228753110e21fc44288f7103244d448885f311ca455c269802b0472020c4044023869e003c33a816b06fe059c0688169004601345168a732c864e943208647013655144e4404d804605a41a7816701a2003c026867502d60dfc9be8987133a590c9d286410c8e026caa2897a804705a4026800f004605ac1a78a73132e0ed41d58f4d1391008e0b4834f001e0134155868f0d1a)))) (q (q (ReplayFast.packedGroup 6 0x75a369c70929b51b467f0823f1c351b261a581588d7f176c01c93e08d7312fc3329206829b1c4c0a694b72e6600a46c4817903ad028e0518de08d5b028c77140fb814603ea34ec0a31e311936051864c8d37028cb41469181464b1a346c0a329d1198e05197388c9f028caa3464381461de218fc0a3063d189605193de828b028c0a24511814614422f9c0a31aed022e051808a8be3028c36845c381461b222c8c0a32cb1163605190748b0f028c8fe45858146582a2c1c0a32d2116060518db68aef028c853456181461b4a2aec0a311b11556051935e8a4f028c9594525814646d215ec0a30579148605189428a3f028c8c645018146450227fc0a3192113f605190c08993028c86b44c781464442246c0a30f89075e05181d687f708ecada43ab81461b44a4b406b8cd21c9a025c481009601ac25741d5814618dc3264195814607ec3b587750cae46342e340a3996606540ea803b0b1a0eac6a480a31a6e139469643ab875636f4684821503a90eae0ea85d907550cae02b8249248109861cf920e83ab028c69b8d1908d6346413087bf0f5a1acc0518d371a320cac236826103a90cae68c82611b8e0cac2468dc286570cac68c82611baa1aec0518d3708da324ca41944d1b3a13e4663811900660fec268448d8146138c69b448789562d5a218c5b70b5e188a20ecbf504262eea20ac23f24f90fee08c819511910f860178235271508562ec8214875706548e5438d8caa1aca130c0a308be34da0cac195290507e6a37841c832b32cc130819507560f842788587292a065413081f9014634dc2c2846d08be0e341fd84f9183e4fc4356945887f706541808da4871b06541c643e1832a517a1d5c195060237a21c6c3011ba90d5e14993a0832b0654195cd19014613a469b4195832a585469e85d1196600e4206888f11f6184a0cac71f03290c8e02b829685e300bc024823500d90a5e1238d9a84c3028c69b84c509ca105212ec02104f9085617891bc83a32264460872c809f013c2a4854315dd072e1438cfe838713e420e940d2791028e051819583a2070c0ab40a383a2070c0aa80a304221eb40e187bb032a58543914195aeaa27f20c3c5fd0c45060e195844881b701b440f812c8147028c69e871f0329028e0ca80a3046e07440e181870306036a0c3c58306962d3a06dc1951966036c0c386cf082207fc3df860b0f7618242e386250592139c01c85d1014608dca3a85410b02070c0e585770b0e097414b832318a6367c02884ff0a020f841c683ab1b86147c290846108c60d5c64d8261034a062ca5e8209190e2c4c58681e30d2208521f0c45508ae112c1ab826118be370a12ecda104ba50bc22a84570896379c1f08c5f1b8d0c8e28e83fb032a32cc06d81870d9e10440ff87bf0c161eec30485c70c4a139c01c85d1014608dca3a829709f2131c6cc85a908aa115c41c826104150a5e2c2834b1699061e2738039014616042c2858319e2278c6ac8187052e354c6148c2b220a15146b288a2830f07440e18183a89a055206dccb3032a028c19685410b0a160c2c384ed19da507c089801b084e10c401c85d1046e101c93e888d112e0bb43f58845104a354c09680512aee086449691050306061c06d8322886700ec8ba443193c6354220ec4f922090ab61568b72832b0654a7742ad96ea150c5bc41958a8216142c182ad032a4cd427744158b0616140ca933503f2332a1c6c5810b0a0e342408db31b5e162c27c8c2a871b16042c18587184630842c5825c855b0e34230846f0b020ab41dc8d28855b1504277941f199a32740c582ac8773162c5ee438d871a53bc66b87ad0f6a15043c38cdb0eae33342c081cb0b0630e461a858b0a8a2c5ca608463198d0e361c685d70bb637c21c6cd490602350c3ab86e90a820e34277941f1a110eae2c285831aaa4cd46d7438d8602248c844811728ed0d6e08b93c486af16142c18d63266a37721a3c6e70b4e42aa195c02109c10c9647681b90a021642189c0392b750abe2ec91c9080d0ab66f48d590bb600e408b86bd19050a5e6ab84f91aa509861308297285e341214bc293189d09866548c9b050e147463a425f91e6246212ecdb30a3a375a12dc01900fd07e61808dde832b065466d82ef196d065618082ed1acd06462b786f3233d059e3eb92e08257195432f85c68253195c333866881f702540a895ea810f1c2c0a3850a809f2bc42a38bea809b221448887c90cea12ac93693b102ce1a72007c00f13b5008e050933c802f05cc129400f802e003c0ff9195004626ac1a7821313f5005e00b81fb0c423f4a013c7070e4d005e013800f069e07fc8ca895f0046013410980170696255a026c02303fe0132013c00f03fe465401180270696005c4fd804d860a0bdc7b64027801e31c401181ff232a0d3c01384a32c26021c10981291419009e1a780d102d60dfc026821313f228340f080270cea04ac9a19205274a0a344dc404d869e03440b5837f135226cc0f080270cea04ac9a19205274a0a344d0402383fe07ec0114027866a0cbc4d2401783fe3e0c1778f5a801f009c00786211ea60652007cc71003a005c007807f0d861c7c026400f801e009c4ab89a90dba05ac1bf804f136a1f743e696411102248485f86410ec21ccc39a89af0ed2269a027c16b0f021ddc85f4027809e05ac1bf834f03fa) (ReplayFast.packedGroup 6 0x3732404cac5184e129c61c479fa05e3fa401a898a8ebf02140c580330156360c09746fd9d5e14f2355c37304fd0f7637e83dd0d3a117cb1884c30d46047c02b805321761aac2308463003a13bc0ea8c710e2a1c7c37987ff02d20f04154898315a5075600e80190502420413d82770b6a0f4c0ea43dd88be1a74b18844b08c2118c08f805700aa014ca4a84e72cba130c34790bb2cda06b43cf83dd0ebd1e7e00d80190502420413d82770b7a489c270475f9d4e3f8c72795cb1ed90f762ed875f07ba3a8465c8f668ebf3a9465c8f6a87bb1d5c1ee8cdf0dd11bf634e844b08c2117c231811f00ae0154029801b003a52542f1965d0ebe139cb368c712c6206b42618a4d0c2a1aac351879f0e4e05440c187ff0dfa1edc75783aa8dfb31c4101850129820f0437e47ff87a6263c246479fa33e1c6438181691fe213843b4d22707811d7e08f869d08be118c02b966d2c62130c35584ef0c2a31c400d801d0e2a1bb4759871f0de60b7c263816907820bca397ce9f05da3d920d8c3f7036104ce08c818b0066074440e81328d3b01c408f453f87a60d9c2924205a212489c99a41b18d76174c04280330c4e1d7a08fc4fb0c2a1e7c020899909f616ec79288330bf217f42fb85b70b6a07bca4a8e1f2cda1ffc6d38205023e118c2308101058a20b40c181b11305060e3ea8a370f0e1edc1d584ee823f010427d85f910660814a4a8e1f133216ec79285b70b6a07bc08f87d52702053c2778f2b09c2008409184490a7e1a741e983bd018a060a34ec69d03ae1dc407f84788a7f20cc02084fb0bf24e0427785b7292a387c2dd8f2b09c2048c0a782051332369c2fe966d1e4a23bc3c787b708de1ed44c1882c823f17e410285fd2cda525470f85f70b7616dc2da81ef0362047c0a784ef0ff214fc1eb80e10aaa1da229fcbcf1b4e2f742dd8f250bfa59b46d3882d029e525470f85b70b6a07bc29f91030e5e362401484e103ae1edc988472f804209ec06289828a7f17dc2dd85b70132048c26e837510a2296c2808d2f1af2162c6ba40999b1200a427080b31cde110c04c411f83de047a102c3490fc21c9a0d8cf252cda369c1e083c724b220b406283d306fe525470f81ef09de047c19687210a024434397836909c20eac0898021019e112415286410362302c5e991dd17ad06c60ee853f17d22fac5f78205009e06c229fc8cb11ae2204490853f17c11ffe02084fb0f3e26642dd8f250bee07bc235856f09c611b42b1845f1026053c1a487ff07820f4c280836510291ffe1a4814f0bfa59b42fb85b703de1ffc16f82dd02ea0f4c3da850106de0a9c8408b5d16da2dd45b48b2516e244645bb47ff8b7620523cfc041133213ec2dd8f25106607bc3cf846b0ade138c236855708be1ffc404485587a21f942bb47ff829e17e42fe85f70b6e59b41a487210ffe12341e982dd07823aa23ffc5bb0b6e07bc428881505be0d9408987ff05fb0bec17e8ea68f3f01044cc84fb0b763c9441985f90bfa17dc2db949510aa5a3c3cf48558082266479281ef08c204046388e1f2cda13bc0d68ea9023e053c39088550f6e32341d54855891a1e1c1e983c08f3f20cc27d85fd10aa1e7c2778dab2cda06b23cfc83309f617e42fe85f70b6e16d44cc80f1292a4c8427786152cda1c841a4879f035a0804754885b29ea03140c183c1221a207ca2082ef1ecd060e3368a37030611e242dd73706020bb48024855906613ec2dd85b713320104a4a81ef1c3e047ebb984ef02ae047c27081c5123a110c29e483389f617f42fb85bb133201040f784e709d23c9430a966d0e3e1bcc0ab81c5039a073c09e891d09fa02cc419884910a2557413684550549214e42982f505ca3ab2429cebb05da3fa2424c4430a7120ce05985b705be369c2dd96691d9a0f1c4c182f3105b2b345748ae515e62bb456f911915e10bce1798f6f05f63a42179c2f305ca3d7240fc58b13c9206e5ef8bd9094a2f7240ac10d28c2049c6c4481383de2026a878156840b3bf47eb8fab1c8e3ed42ed820507ee014474647fb8a92150c58847f782f21fd60ba802889f726642f186230fea56a4340832b2cda19ec3d987b910de12fc3ee81ef00821fdca4c8727029e1fec5088f251b9e202423680b30ff213ea404c3c70f662844a30810d29c636241bd81132b221ffe71d8f951f2e3b2c74947fb8cf61a0425f80c505520a9408695452afe03746e7836109f51fde0f7871f0de63acc0ab8a11018a543a3fac9990bc6188c25f87dd03de1fd43fb47f9835a13ba3fbd6ed02191fd643784bf0fba01040e380ff29821acc23586610caa19941e3816b1b1204ac75987f189be13ba3d2c5e30fce01043d2844b096a1284075807e8fcf19fca8c47d1a1f60caa283c50725c5164e2ca8593037a4e4a25cc4b921791f2622e970c8f8b06fc8ef47c387aa05040eb47bf8c42471a3ddc1e90ab91ed60f780e103ad1eb61219073222d1e96b5f962a8f3f2d4c5448b512d7e5cfa3c5c63d03fa19a23bcd1970c6611da139c27302f24a5c850476989c215b473781d68ecb177cb06476386c2442239bc14302ad017e02f805b03ad1cb609286d918dd1c4e2ee8cdc8e17249c47a913e8dfb35f41778d4c883b0f5c1ea841d000d0c7e3a183ad0f150516083810102820d0c8ca81d7191a051418f816f0df302540bf46e7812a)) (q (ReplayFast.packedGroup 6 0x134603e88f283071994230811f2c26060c039846108d611542378281113e0ee67e18fb31c860bd43af418380e22aea039c0730496047c03883b9050201cc12583dd113e584c26881830cca2aec38f83430ff2146a20dc7572b39060e1dc889f00e6092c08f83dd09f6014c459949500aa5974268841b01960544b0982810c160194638871f06861fe40c185358cf2146e7e48cb91ec5106e0a8805308f21c7c0c182a50552106c1d79418830733840c144d180e6092c1dc811f08d615bc23685710835132e15283670551106e0a88c71054a0aa429f83c0877301cc125811f09f6014c459801907ba178c464841b2c260ee4274846b09c611b48408a95083e274a1dcc0730496106c0a883dd2c26178c27d811f00a622cc00c88c900aa01041dc846f019a157426588b115761c8435987c10a4a2284ac644cb952a107c125860b00ca31c438f83430ff236ac41943b980e6092c1ee841b2c26178c27d811f00a622cc00c88c9292a0154b2e801b003a132c18683b8899701cc12585e3292a0f7408f8019003a006c27d805311660154b2e841b2c26132cad481510c16019455d86610d4a59b41a4871f0e3214d4a6086788997232484083b9952a107c692871f077213ba20fc4cb1719106e039824b0d390ee638c87210772188c1c685c709b61b5422484c908f10ee62db86150aee138429887412c4a11e2194c301288106c6ac98fae814b3cf41438fda80e701cc11883dd023e029402a801900823ddc0d8807103ab208406641b189f60f7408f801d0b2617e487885f708da5a3c02a80cb018a439c27d811f00a622cc1ee860b00ca2aec0b38678814b52540398231023e13ec00e83dd113e075405283290ac6114c0d885930c2a206a194c4fb00e608c40ea80a512063dec08f80531166006c00c83dd08f25a3c48685b50b6e17e422490f10652139c16f8f7d07721e7a194d38328320a945b741b188f2138c0d888da814b52540398231023e0154b2e84fb00a622cc00d801907ba227c2f1846b08aa0ca41188f73083618cc13d827f2e3a199491386230b6e138401c8f7d1eea38e47b78f790a3a029220dc0391eee3dd471c841f1e5a12049ea90c328250ca6140934b09090756a4a80730462047c02a965d07ba227c0ea845506023e0c2738f7b11ae3dda0eac073046213ec08f801b07ba227c18082ed1f0613a423c890d0b6e17e487882df1eb501ce44f80730602075422b84550652240c5b74329883601f40ea845708aa0a94a1695450836010419480751cdd0ca620d81d50896227c039845708a61154152942d0a360ca42f1863d2a8a447c2e386172d1e2aea265c4a7171d1116818818b1cbd107e7be818b1c71106e039889f06022cf2194d02b1cba40b41fb818b0eae2104470854e83ab0754039889f06523dd420d84611eed106e18080391efa3ddc7c0875708c62e749ff432980e613ec44f94951ee63dd4777832910720fde2ed803925d10ca63f5946683ab01cc27d889f292a11ac271846d08be06c40ea90171cb6407418096c283ab075478790232042176c18088b883ab0fdc24083290c4e174c0ea8e2b1cbe01442fa86bb08350ca681990351e2a176c18086bb09f201442fa84d1083d07562408ca5115e210c52241b19e22407c72e9019205a06c4814407389f6178c02084cb08ae112c22984551f06139c0ea88890c32245c48c82a50dda1c6c3798715114626fc89488f700e6543ca308f25088a18e40148329078e049c1bd82dc923307f431e8eb2922f112c7bb41d589ce114c22a845709f6047c00c8053116624342da844903aa4e0ca0c82a51659243608f801d0896164e2f186230fba0e3447b44fb80ae17f412484fa8997227ca4a859311b63e0c2738f7708c611847ba8e390996240e5ce8f808997021401c84cb206640dc08c818b03a253f2265c0850072175c3138c591072210444c880f2d2e02ac0c5901b1e2640c402885f50995236e274845f205d164e44f859309d211ac23690391cca409c01c85d70526361c62c4593a92a3dcc7c18f751efa139c7bd8f790902128c2c948b98d7613e4268910491130a04840888922d1164eb74858b0b26308a451c62111e5227e45c807d11b51346451889f1086231c26848f98f7a1ebc39348dba6e622e446d8e9b0c42130a268c4d1000a083247bceb300d523d631390da91e7584c55d48db91722366b6486211575235e7b98f792dd23dd245cc3dd2c26525408f80552cba22e4029805711663a7c74b88d70b163a8427184531d3a5ba474c48d780ae3a045a88bbb042659b45fa438d8cf60e32464d34b04f654d42da96ef0c4522e61ee8e9a916742ecaf782c487e722cc08f805700e22b1453e8a8915821524638966d156a0fcc55848b3823e015402b805300320f742b88a7503ce193c0ab832d11622a5412980cb02e606ac1da8ac5157e2ad45608543241d22c6140927f04ee0c3423795aa91134e0ca16488186023b1243bc56105bd21d673c906f20d6046417a8c6a90bb006c00e80190c2a3c22419cb6916da2d7459287ad16e91e7e3cf8e5c905b18e422445358392047c02a8053292a597427783ab0a6a080a33cc679103a20b441987ad10b72a242538b4a90672ac42538bf28f5b0ccc10987ac905b55d454f481daafa2ad233cd60516a22b045fa8c231776303c10986790666) (q (ReplayFast.packedGroup 6 0x258e331866e92b718ec4ad474d8e9a52ca4b0c6630e9d257e3eb86ae8b7f16fc2d9866e92b70da413c49578882212a3f2c4bf0d62043c973866112ba0f1c4ad82510fca07d44ab495d8f4e2b9a369c7e10da5256e19c82548147028c215495980be089a4abc51f0b191df63b9877c92ab2384246495387ae0b04850805b1299254602d822c91130064444419183225b9a4a7c0a3084d0d3e01f858685571a04155834f07ae1f74334848c929b147c1164087835a021a4a5c7470b8d2226008888892934adc38785c6928f16f413e494386d20efa496c7e32cf1249e92e837d12331d2c2e349178faa28da294c52928591df63be848c921b118ca8848e18e221c342e348db923a075a46cce6f0a79235e155834f0d121a1445eceb313bd18e631c848c91731c5c38e848c916b5c4c16047538c66171a15cc2ab069e0f5c31982b90ea522ce1b383bc91630aac1a783d70ef6195c33385f10b8d141e3b8877b091901860308506821f07040e9810e915f028458248a388be1ac218ec60506391d4e3a9866e8643084400385610642198c2e347898faa1e2244fc17503ad222600d8e349103071c0df81a690eb1ec43d387248d3b21d434e8b0490eb0e741cd8b1690ab05ac0708ed90d02484c9738527121d20ceaff87f3112e002c4028ee88d231a0445a803f1c6a0f5c0b5890f0d2205d44ea811d13fa0de43d386b4905b5c6cb1a44ad917a12ba204c58b095a59ec20447c985ea4f123cfc30124f91e360f390a88f171a942ef86330bfa171c2b0919513f91d5644090508ea719a427f450382d6140a34ec3a7182518462e786108cf305440a7808a8c974d2c07dc09301f517e60a88593829e075a2aec3192805153e02485ef18ad134601f805704ef51c404785b509a209da29ac7c92d11140e281837a8a671f24a4a422f8c421f748b394cf0a3e08ba26dcdd30e52179433444d182d600a4117817505aa27d220fce3103ad007e25f865f0caa373c00f408d838e06ec25f810d011a19fc97386b1003a11cc76f94950a66578c9ca86812a024f74347841f09a2136a27dc7570eba3e5a268c4d11e6e3cf479c85351e65134627d8fa109a23f6a27dc4fb09a23f1c7d78fcf0a6b162c27c8b9889f73e6c7cc858b173213e47ce44db9e763f547cf84d18bba5bac203441f82fa563425f86b1078a1ecc3d587870f1a1c7cb3443e782ca1ccc92743dd80a6536210bc0c5018651e20eac171034901ce5028786803b007403e807283073abc4164073801e007430c8621030608c40b38073065a13ec44f85e30082085c20f84d107ce33cc0df81d521020f74458942d2a42465a1f3c4db03ab0f9c17a81d489b7420404b83dc89a3117cb1884c287bb11e42718fc705ea0f7220fc32d08c6107c04782f52b562dba20fc00f019a106e48e882087f316f416e43f3a1924e5a1eec5d705264f1408c8e44877356647e341d59f8e3f0c7218c59031617d4420418383aa195c0c1800f00e60cb42f18669270107560c1845508d611bc230801d02ce01cc44f85e303aa19bc31988a3061a0ee20eac6210039047e0e081d3021900761ee811f03aa059c00e8073065a164c2fc93810c2a58b20eac69d03a90f9e236879e83ab178c1ee8167023e006427d80531166232402a807300820f9c19681d5210257ec77c43e787ba584c2f18167023e006427d80531166232402a8073065a01040ea9081040f107c54a416782ce060e03e869c82cf060c10384a3042e586cb098073065a13ec305804100ca003c1f3811f0b2659b400d80550bee2154766815702ce079c33c43e791b2081a10bc4a32c262aec268869c840f060c140807309f6227c103846d08c6115c06583f309ce0f9c01c82f507f220e442088c12112153c7e18fbf042e3d8a1fcc2f50072083c2eb8fc687cf11b4231845701960cb4b7b83f30d9e032c22b846308da0a0416e92272d1e0bd41f343f39f860a041fc82991f8e0bd41f943f985ea1e3c7e383f92092106c82843f9831a1d7457a43f39f9200e42eb820f107a24141f98f5728723d521f9c5d703961d5c7e143e79f863ecc7e3804f2b39086609e8126840f060c039832d09f6178c02082a5055255141038453285a1e2c04b8e2704320d84996421983060a94103942d08a6551427d80410432139c48c93830bee50641628ecd039a5b9210cc2070896178c0c182a50f1650b4039832d0082025c27d95451c4e506c22982a906fe0a0444f860b00ca13bc26d853309ba14c48cb80290bee15dc2928ecd07ce50641d783b100ea5a3c1f980f10a69081e0c182a9054a0a0403984fb113e52543cf847907ba08c410c84e70ec60bd41fc82071cfe1afc72942078072081c420908928ee045c72b8e55287239421fcc3f90aba062c2fa8841272d17d60199089101e52222aed0690d7e3ff21fcc0330ebe081c420825f022e3d9a10cc79f0431097e844947684330bd427786dd043200e4103884121120464a3b42198072081c41e890510722114419855d1cfa39ec7388e2d192a32641fc93ff0bae189c2fa82192aee1d543a9864b0b5219d4182830904bd20ce01c82071082203c844948903163f323cfc4e909c6117cb1d88748abb39cc73a81190bae4f122a7d43b20cd14fe08c8c6a8a371b3c75e41838502060c44f846108de11ac22a83b900e5060e0c1866508c2) (ReplayFast.packedGroup 6 0x234140934d09a246b21e6c45d1f0e18747c441b1aa1a0f340d884818b1a4534b1a41b1811a1984046858d051e18cc4bb816b0502197c0d886a50d421e2c2a7971283630a042c6828f011a18cc49d84bf28c23e2c34780f11f2625740d88f8709023e1422a846b272a3e4429e87fa890317b471d80350786184444b888f0402209440888bb095e12047498f8908b215a47c841b18b1a0a04147808d0c6624ec25f804b0d1e03c4968892d1f263e2c0d88f8508aa11ac78b8f912bb623820d8c3c30362223c77888bb196a5a2249dd70929c64f7247fc1b11de11fee4f287fb162e151461a481f903e3652470cb5516a2152456848c99c3a08fc82c486f871e2ba2416cb55073a2d2240fc17b02f21d3a2c6c86f0b191f46a8788148c1f173c47f860e8d231f74324d7170e5518ae16f93fa87f70fec9b245118a225a142e344078b9e516c20346178d0257922c6c281097e26f404645819c9e0a147a1454f8cd21ffa297cef904663dda256c6550cd204ac6ca848d0dae1b54093449587a6075a0aec15d1c1d109671e82851e610f36330808d897e02343584355805e4e220fac55509e106c601e85ef046e18420c1c2390a9d0246224852f08f9023625f90fb079a012c0788183011a52c40488457036212542c641b1897e5bba048c4bf06aa02360c181b1084a02349d784bf21f6186c30a87dd0502012c1e6868f01e2586c7d7958f1e821acc7ca92e70cf6030c059861d1f76115c76f845b0b1a14ec0fa8648811b4ebc3ee8281079a12fc01f810301fe1f447a08d3f1f5e3c0cac786b31f2a02247dd80911dbe116c061808d0b261494b828dc50c55109625f90fb0c360a0402583cd011e23220d8c183097e3f1a0c1c4bf03061f7485e81b086ab5c340d8d5170c2a109430d87dd0d6619ec1aa955a83070a1c25f90fb0c3618543ee828100960f349d78691036212b40488f2103f607d485881830b063b7c67192e72b1a030c22d89a70a7512b60788281079a0a1c34881b108ae46b47908581050246b479095ac83630a1c2eb86150fba0a0402583cd097e1a3c07886b321f654040d895ab2b1a3cd43138481018612b430b8ee70ea207d41e34691a75e186c30a87dd05020f3425f868f01e2040c07f87d12c361acc87d87c10cf654040d88ee72b5656342568f3501223b7c22d80c3011a164c29d97050c9353dc315c74d077916367d2858d1c31187624084af2d6e504a256d467090212b20fac1f523a1022631580888c2f1924257408981121204a2194668b1b3c0c2ee8049046a44f22c0c2871dce0c8402482352a8107a648e815680f301e40f48afd07222c2a1e6c4bf0502543c84087e50fba43ec35981ef0799140e63b82931a7d120e0eb837309190a261448e6a864356547d2406f9f26383411f806e84ef3e4c11f8e0c8443025413e827b02ea1a0471a421dad0209e20f4c383073a2c0a03cc39b074e0e3c5ff404b843a012ca70807d04a208440038a5f00f24534078868f04620a0423784bf25ce257413b837b2b2208840f486072b4509de8a6882d2699088614195a51c0e3ccc70285d128950876118807900fa297c025825129c21a3c078853500dd02ee74983011f2d01be7c98e0d1f0e1744017944a809701bc52f807d00f24534078868f04620a0430b8247235a02ec353846f269a4b9c0878503043a25ecac881e92b4611741418f351e663814703804a843b3bc47068f850092555205dc06f048e46b430b861d14be01f403c914d0d1e08c4140958d27a2540479084832e1a12fc35987d72c6a5444973816b01e23e2c7788f951c1a3e24024802f00963e1c8be85812a823e1423686fd1f22207c7c7406f94be01f403c914d02d608c412a824d0c3a185c05d86a70d4a1a8442a92e72a224d34281806f043a0c8432a88e0843b0a042c6959080df11bc7068f850bba03c403740bb80fa09541268a5f00f2453411882812b1a023c49d84bf0d661f5c34889bb0442087413b80bb0d3926ee34882812b1a023c49d86b30fae453434e858da5ce084400381e929261632348c0f11f163e5470685d7005e1a440378f848d2303c434784572e1a3e24b44804b1f0d134634884d093370a0c67b497b85063cda2d8c39507420e8c585428fa6ae0a3c2d8497785024f8c4dd49558ca6197450289548fcb549c71d82931f2901e614080790fca4dc44bb47e58fba1884af991c70fc901e6a86899b137e4dc4310828100f212fc4ae960f0cfa18b4a758661077e0f1c508897b27b9266e4df9371050212fca87960f143207a44cd49bf8c4253823f2c0c30fc926f63308a75078d26eea1e8cf69373173c2e58fa491c30c9c47087a90f72422a4dbc5d72b8126ceb1884652c25269e36c94a8934b18c4425499d8296073442548e191c20c9a4cdc6612e95265e0e6831b0589264e30d87dd0c2a1c6427f87ff077d263604a94a2931309f4b3f85fd2d01154e2a9942c930f0d8416e85bd19dd26160b883be930318fc2e3497d812a09f24bdc5c724ba36224bcc0bf0166372a2c6c5fd0b1925de061946892eb170c2f884f092e32c8c2a48543163925be3dc87ab0e4d25ae040855492d317ecb42494b87a6123446dc4c712951d1e3a3837c913f247444f416f81fe040c01f816f015e236a4b3c6690e4508be1278057045d25962a48b06845f093c6e987bd045d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa820cdc36303360f02522ca0f1d650ed61da81aa947f1794331876b0cdd28f62e892ad0415285e1528a170551125674b83011f610486aac86cf0242047424a82dc947328a474883011f0528c617d8a30946742041b087e494630bb47ae4a2fa7423e12392c7d50e4928b633682a505520ec4a0c4a2b93ea0f0a31cce9105da3d6a31ac6350c7127864f0803b006e3882514c2f505ee3a9a513ca8f17c62a9c2528aaa944b184c2e88cba94470bd474d4a219f363f245f28e9a943f08dc7824a1b80ae582450d4a1d8eda27fa50dc5831299285e13383c0942b262c7764a138de61ca2508c5df030d26f65ef8bd9137a2f720a6c14d03fe5372507c63b0c6e22e24e4c2371d020bb477649619d460c047f047958e3a2722194c96102c30ca40b045118f2a1442268c4d1170d28360df84a094175d4c9ac42e386da50c41714a09a3ea45a43c847798b6a16b43bc4a058b6a16b43114961a61a2582500c059092127fe3d887a70e4527ee272847c93f32cbc54284ab166127d687794568a5311dc294847c923f202c48f49f19bee2c4a110c7d5044127be67b8d1b011234824f6c9770a0e0a3a4f5ceff046e3f624f3c5af0cdd0b0e1618fa2855f1af415749d793ae3e2a243ca8b16b22a2c546848693cb35bc24f49e19c7a00cc74a49d79c863a6c0c489d693b349f47c249d79f363d8c7e4870b1d350b0e11b8ef281c34ed402b93b301c20b0a4eac4b50ad5273ea308378939b3a8c1768f689397147c1b549c98e2e198c75949c7837a068a4b8c58912e11ffe3ee87fe832b199c0ca49c587363d124e0c1bf01f9261e4e08ed88b6305ac73443fb8b620fea424c299130d1c2e01d870a8397175c0e544978b7a125a3dac9c119b1059e0b38d0a83531b5c0d447a58f4a00720bdc17b109109ce07282728dff0f5c3da431f8fb60c7a095c6ff0255270e254920c828f051caa846ff8dfe003a4e0d4f1001d01e61088078891712a424549bf8f725b3a4dec6731c011fa61cd8cbc87bf077c1ef428d851a1fa2104c293041126ee0f396548b0b18b42c243138bde0c4a112d0df044a53da4d8cfa5052638f24d3cea50526388206cc03b01b1263e74a82ed1ebd22ee00f800f117526261198ef28ef316f43bc49819f4e0c0474a49619f4e3d7c65c8e948123024423b495d8fc6531a12dc01304b5252652d894892ab1d341e04949a752304a42ec7dd0d46217424648e1854a09fc35cc2a506c20aa230ec5f10a1912fe136837c84e309c415244b99dae1c9a025c12103ad007e02580c5003d12b64708b51241e2d22025c04b0959059e11980068097012c30e84bf003e059c3ee84b8897f007c30e82a5097e1ae4ab196bd0aae50b249dcad116aa0e7c5a4492d883a2d4247fc35f136122f626a85389177338c4c0489f8fae3b44357867b1dae277a42ac09504fd1eee70a82351dfd1e2e276855519d91bfe00f80c52af512b625f84ac8c3b199400f404b897e012a257caeb179e0e7c5f044018f9610042c744adaa86007a025c6ff003f012c00f84ad0c422cb2256c4af095a01f412a454f87322cca083c1070202075a29ac949091914ce717850089e71f7476844af803e012c1a58b2c895b012c00f8b2c87f712bc56a8b8a828b19a4b73410f9d163bc200fc01f0462043c1fd8615239a05148c043fb803e05141fd41b18d02574a0a2c231021e0d0c25f8532821f007c3cd804b03de007c4f6939118e246b4b36832d03622e1a00fc23100e2007c3eb84ad021e07ec9da8617065617f4b3e921312aa0514359410f895a31c4b369391235a182c03282310096043a256c01f0fae4efc33d867d0a6a277a110c66912ce1dac246401f8462007c30b93b500ee01c43ee861d0c2a0cacb3e91cd24261ed42c1863b044106a61b282dc803f46b4032823100964e44b368c71003e19ec33e81a90c16043a0d4c7b318e2284445e401f897e1f7435984ad013611bc04087dd0c3a0e3435984ad08e211bc0d4816b003e170c2f884f2895b1f74359861d0c2a186c0f7811f2a1e518408680dd071a06a40b584ac8353186c63887dd03520efc508854e8c3b1f749df4611846e3a022f6d30d1f0916361b285f283530efc1e381a9131d147e0b9851e8ad30f1c3dd83be8a6b1b0c76b45338fba07ecb8192130d0243ec5ad91d32116153c4c441b1971e2d8c5be8b8d222e084c0d8451f8392080c0b8896089a32e4c1cf8ad6895f0e641cb8adc829b0f540a643cd82ea36520d8d13723dd060e73683c6821f2e1c5968b63171e1eb45be408d842208a403cc0070a3d012e0468661036216348a6808d009601e40c1934d2c6a043a0c1c6a50bbe1a9c8d685fd10a9043e2c680790362023402586a71f161a3c0788f2f079a043c2fd96c4820708d47784079809606c42c6914d02d6040c07f84af0306266c06180b300f201c4240c03f113e00a20c1c4af24260cac0d8808d0d4e16340c1845d00dd060e0468533036101be7978f8b1de23e1c0448f88809706c404684d100964d3424091ad03621634046868f01e214d4037404b89a21634025868f01e2484cad284811c1a01bc2e8802f2962060c77844d1836216348a684d101861a72268c1b1011a12bc237858d242603fc0b5804b0d1e343c7c284d100ae56fc49680c3016611c477087fb1f21134647f95a4895f06c408281030b1a) (ReplayFast.packedGroup 6 0x196c12d9629002a00fc75995591176576455d84210a6207240e9943304a60daa298c32d117214c42a08be91392273245dcc4f1175291e1409629002a0ca40d682df2d3e16dc9fb495780522fd44ab4a119f460c4c74a44838cda040c1a4973d029e05441a5834304b658a401f865b08ca26cc2618a110926291c38e848306d60ebc9428f4b14cd0dae1e083d306d5120e1509433090650a2523c281276e075c52383288feb0f4caae87f52151291ea9c8a4698a717fc9fb4aad97ea3ac424d494f9ae2253a033c02f00cd2946528940294e7091c0c3436b83ae0dac2464a51a3ea2942074d64f01d203b42134a5199665a242d58aac9423130c5289316820726cc08149cb9e0a08d470d419f9d124c82085c1bf0b2d040e085866d02060d2414f829d0bbe11a422e80cb095e0d2c3b2818700dd040e1a495c90686042c38c87210e3e0d2c3368281065a040c53984312b5214040d489cb04a6067c0b08be882072844336810297c70054ab341038502040c53584af02e2159a081ce0d020628ba508c10b06962842539cd1518b64e82085c3490215294642384c31796113c62b499d933a14322aed30d1de5042e4d9855d05360a7453994910216499c0f780e30ace19b42518281065a2944b448c6708ca314a539c55d0536095c5398be30cda0cb461f8e17050230ac2578cb6987f2d245a98a8926862cda5f1c2810aba0a6c1188a2f0cda30ac2574a738aba099c1a5866d0c8229cc5358c950686282a539c55d04ce0d2c336864114e62f2c1a1884685d310bc1744a739c2e4c5c5398c949797130c227879097173e8c11f8e0e94a3094464d455d97c6032c5f1832d0cda11a4062855d04a2385c6278c3e8abb2f8c062845d08e211a4336829f05021904257855d0cb619ac0b582810c82294436692491daa2e2c300884a94a30844003816b0a6a4bdc633455d895e29445c591f525fe15744c8c9910bd92e2e64a8abb04622e2a1c2cbcb179e0e145754cb7a962319e706802f18cd32d6128833f2805319e7c98e0d18ce3e1a075c49b093203acadf4cb3a3ea5a243da962f057d213e7cd8e431e6e213c7d94ca993c23e5c7548f8522a23d7264ec1c7037e068a5f1c34b17c53266a768ed497c70a841bf924924ce190419683431932327470b8b4916a62cdc6278be2993b190442395d3192a315c227849e9937385c2564c9985420dfc32091f5192b2ccc2618abb19273f1411f8e108adb15b48504c918ff64e847d04c87aaba0f02641cfd9047e385263acef11c1a4e1c7c24c6ba74631acab28b1698d70e941c58c0498bf304461d839f16290ffe5ec8aa5179e0ffc5ef44a5987630e42528c2698af52c411395d300b61282629ca6b265612ba276c1ad09d9313e5448b5309562d4261fce03095930ae2b8931a98533b5427084212195294625787fb14a12fd60738f1e87030e0457f4bf39b8205525f4cbdd17be2a945e784ab1ab92f8e33a9252973b2a942558bdc97335d145354b8ba74240f21b8c1d706e22a325c1c5dd0bb617448314a5191924e848214535828614343d485348f47113c3d145358f621ee429a49bd85be04f40aa481f83ae155440f848c87bf2f3c5ee8aeb07be2f823d6c64116fa13d45e78bc5167a2f745d285410f5a26f430589df14a114c623a84ed0a6233b25bec4f1035a3aa23aac7b10f721ef429a42ff85fe1d520cfc3c1221a1fea0ccc211000e067c0cc805f033e066434643a7871e0e9c6024afd8032519249dcb13094e2c32256c93b0959008e0f18022915f22bc9088afc96632cc45964b0b80364f2a373c0930dcd2c0e2938b028d3b0054a4d40c7818e02dc48e44d18d3a1342416c7051615153e4168b250a9e2caa3f6c7ed034d22be4578ab4965f212c53a80eb08550dbe1b78b2e8e071c143814ab995ae0e4c5c04a839f2e3e543ab8f90882b38447e284151f3529ee5418ab914f512be53784ae96e700dc8db4b5b8c5246da40ec81d181d2d663a183bc92d31e14919461d92d2171c744861c96af00644704b4d99fa5b622cdc59b08be3402599ca8916922d2c1ff8b5296632a240508ad0965f18ec3a74b2996a6191c5aa4b2380960b7a288c1430a6a14443dc96b92ab525065958b27164a2504594406180c2128242dc85b16a12c760a190cb2d0a08b2588c4c32b5522ee9d08f9a8c9b07f432647038f621c0c45d40a38bf6028a545d07915160bdc7cb4b0f893e03ac9204b078d162c1a585c70708552c1e07682c696074a9c2e34afd95822bbe0508b1295d313c427a855726692b9e23684ee81b3002c06c4add8bc6061a034c03100d11ba631b863b09f91b8e37485a10dc52b562ab9308959b150c9bb8f0b11ce06cc46991e4956f1b3ca564aa7803e2a92284d0cf108e1424285860529712a3e2f1960c951b012c1704a8ba0f23dba53bc2df035a5cb253acd6f093129be5378c13074a2c12533c71d0b86299a4f3c5bd13cd29ce5aa8b49070e2d1a537c399072e2c5a536cc13181e150c6064a6ba75258fc5f04a69a0da08dc7934a678e9e22e2221c4430f15271e0e289c6924f05d44934a658d263a9252fc2fb18b929760408a59833a065c0eb42ff9d360bfc7e4411d82d602f2025c11d00951c2e7498f851f2e1c2c7ae46098cfa182252bc8d72e1d294e3d8908c949f0da41524a4d8862559a523d42906da)) (q (ReplayFast.packedGroup 6 0xd2c274963109ce5a7c1a186ed06921bcc0f7801f134604cc5ff87fb182e118c07f845701661394240881b09d9305e1968be3182d2ffe27484e727064cb45ff4c17934607bc00f8c1718ca2c8c071881b1f85305e03b81ef0fa10f360bc83cc97c7128c23095ed0fca0e8c5ba8d5d16d904ce27484e7003e0f1c1e0821711921f4408686b901c6115440d813291930f4c23084cb020d05ee0f786ed068626f41a584e92c62139c38f83490de6104c5f18c1702d63d240bd8c290ff62322614c949106e0fea60bd2490692085c9334be3a4922f8c4d1c35f134523264648ff71d924f3c82c4bff89ce501c0f790712dca36525f1cbe324cd2fa606189ba97c707bc02180b31e912f2e93e8fa4824f07340938bf4978b2cec9088b4092cb259460b4ba18bba17447d14087a196021a216c7dd0859266e4cd8d0e85d70bac7474b9d9bfa0c0470d4b9982c22e6243bca311d25047608e8876973349f474a8ce71ebd2dfe8fb8951058110b621686b493df001c4f78d248267390c7d98e9b02663f0a599c5790afa15fc61e4adb9f8a08f47bb4ad38dda399a54dc6812b7d2a5e33280dc948f3e2c17d8e9a8d871b0ca3f4a4188b23702508cec913b70bb47fb47478e8e53e2171c09505c516363d3858c924f0094493438987122dfa4bbc7cd2ce5140e4bb850289e716ec27947558c6e1d523a9c1fd0ea525ee007801f148104e63e7813889030f4c24043258af20c92117c621045d21760e4885c8c974f8c32548f3894623ca1f3c54707cd146e0ff851a844b0894a65458d8f66163245dcba11736151c56d486f92161b8a427ca9b152e2a642548b94831f20540c7818d1c450e8e5bc8ad30a922dd21c4c39507120e8c5ff48159d6e402c0c58e588feb25ec7c54105820a3c123dad58b179221bc5b647558576538a0a4c5b70e1a05223a6cd2721411d1e3d487548d8700dc976455d83c6539a29ac04b05b514c60e987c1109513b64a4904e89cb212c24d86870855129636c812507bd125e9e9892a89072e745ef43ff80ae26621f0c8470f22315a189c247048a0cfc24e8cb5062503ae24e94b101d504ce0998fbe87bf2fd46b7884a8627126424d805b2a61047e74d8fc906023f247088ef90bb60f82082c3011d01040e74d8fc91f8a3be4180831281bf385407a8e4881bb037438f810301ba092c2ef960d0502387c574832881bb0d24081866d023e037c08283ff09060a7c14d807100ee1b740a8814f0c820cb41ef80dd18ca1b3ca5683431366041c6b882dd09da3c941a6854108b2213c4f88c0b0ece129206ec3df01e20cb44d980dd000e02046578cf71a0e14c469c43df8d8626aa06ecf250dba19041e083df0e9a273424b9461021a20546b880dd09ca596a24bc4a3139212b2241c29b148d0ffe081811f020a01c403b81510cda0a0406282a10b6212bc24b8747103d041606f811f02060544082866d0502096c29a829f053615741ff848318ca1b3ca56834324c6161a241c37f0c8226cc24181810f6a2a245a98c4f166e2d2433a96428f6b278416195dd0bba103444b881127aa02ac743800d0fe5120e36e8641065a0f7c4e68483139222ea241c9cd1392120a1ffc29b0bca1ed436783fe8abb14d408f810304b604143368a1107fe0d0c9d943ff853e278414d837f050219048fa83ff131e17742068897102215741e0818126fa2f2c55d8e4327aa3cda2aed1f50cb60d343a6844913662f2c55d884e8a6b047c081825b02a20414336832d0a6a157415080cb08ba11a4257806e8abb19044ed931704ce29acaed8b328a6b047c08181510cda0a0402b8a1100fe00fc24b8b99095d125e7498f5d05da17b206fc11f02064edc24b87f505362f8c5c2807100ee053c33682810a6a157406f8f250781037e1b181072b06037a2aec161068615745d28b3d04262f125f1c7f50536125c08f8103148f0d0c07047f58206125c038807702a219b414087f5018a16c4257881e8feb040c336811f02a2125c0388077018a0a842d884af19521d1e18c8746892f047c0818151029e19b414087f506522844335829b053e291c24b9745221213c224bc00f07820f4c1b1858703ae0054a9d84f109ea125c0d685571851291e24b87b49423015c03f8015140331bc2db8c888feb047c0818151020a19b43fa8281103e12bc53580cb2e891fd602b8b1d0fea01fc2db8be293b7095c14e863304fe30fcba284af2bb5207eaed8a2e8feb0d0c8c7474780e201dc9da82272c120adc02582691c6917fe2ae930d1421120e1bf84a3001e179432083c107a617fc24189e1131e273497585eb0f2917fe3da82bf038e1d1a29ac1ff02c2276a241cbcf17be2bac92d8ba4829b55fc250411f82060914b35411d87a60b6a082c10300b204143dc87c11402047c6f68c5301c605448b192470aaa0a7c08e411f820604142ff862d0f72003c629866b29f104160818483029e0544082866b0cb603149239461023e038c4a795170a6a136406f41058206120c03b8151029e0164336810502024b540a6865b08ca113c25a948b2a2e16dc30187f51e46458c1a4871d07822524687881e829b040c24192d500fa0414080807702a20164140844f096a522ca8b85b70fea0ca489c82dd2e1e0532298c2ed27d5120e081866d0502003c241814f02a20d241a583432c26211c523871d0e2e) (q (ReplayFast.packedGroup 6 0x4f44ca8025003e37041be86ed0132487a0fac1f50213038c0f787370212499c03e807701c6041c01281ef003e055c09e82d906fb293439442d982d6179437986ed2c5a51749838dc08213042407181ef25b504260718107271a041c0f7810901c6055c09e95590fca0bcc5b74109a4ce01f4071810703de04240a18a8b0fca0b64592816703ad0426071810724ce01f401281ef0fca042216cc1070fca038c0b58025079a2a2c3da85ec8213055c5be84f509e2071409e8b2516d22db40d6852b02120ccc7b741f5820e0aa20c8c191074e2c5c1c88afe83232ae45c9410781c607bc07e8106821b16ec0fd85b30c4657dc4d5410783ea064408380e3004a07bc086936905b21ef43d787c1039e19b41b542d9a15225a4232844f0ed21e2a0c8c0e305b231c40c842d983de03f20c8c1f5004a07bc0c883d70f7a1ebc3e081cf06d628b483e419183de04340fa9545032201dc08380e3004a42a40f482d9190e113422142d98ade110c83e42afa7021bcc3ea97790f7228dc1d541f598e207d4071881283eb064403e810701c600940f7801f020251e439488f903ea10c485495668323038c5fe4133a6ce3e02091c01f0b7e0642083c1c501c607bc0ab40e3804a007c09980dd05520d24071801f004a04cc06e95c9029e551415281230dfe0abc1e083d30d720b6408389fa855f007c06e83b10f065d1a091c133003e009406e82a52a8a57240f781c70392132c04a83c11b2a1554bbc40e3804a007c09980dd054a048c01284f103de043407185288247572401284f10266007c06e82a509ea048c0a781ef0202041c3de87af0f82506c83e836a82470a94265852d02461be20c8c3cd078904ce1a484bd004a064409983430e3e2df415785031b02343a157c01f2b9204cc1a180250e3e13c40d6819116fa053c0f782af020e35c440d89d6855f05ac01283cd0f6a3e5c7c282af1eb904ce1a1813309ba001c632837c89bb04ccae481910b8201f40a7802503de007c26e87e50e0e1bfc4ac9637103d1c1e00f81332b9213740c8816b0b821f940a78025079a252418a881e826757240c885c1029e00940f7801f09ea13c45be93b713fe15040d68707020e35c408481328e0f05ac03e83cd28c2252418a84a32bb62f122e0c07d00e20194012801f2dce1bcc3d8831d0f12295c3d64191ab9201f40a7802503de007c0c883bd078e0d0c38f871907a65de427a877d035a2864a8c81830b660f320c8c025032213b64b483c6832306441e344dd8bca1bcc1fcc71d0e2e258a163d2f7058e2c1caa4417b8f621e9c51f415b8ae205a2099c81b1f1500960128133003e056c03e817b0e51056e1fc81ef004a24340ad443b83fa07fc0c1816a87f307bc012843a85a74e0c60e4025804a030c1698a7100490b4e1fc8077004a01c400f807d02f6118479281fd0b82420416989a087f3009406195c885c71ae41fc88e085ab357460941099d520de43da402583de0094924810883371d0cb334109a94e0422025c1d700960b8a012c133003e01f40bd93b7004a066c0a784e3026607bc235845f0ac611b4a3082a91ae2007c3f294f513a5066e00f807d02f60094271814f2e16066a0bdc5e302f5066e0cd834905a90b6603b807103de0d7c3e883cd020d0b56012814f02664edc16c856f078e0b541e042d980fa0b4c4d542d589c601dc03881ef06be23243e8419b804a01dc16c833b0ade07fc0f783c103360b546c487c285b30d2403e8071029e54e437f822703fe009403b813303de4edc4ef81d7129e03fc6c489d10ade07fc1e383c10d720b6476a437d9a0e32bc4f18d38862b01f49d9918f01c21bfc2da897c84bf097c4914025882204cc277834300fa0cb40a78349004a05acb18807103de007c0bd93b713fe23bc18a83fb0ff60df21fdc0ff0166164c1af855502fd0df60d68ea917c6273c4a48f90862b07bc26e90711b290096b18813309de01c40f780250b66179c2f193b713be27fcb3383c707820c541afc0ff01161202012c13309de01f400f817b13fe0d7cb338ca3125e19b432b87070cd20ef40128b9686bf04cc00f807d02f6277c2779631078e0f040628315919201f40389259044e06b418a95d909590c560f7801f021a038c0b0881a826713a40998315018605a218ac01f0bd204cc0ac807d02f612f40f78157028204f40e681c500ee265427484e70de61bb48b3972b2ab214ec18a816b07d20de448e894901660d7c23095ed0fca25047c883a315b255bc19a8b8886bf05ac4ab87fb209e1d9c40d4315a2ce01dc6388217838a0f1c1e0837d03fa09b448e417bac1a1e92099c4e902662fa409986f3065a13a436e81ef00e201dc03e80c3097a0c5479188ff06be268c4da89af06924d8c4d441338de613a40f783490dda0d0cb18817b029e04cc10b816b17fe13b407f80c507f61fec3b344ed89da118408095ed0fca0fec3b38ad911751d9e6bc8ec91646276a276c7fb0ece13b42578a1089db007c6328b2301c613b23b3d04f05f63b72276c98313e1085e0bd8071029e0d2c274963109ce0d0c376871d0e3e0d24379832d0dba07bc00f80f1078e0f0410b83d3119213b460b94ad03520d846b8894d054a190453489f118161d9c4f58b5494d341b45348e7718123d5a60bc07703de1f441af89aa89db0f049c187fa826705ec03b8071029e) (ReplayFast.packedGroup 6 0x1e243de86871096039c0df84990ad616ec3da47bd8d0e1264211856b0f5e12641a587b59e1a11da3d7c03f069601fa2ddc5bb19e51eb655280a115d51e962c58693163d1e2601f877d849e01fa3b3c88108e23272361c033081a225c41287670d851da601996f103121d9e006812c8eb7009454840c5810a316447a862705260d7c2a380c48eab14040ac42098ba21a4c85a82088e73222403f4725849e01e4ab644fb835613ea383c1ab15ad0c9e0e6832712a104064b8960681ff2a0c08080fe8dfb1f74393439d8c26460c17842cf8e720b3c97843918076323a1c4c1e70dfa055a1c1c38907222f5c5bc838317990e463a88b6b07220e745e446ff80f6188a37ec025001e031c0c946f983ce1aac0ab86c5804a003c6884093812614a2355c17129821a941a5802503ce05c41e9834e8d4f0bcc16f46a5804a003c24046a1804a003c0634651810a4f5a321c4990eaa126a30ed72b0441170601a829327d231622b9c6f30ae613ba284d2cb1279052e04d82a88257188400f812b0caa052c35286a1001e25d46e744819a22400220ec01f001e3b0c264414b82561a84352801f001e19541c98dcf0be2056438f846b09dd04ae33286a70c42349435281c10ca234bc350801f0c2a052c0958531125a162c22c8d328257522c095414b9a4a4f8c0e9849f10b610740a5858b1a65052e22c89ee825717ec33281590e321a9c35286a10256052c237850908aa17c44ce8b4c825717ec095414b8bf61a8400f800f0cca056438c87ff0d4a16f424082790c86052c62d8b2d168e2cdc12c8cf6829716f4350801f001e1c6438f86a70d4a177c2f8861d029607342e0884a8c871a8435285fb0cca056438f86a7169a117428485f10b83116427545098a06316c596448187ae120407485f10a110be686c82f910de224a17bc24715b906360c6812e841b176c01782f7047608321fcc5e507f116fe01296288b6709242d8c0570b5f00fc03f459780ae01fa06cc7090e4900c606c803087273c343d240ab810642644058905192e02ac1c98cfe85fb00fc450825b1252161a05dc2fd0175164e9108972877719b41dd97648663012411a8330858f0b1c3c8458599de15a2295c7870a561cfc39e8ebc8ad326340d24555896250b2296c8dd081914ae43a878686bf00d49f7835e8a534cc43aa848c8a1f4f5495d8cfe80c3073403044fb851e260c56b431184b20c42276c5e70bca137623284f489a716bc2d5947c89971a4c63644bd835a4e0c99644b9803e003c4c94481a62e54da221c1f126d110ee067908687f712c4b09425da10228cc12e82da87d30b6c16e8021128d0996314826487ab16147a343cd8c8611d21d5d4bb09a50a6e14d945c874f1f54094865709710e16152971904da0f021c0ca07244e0f12009c019002601fe012807e86fb0094066436f8aa2135477585970f6253521afc03504150cc601790fe862b2e4454a84ab171d0bce00a801b00fd03be02980ee85b3108428742af8ab62142101cf69047e3822093c1c7024d07d6210874683df37d411f8e4a833715d43c7419198222c546198a4b187505be3498b9082b713bc22f84f0821b2f549078bec820f281cb1686fc82031d6c27d8fe281ff3f6c3ac8fdc81fb15841b7848c81c3174c2e58fe0818b175c9188c58818703f459e40c18d5a10aa05ec38503360e5c1c040b38e861e22058c095040618ec35540af8d8a441a04cc5dd20c901f622e951f109501de3c38b590f1d01c619a833116f501a604a836d128e2a32012c069004a026403e8077003e01c4057810d083501c6034815b004b026403b807100d2009400f80b101820374aa28f24816302640a78069004a02c404d80ff016605ac040816e8167026c52e40b180d229c41a480690132053c080807103de01dc2d880250ad215cc37984f481335724061806983de026403483d50282022c059807702820d0c53181e880d3026404d802503de01a40b580b300e201dc07f80c501c202c405e891d02ae1c7c4b584f081c3038403481070165038605980c500d205ac04c809b004a1c7c04081f509e1031604c80c5016601a4070810787d2041a070c099016603fc038806902d607bc0a780e1011e12040628315220103860128069003e038406e82a281c302cc034816b0132026c01280e1010207d4a1f40e18166026403e802501c2053c038806902d6026c0f780812b1a0d7c40f9591253206420fac14f01fe01c40f78c8d07f5066eab08b0481c7038ca858ad682473e14087927c81670264034816b03de02cc0aa40bf9d263e143898f5c816702cc05f891c82132ca459640fd965a0e8456840e3872a0e84582406981c659a401280fd09da01a2083c09903de055c0e2813d087602cc6ca406981c6026401281ef078e0ef41e9806901fe041c85482ae820f038c0f7811a80d3038c04c915d087625e2018c031270a01a2071c01f004a038c06e809903de041c1e8810901fe25a409185928213026407192492949041e00f802501c6037427640fd818a0262071c099018a0d241e3856f078e0ef4a3c819a813307bc07180fd020e05ac07181ef24ce01dc08480990f8607a404a82a08133038c083938d01c607bc39b926700fa07d4084828100ee041c0b580e3004a07bc00f8157027a247404c826d06fa0b6c379894905e617b204cc1ef02ae)))) (q (q (ReplayFast.packedGroup 6 0x57dc33c95e902a205140c0953d08c60a7c23695d90b2a57c40bac6b128d627aa0a2c0071c2e0094afb86792bd205440a2953d08c60a7c23695d90b2a57c435887a513d5051600382311c2e0094afb803f02a2065c2c3404b800e08c470b802502ea05f402582132bad012e025818902fa173470b8175007e18440a28025031a0b0c8df84330eb20604af8829d0d6d0636025818902fa05d4308814508de57c43ac86e3124642240c6846d13d505f60ba814504fe576c0be8fdf269a11a498b95d92d92181a13fc0071c2e05d4118802504270a6417e417d8c2200e40258189028a0a4487c883f107a242c482834682eb001caee8e172bee012c07d817502fa084c2ff971c842718440258189028a084c7ef95cb1ed1084e01995f1046e0a4c50a4189943e3f820bec0072bba385cafb80fb0c220544aed818902fa0aa43f28ad7193a470c880417d842605140be4213abba1844aed8189028a012c1618b83086505f61188e17004a11844cc84552bb20f74b09860682eb012c1188e172bee05d41a181ac82eb001c0a8802502ea0db4292899e82eb009417987ac828b012c4b082370209035e02085be8097001c15082bb2bb608c470b80252bee03ec308814f02a259b41a48a0f07ae09fc14086ab0096071c0a287d101ae3c0477680390ba2456410741458d9e1a9a06bc7d1230e0f4c10983668097001cafb8e17004a03ec1508a0f04fe1aacb3687170e3a0aecaed814f02a2003c2fc804b01620dcc0ba817d01ae1bc40a240d7800e18443e895f7069259b438e95e9004a003c1e986f50dda556c28884e106ce084c06b4367aa7e2e8a06bcef51dda035c77d42a191ae001c1188e172bee0d24b36871d0576576c01282c51112170c0e386f305e61ebc2b382df12920a8426842bb800e385cafb80fb029e054438e8717141e0aec1eb8a190a520b1215dc0071c2e57dc50782bb0bf20d9c42a88d705890aee0038e172bee009407d8a0f001e0aec077973b11721d3e3438eb28577001c0e380fb0e3a1c5c40d8a0f0692054413382bb0b8622e43b6874f2ea20f0240dc007004a00fc14c88a10a5217e22ffc2311c2e57dc01282f30bfe0d843d6c34305b517feaee81610f5a206c1408e17046217fc02089df0e7117fe0b085fe903708c470b8025154a1844afb814f02a2548c5b78a192e26266405089b708660b0a3d6c02504ce0d9c5b794c10f5918463088ea2829b50640a64643887a1282301c18b0d85142600385df0e361c5430c86631dae258a281d3591e42190a26dc2a32b1a081a1fcc67f26b22c3a104c209255631621cdc1f509c9038e0718b6f179e0e6c57543d7800e180a1e9c3d307ae2f0c1cf8bc687af0e941cb8bf087a72bdc572839915f50e4600380dd07f10dd60128aba86b736a478342a184ce0dd40e38508852b01d403d87f6839f175c2e88fde81f3034407c41c9805e08d451241c1803a112c25041a3893e0072040c24b0725001e0d18d0b0102351438f8caf010235146328d0705da00e400395bd1a7102066578039000e176c18080811a7208dc883883f1216070469593ed2776341a0e0c007010234e411b8caf06024f1a040ccaf0602176c04083f709b634ac9f6835b1a0d020604082310726316a0d1c32d039e07040ab4167952e0a920a5c025098502060d1839107a607040e483d71a1e33dc040929127a234fc63b8295119102060b38a97029602020b3c28102ce140c040416787ae0f4ca0c8d211a2a02040b385dd06bd068e12b839103820724040899b0136068c150881a9193068c40dcad70a07206c65743d180ea01ec01443918102026c65785031a2a0f4c1e893ed18ca34ac6a281190bb24364449890b06020e449de95b08a073454683850329e522ee2e7947e829307ec6718681029206c2437cbf50935208e72680f51f8d036e01680da868f1d642e98346903f044c014481b8312343a40bcf6f05ea3a4a15ac67505691ede0758aba8b2f01042cb40158036005403f477d85ea08ec9e2474dae5a433c16f44db908200e4180882283a704ac26d40c58bae0312049c1d301250b1e07682c686e31edc1b8470f8fb21df2030c7b900c112fe1d6881685b31c3c16c417982f212fa2c6c7b70b190e4e01283928b6f08b42db81fb0b561d34113455d83ca00942ae413983c604e240acd6f165d204e2558acc901700fc55646d782d62c0a252c9ed210107fe0ff84a486e31b5c1b847d186fe28c23e1c5fb16991f069da8a1a8f7b0094542455b82e6156c4bd9287087a1edc0bb87bd03ce25ec68881d68f7b06fc9418bf48f6b3b5cb3347898de6599a3bec7412ad51ad635a812b0d65181e5ee8bd91036129c55346038dce09ea2ddd621003e003c3eb87870dde3a0a2b2c8971b7e210c7b58d971c6d14c6a4c86b28a1b07cc28643a78aee0e9a286c56528ba13b4b08450b921e579a1c7cfc91f365dec7bb418f831e205473081891d81096612c838f260510a6286850b0c0610a2216cf6f047a3e4a211c0e70d0e492442543cd981e12ac60840e78d0e126421185fb0c0e15ac073966b1331039e21685bb0b5616d434385310ad61264301884b01ce1df41e680dd13810f3699c83cd0cdd10b634384990842108c2fd842c8efb1a1c24c8423109617ec303877d038e53023bec03f0f5e1df22ddc6870932108c2fd86070f7a) (ReplayFast.packedGroup 6 0xfd2290c31903510ee61868d5f0771001e0038678874f001c1d34517800e17e2288c0070c39143e00386e687ab001c1ea441d800e107225cc00709710bf600382fc8183001c0604069800e01a207ec00701f9141e0038a448a03001c29a44ff800e299a051c007014513f6003864c89c3001c37444db800e258a0bdc00702f5132e0038a588993001c31a448d800e14ca216c0070f15107e0038506881f001c3ca4221800e08821fec00712e90fd6003894c87af001c45c43d3800e25621c8c0070f19017e003805e86f7001c35640fb800e03ea1b8c0070d350db6003866286cf001c312435d800e17ca045c00701150d6e00385f0869f001c2e14347800e1642195c0070b0d0c0e003857685c3001c2b042d7800e1492166c0070a410b0e0038500857b001c27f42bb800e13f2150c00709910a76003848c83af001c0eb42958fc612eca6b4285a66e1354af0427f80b216ba139c54903be4a6c898957282a7054c5c8420d9702028457f41959d2e3a8c6fe81cf2dc1054e0508b1481b3001c0ca407987fa59b48ca8343004a03640a980790e3602be106815880f3036403c91b907063a4c1a183031ede3e4c2168817015d054e0a98282841b001c12482f305c217cc30b843082a701e48dc80d907064654884834306062a2c7b78f971f1a176c35d86e51246249444a887110860cdc10682311c1a0e4c7c2803d227d036603c91b92cda0d0c01286f909a203640a9827f050609241958393151609cc99c87e50bd90a0e1a1872884ff0d0c0ac4153a32a0b5c03c966d0686009400786f502a617f413f85c71a4e18dc953832b22b9054e1a1815302b109fe00385fd123213f20a9d66d00ae036403c91b90df213441a18025001e459c7b7842d02a63e14274804101121fdc35b837a82a75cbc74940d9a32a0b5cb368343004a003c06c860106b618b42f285c681b30d0c06c916700f246e437c84d102a6160c3ee866f0bce17945458f85085a49f20a9d19505ae01e4b3683430b6a16b4317863306f6071c4c3915d004a003c14a924481b3465416b80792cda0d0c012800f0bfa177c2e38753254e45740e38987065501e66388261000e31c403c81412cda46541a18709004a003c3c0850701b20d6cad482d7049246241de407998e20d0c38480790df24e041e34079800e0504b3691950686009400783bf077a1f542ba81e704fe071c02d80790f661cf43b688750e7e17cc75e82f302a501e600387d50e12003c2c18079057a1ed4341868d034909fe00387d5151a0dc492640d9868603643698261878e08de37c83be815f0cdc01c80ae842707ccbaa418d85223f7a0c4c0070ea905f63d888da82eb1cac30f88f682df001c0f3841e828b1524130411586961caa044c7e513061c1a025c0070096003408a95970c2208c470b95f702a2009404482c317ca4c347f089cd05f61b3caed94ad028a0d3c1524145800e1844006804b022a565c04482c30462385c98682fb2bb627345f28fe11fbe3cfc01282f305fa509c20795dc8113001c006804b022a565c79f8f010c2208c470b95f702a2009402085bf0b0e05bc04495d908be118c22589eb09f657747dc875f12c22adc4e640899f5a009425186b101120c540a28fb882df08c470b8041001a16fc7d6811500963cfc78082a508ae118c7dc80892bb10516229968e822b012c0068f3f1e0208c470b81151f4601042df84611f5a576404484551f7104561188e17004a04540a289eb02de001c14f82fc82df1774308800d0072103444b881100963cfcaee9603243229520a2c0071c2e08c401295f7080a04541798611001a012c00784710f0a580c5f2930d1fc227342f283910b1a1b3c67188b8822b1844006804b2bb6569417d930c801b051408a861100960034aee82c3174206344f582850c050516025800d2bba063414281151c2e57dc03295e90c22012c00695dd05862e840a28033081a225c4218811104a2234857818d0d861da40c095d702de24ac0c4416f8f0a0e443478c710c1e0b342d1834d22d50516019840d1122241444988d1112e204444690af031a020c84095f10c06098c63f80a701a23c2c28c41158c220034aee8033009606341188e17004a04544f5818b028a4204af885cb051a143c9ea834d05e61d5c4068189218e509c4e4812e828b0034aee8611022a27ac0c58e17008208c42df804b031a020c01984612bb21154142823727aa3bd4a238ef6822b11ac22f800d00960a94af890812bb21ac40b7400d8096063400695db0506003408a8ba10586184401d840d112e210c52f95da822b11bc0038e17007e08c42df80252bee19e402582a3267211b422b846326fa2204aec849b09b5003670b95f72bd20544006846f2be2118c23695d90b2a05d2006c0071c2e0094afb8679007e18440a7800f05862e84006818114b21fcc029881e801b001c5d08e172bee57a416186110076103444889051126234444690af07ea05141bf80250cf2012c0c6933905020a7caf8862916b633fc0be860d135a1fcc28b9415001a045408b86fb0dbe1cc413286c710f60d720c6c2371dcd05f60038e17004a57dc33c9339053e57c41408ba12bd20b0c308803b081a224c46890e30996576428c84670a9227aa0a2c0071c2e0094afb86790c2205141618ba10866060499c8281261905160038e17004a)) (q (ReplayFast.packedGroup 6 0x4d2002c5e1069e171a000cd31000a34ec247871f00020562005c8351dd10006000800b000a20ba005c001010a002c083803b08a20dbc002c00b020e00ec002436f9b72161c2348dee80030004042803f0016041c2df823104965cbc6864001800234720dac1f1271d041e68b800b010a118c042846d0f3215fc2378457020e1b6c360944f213e5a92005c085036a002a142d69f2d8d06d62be8579036900162e7857d0af200120dad3fd078500169fe840c800300041428cd1000a15f42bc8ff927f1001600280011bc64fe43f581b4850b001400082850a5a378a142c0050afe15f42bc85150b22170a002c001000a215c6c8836f27f100060028085099e00046c68285114e226c2f98ce50aaa16cc6314001810a133c22884cd00021fac4468417113a22a42bf857b2d6a167c21a4417a90e36ea000c085099e11442bf857b0afa15842f98419082e0024000859d081a223444c843718d216cc67444cf899a001442b85990db617542e144cd800a02142bf857b0afa11a422e88570d8213342cf859d086a42b420b44cd8afe15ec2be96b50bf210640048436876b36a42f085130b8d0dbe44e88a9050b021423484510a96364a0dac88d078505ee2d8804a800b0014083c48f010a118c2e64005810a041c00284630b31001608380051b19041e2be8579020e230c4678514820f0014b528085001732fc2318864800b15fc2bd857d020e133c26680050015041e2bf857d1186231c44d8893082e10642ce8c7c8017002c2d09775083102160428859089a041c0bd8285020e2164258857f0afa307a0bdc8590be2041a042cc7902f65aac44c888d078602120bdc17b010a31e42bd85791b6a33040c5854d11be224c1e1417b8ac6041e2bd85791862155c083801f0d1e0dbc42c808518f215fc2bd857d0af212cc58d8ac701422e54332855f02f6102c5b9888d0b4e23042668cc9031637620bdc10710b212cc306410790b20214202848f076a0a042ec9229087a12d423d800f0bca05ec08393110a6e071ca3286cd1ade12842ff84d505021e740da857d0af2301c6248ac9188e0b1c9808bc08bff17943ba865706f6171a2ecc3b506de31e42bf8579163602840128ac6876b0094638836f010a10146b687a10afe15e41da8b95173e2e2454c9229087a2c0423d86412c85157e2af8c78876b21641da843d0985157e66a818b1bd50ed61b78085080a123c36e879d0f2e15e423d92270c8219b459083b50abe314460c89390ec1157e6b687a124aa123c36e8d6d0f421e743cb857918361d8488e8936876b35b43d0857914fe2c7cb218b0886df216463c8085006e123c0c0836f096a12cc007855f0bca113c23283b502e6041c14085d91a450ed6247855f10b211940d5878106fe19041b784b3096a1b746b687a10f3a15ec3cb857918962b2c62696430ec2305449b83b51222347c5cd455f8ae20dbc04284050af615e423d843d18610dbe1b7857b0af215fc6218859089a4a121b7c57b0af215fc62181731666157c45e428586de1ea4142408598f2345c0428865091e15ec2bc84e909ce1e64b548696810b123c22f844b09ce02142bd85791b6a3304b548dac810b5aac45588c719620214b528dd8850b1e9c14245f18afe15ec2588c208bb35aac86193f28b9b139c34b45918b3a5b5c466458d8b9e1032296c5912909144e31782ba891f14b424785130b1a329c42c8d4708be112c65096a119151636296846310b115562be85791ff215822a5c8bf1b0914b62aa8859091e144c6a3852d190a364c6c796a108a23612296c54b0aaa2164289852d1bd600f42c385cc8a5b16342898d47007a14b46f2458d9a8e00f42c6454b8aaa00f42a545cd88a236d2296c5d90a59152e6a385d9091e144c6538ca10a5b14b42a545c38afe15f42bc8515119a23443f588930b99161ea2888be8aab2164247846718f1123e42c8d470bfe174c247803723ce10342e1889311be152c2aa8dad089a37622aac48f1a8e17fc2e985c30aaa161c2268cc08b0f00dc2e9840d1126237c2a588971086223485790eb14060bbc6bd8d5b22121d8c1a68c971a0515566a385ff091e00dc2e9840d112e210c6cb448f8bfe351c301848f0896117c6da8cc10a96161c6cb448f8c06351c2ff8d850be2180c6c285ff0136144c6a3857f0afa18046c787570a96237c4838c5519f6123c2aa870f087a1354620448f891e10f4306c4d51665123e04b863d0a2615ec2be8579091e3114626919f2641180630186008be3362c46285f08c07351c2ff8d1708be15fc65288ab11be34d2300c44d1b0917ce2bf857d29990216042857f0af65a8c2f945ff8a2635022f8c44d1b1d159e14990f48a2717c468b85131a8e17642e1856718f117e62bf857d114e226444d888d0b9b31f420c45138be217342b38d471916144c6c2458d8afa15e42c645f38af615e4b5345f18b9a159c23087930d8217c423587988be315ec2bc96ab1156237cb5388648b9b113c42c45c3ad562294a3f45138afa15e42ec8037081a2234449889911a25aac2898db08b2343bc9fc458da7fa44fa2c3c84311c515de3ef80268acf11a442c45618afe15f4b4e453592e6546c68943e783c258f20a6c791029905be012800f00f601d40b741db83b60f9a299cebd22cd14a60a188208443197432982208a4b2354949405f80be) (q (ReplayFast.packedGroup 6 0xf1c2308f85080e3e4a042c7dd238e0214340801f001e08840e881d30cbe259c1558669069e3acc28f86ab055e48ba0e8c7dd0caa471a0c7c39f1c2501f6748846100fa3e0c22f84e708c6112c4818039031e398c8129033206e0464287418f88c638e403e8f8309ce3de4230807d1f06117c273846308963a444818445006604640c78f7d03a23dd20c7ce9105da06040c7818b1fde0cbc6388426888b3a4401985d7041e21042fa853f088901f636e846308c2240c225846308c23e0c748807d1cc64094019845f206e062c24b93f280fb117c7c185d308c63a4471c8f7d1eea00cc0c5875700f9143e0c581d08a17165c025421d804a003a0c4c025152905f63ee861b0c2a06245bf817d0c760872110c221113d107e1ea85df2a32107a02fc1a92a72017a279c0bb27b6024a275c5fb0606190c42842798cc2257c37b85ba823706ec08d419f804a003c3a385fb033d030e3ec91f2812b18cc13c8743012a11944774095818602543c0872881871f5404a863304f21d0c0fe83a6812b0d2c012863304f21d0c9a58095004200649a681fd0c9613b406187810ef6259c0c4812b2a31030e2768743001a0de450080c30256546416140c380962cc40618e3a899f00e418083f7281620fc2d2890b1b45131e0cb894307ad123ead0884088770f1c27d42cd9416089a137c025189d01ce11a8e18800b01cc002843a80e7123c002c467003e0014310807308c613d2039c00f0e3e056401f891304b6106c4454005810a1f7400f800f019613cc26686a300e6001427e87150fba131c166808509d501ce26686a30c4202e406480cb08a212cc23384630fba007c26789130e7203bc63880730e4e217428b4073810a1f7400f800f0c3613cc03982811d861c64381826f0532252454585ec899f0214267850b0e320562285c7dd003e003c30d84f300e60a743ff92a909d727a415144cf8c4202143ee801f001e186c2798073099e1ffc39384eb05462dfc19e83c089d7007c00787dd053a09ac6e786d509d5133e30d801f001e3b0c1358702899b10ec247c0850fba277c357443b803e003c04284f30fba1abc33d8eb2886f00fcb14421d843a09f221ac053094109c605c8270885302ec213c3c10d720f1a20ecfe3050e3d0a017c02f1bfd10669d0898087a7007c00783bf02fa4fea1d9c039076507460e8880727e50ece1fb8841211220e44608301278243342a390d286bf1ae41b34333811e4ce2197c7830eda1e043c44311887e29d2186c93b14f90bae0638156801b1bcc00642a19d4a0a44749422da32646440b7c88102dd087e7b582ed1d490006000918a837300040dc4219800220c20d3c0011235065e3bb876d053902b601e80391d29024e43b87d105d50036b138575043219840cb8025015a28e410c81a725220034118937d0302087c22a846f09061184049421f815a08640d3821f2212148a10fd5b9001a08c40c08b9884330094007800d032e06720d3d2c107664d340d540ad8776069c2ba8197001a009400780ad0339069e0f3857502e20ecc0d340ad801a08b410c88b5043e02b210cc19704310a0e0f381a51dca071c0b7915c84331ee49c040ad815a079c2ba8197001a42840e381cd2312069c03d877b0ada0dc44588218845b079c2ba8633121e15a48bb40ad83ce15d40cb800d004a003c0a092fb015a4bf438687110a1e467c116865928c908b63a19480833b1f5429541559dca079c0aa81a5038e05ba0cdce9b0f3e3e6a0cbc34b0019024e1868fc91c863ecc2ed835e80e3066c03c807116560cbc593407d8ca242da006c7d50542003403e877b0ee20c0cad3800d00fa1dc4329841c801b1f54141800c811b058418c8a38801b00343dc96e6801b003403e83b307760094007915526fa0dc4199808d045a1dcc3a0873f032e012c04982c102c22cec5a08b39167e487459a40938f62256c04982c4832f003403e83b30776065c84081e70b09065e1dd807d076600340b0802526fa06740cb8cef07a647d45138b10845b4df401283bb00fa0ecc006800f066602342ba8786811b0dc43208771083e0584046804b116a2d045438b4316720c4459a408d811a18141168afd12a50cce357841f0ca61974334400d801a058403e83b3221215ca006c3bb00fa45545b6802515264df45ba83b3001e0ccc03c800c86671f54150c07d004a15d40078787143a5dcc27a8081090100363ea837f268e221448887d3164a19043b882a116ee12ac9d88a610d322d745b8860b001a282403183f485431f54329865d055619a404682a10095066e5b68b25066601e45b4407d80fa0eec05d8b6e80fb0eec0cd81e700fa271c14791c30c66143c13e407d8776066c05d8025001e4df42ba866108de031c234876700fa193c513850b0fe9105e3308aba841b25fc4578f1d18262ad494d802311d206cc96e40cf89a2007c3fd820d18722b045898c0f171e02843e6925f019e034c8438c22841b1fec268801f041a15245c98ac5182602843e9925f019e034c8438c26841b13443fd8ad7160a2c5c3e5855d12ee221c40c84170a820f1c03c8aeb003e29f425e8af92da24c641064417803e29f4969925f08762c321b7cc3915822c4c6078b8f0f9a27140d987e8820f10a42134085825602142348690810b1f7404285e5003e1c7c234800f15a50216234812b13be) (ReplayFast.packedGroup 6 0x2e3c0a28b8686b71f34b6a8ec6869f213c075804b13f10d163d583ee82c7058c992432785da37f2173c08d02090b86a5895d3093d06360c68f92821b009408682e72c250436086801d05c20c9c02f846308be0222193c4a30d622aea086c10d05cf118c22f82e6821b05ac0868327068a1044020845708da35bc1ee84ef09be135c5fa84e4868b0434193816b008211b422b83dd0932255c27784d901ce4fda193c10d008205ac27385e908ae0f7409380e727ee458c3dc816b028e255a086c41102190c8e545848285ff009418a410d821a114c173c2e10111043602082e102d611e41ee96130a8213a403f87e505520b9c39490770d620cb44ef89d5062a0d1417f810c85cf010417343059382370442584e52a1235ba170c46b08c25a3c235846f08c23e3c02f81ab13063e442c58b1285a3118402f412794ea126c36686cf024d097e2368c9c84370d2c06b419b86960bca0c9c059086904d60ac816b032600fc20d4103804a01e434e955881b305dc86a405f833604d406c81031f92086c5238a231eee1c7412f8c9300960c640a8805e84bf040c7e4811109ce3efc06c8fc50ba204d47e0825f1c22035c7d4916d11fa31ea12fc19b0436288c7bb80d91f8a174474d8039026a46147d49139073a3be210dce9b02063f2408884e71f7e046406c8fc50ba24f140818fc9022213a47e184e71f7e066c367813501b23f0456d8c930096035c18c8c6f00ae2c746448fa9059a12f401085b509f211245f3851d1f65066e7b18e9b05da045c09a811102063f247e084e71f7e066c06b8fa910c635a4a3b419b81b23f1474d8c93279d04d60818fc902223a6c2738fbf023208c406c8fc50ba21f241a58f7681b3040c7e481110bd23a6c12f8f77033608c410d8e1100820074012824909ce288c0078ef91f7e036408c86cf278a35bc2eb82e10269086e10d8fbf02063f242738110843701940cd825f1eee288ca8a8e9b0c4208c40818fc902321df41f985d7050214247e3419b82220e4c12f81588263092411041119d363e6c01d82d11eee288c088819b02063f242f0821b218e04c408b8f6328763efc0d6811f20a90b460cd825f82061c7c7e4421b907e376c11882210a5d066e7cd8e9b03361c4c7b1419b84363e6c74d803b1f8a163444788fb0222040c7e486cf060a091400a8c6e82233a6c7cd803b02063f24708819b1f8a4c8c2e784151926086c44b883328221c4c52393a1100a060477c8f63065e0a040888319078a0d84528419b9c223e6c0818fc90e3e3ddc5118ebe82073a6c18085db02063e6c12f819b05a20c8c89542d18336097c0818f9b0bb63a6c18082d100960c8e10a91cb1ec61cb47df42d1833608c412f81031f36176c74d83010dba28841e18215239646744468f631f7e044c3f583230db23be41688fa9220a13dcab342d18502009421b825b07724b320cdc1030335097e08186dd071e3a6c7bb81031f360c0475f8e11043614bc4fe83c3112e210c495811f850201e2081c5db1d360c0401c86dd023e0b440408fc51ac2040c7df872d1ec6045c12f940e85a3047c2ed8e9b060200e436e8f770e520e4c35f8d6104925bdc168411f82b21b7408f8e9b0bb60c0401c8d611f7e1cb47b1811704be4eea182c6131df1018e031829685cf26fc09a42e188aa3f1a088c1111c21086e56d821b1d350b46b888fbe84373ddcb978f9a82231fbc7d440d99ec60c141738117046200e46678fc901b2139c7df969b228a50ea06cc30505ce045c7cd8ddb10722104422811121120b442d288350435025606c844f0f22025423487810efe13ea06cc781001a1dd43b586670cae11fc0078503055e1bbc2e380d913ca29d418181c708aa11748bc95911f0a3e1c71d8f931de227d445d42af8f024a62155c7a3093d09ae0a0948e8447012c3db8c928443015c0c38035248107e60f9938e83a7079c9c741c38bee13aa044c2a90111014602881f91dd105f60408e4b038600941ff804b1c4205f49e78e36838708c471f8e47038605f62308e4d08be112c0be41c3848a38a411880811c9638dc71084cf1c9e139c0e18e4482fb02047258e211c8e38fc7208e4902fa133c71d8e4f09ce1b3c04394ad1c8a14e4a4641078926041a0e8c29d06ca0d720bec03905220beca1a415ba66a5be40d640e588ae010c23185e30fce02bc2b5884b0f86003c07241358932212c3e180e5828e2fd2057c7e7093102161a680ad146626c44d3907f0aca103201ac681003e003c3ee80850c42185430d803511ee04d438485830ffe18ec8fb910f015e0c9a01acc71010a185430d801f001e1a041618eaf0e321ffc38f848d025643ec00287dd01ca12e41c187e51c763e5c0ad80351316095c7ae910f05c251b20adc7e51c763e5c7978035131603f47ae40e5810a007c00786810e321ffc246812b21f60014ba480850d020b0c09590fb000a007c007817d0446056c31d91f7038e06fc0728d7282b7021400f800f0d021c7c09590fb0fba373c1ad815a82fb021434082c3132e185431087dd003e003c5bf863b1b9e40041c983fc826b021430d86150c421a0400f800f16fe13f4bb982ab04d605f44fe89c10589021600f800f0fba471c042865503a5021604287dd238e007c007865f081e19544b340858fba007c00791c70bd602143408221026a1a3c638893509a2))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc0a880250b621174234847107ba1654025885b00bd01be2ef95a902561d945028a732b4e03747a38c710e0a03a4161923f001a1dc43a1876f00be56447c8806f1f1e11742c584a5171d0896254912483f719840fd420d89a2033c1b795d1041a357458241fb83f6089463886a509a20f1c13b42258d4a0d2c638832d004a2b445a48b551662292c5a78295095a216c924908683f71a9463883c7018d061e2348465030d07d62b88187834a2614a81410f844e016c17040e9830e03a42278469004a043c0888343136607d4025410f830e009454b84ed01d231c40fd83d514e61c6420f800d01c6043a0fdc187152e03a4227804b136601e40fac3e10985061e07484690572196c33581f5030e012c08895a9004a26cc207418781d20ae432d866b03ea07ec0c386692e561cac3ef802513821e8a0fac765044a012a074c46501d258c415f40e981d20ae43368b53089e11942518c710c8212c425a81f5054e1d94ad4840f8f8a1e8a153c72922ce1b745a48a8916a22d540f0926d15a248f45a78543054d07d625a800f096203a415c866b0cb6113c234846502220bcc8b3972b0236270429e82ab03ea33b215cc46908ca31c42768159022200948b3972b001e04a4a2e8169087503a654b84ed065a2d4c2518c710c822d240748b4b0ce657549298ad1001a153a074cb53089e128c32084b116a207949028675166e1e448fa931701d2108415c40af8eca02ba112d4b1108e4bdc11290ce858335bc3d189e4857f00940c1406b8fc201aa14dc025090505e638f85e10c420afc38a871b06da136c28d82c1004a003c75e86cb0d92103c8cc800f0c420a6c30c83c102f2249c1e8440f801e0a7c310829b0c32079c37f8169148232aa203c48300bd0b0638d86190e2a0db40b5871f0bc223da05ac1e7016a04d215fc6210cda1e040b5850882172e1498b82c1057e130c3d5810a877f0efc777440188ae118c24c43ff893e114425043719bfa0bb4704401980320dc21fec32d02d10fe61fc89c124ad0fe6342896f0d123aca1f7c3a92371008e2a4802287bf44c40ee854518e50d7637c8a6a868b16b42de863114e9006616d80190a010bf631094b105f9081e15483451265031e00f800f025605fcbb180c70fae42fc103805f0d461232063d763018e04ac0bf8ad7065a007c1ae805f2c36081c33f82c286bb31c4251835c87a7007c00787190ffd001e003933886bf081c02f40c7803e003c1af80c7138d0d7e800835f26fa04ac04887dd000a42f4303805e82ff1f94ac6828102fe00d4a38417f82fe56321dfcf7314563dc21dec7450e9214ca18bc4312ef9090623f94548473090411c831687234a8446a923886e7155cb6942eb804a079c00782ea86d71be400683be86cf1e441bb84a08403216c3038201040d0d7e38f80ba86272d7c5b3838716c108be1cb839515ad056e117815a82c70e2c0b142718cb609c207cc4ab01f10bf631083f885af0c4c075428b8de6245a017c03d005d01a60e380688033007c00c425d85020972055c28b015508be01a822e8367009417e4069837601a20d7c1fd0a0d05de00784a3157610f497f81770b56104423984750cd606bc3d992870a6e222c97941af887a5b2cb1c81c7117905de21e817710d635bc1ef8ad508263abc2398475019258b2011c023253606cc0d788e8854f1ccc200428981d6012a133c08f2a7908861df800d077902de05b841a8307130c0c141d99fc63e9c72786d106ad060e55d805e82ff18dc31d82c282b7188412a411dac2604462518091004a01941c982f3086204443e387a70f561f7c3ea87e10e361c84261811b023a13d427895672956150423284c50e6e076451c822103060dfc268894902fe056c1bc422195462f545e88bd710262f4a0c1d21121062fbc578852517d505fe1bf894904ce0a9a08ec11b138205a41c8844d2d8e1282088d1f1012210c4012825b05e60e4c2618111023a0d0c38c8349029e0544ab3972309ea0b7c70f94ab08ca15c402c84930922145c161836b02fe0dcc1448328823b25bc39389c12e7a0fbc2504111812200942618a0505e60e4c37a871f2a3258340cf89c10942113421e8cec81230094310811106920d0c095825b05e60e4c0078035023a19fc33d86a301de024428b411d8e3e1c6430d86150fba0b0c246894b023a4aa484082a507a60e0c4c84111804a1884110807913fa044408d89c104b60bcc1c9800f18e20b5c095861b0c2a1f7408e8183220213f404c80850651060e1e9800d03050b5e30d86150fba19ec47b42218256009430d86150fba003c15282210c6e23da110c12b054a186c31082212cda009414082f3072618543ee84fd06be0ca2088c12b0552044401286210236270412d82f300f227f43ee8035220254d4b92852705bd0446012862104b604d408d812b05e60e4c30d86150fba0a24153807905ae42fc10381110d461b5c1b3809316dd0b5e03c89fd221e18848dc861b0c2a1f7401280652c2612dc25186a30dae0d9c049807115262db4ac582d687e71c1430a860887df112c22684f4878b10fc25041298faa04a414e43b993be1a0c3a7407780ee0f1a1cec4d1078e04320cdc02503350b5e0f083db110e206489288e5174d0aee3768d6f05750066340867f29bd004600c80111252009445082d6871f294ca72435d9726) (ReplayFast.packedGroup 6 0x2b0c0f1856f18761f2c2a08023186615c458a816518e230440c88c5f0fd20e4404e927906b6484431385d3094e43a445684388047008c2a89630804705dc07881830aae037461d897b02ee30dc0958a430ab648a458a8023180503764bd81770256017c0cb8c110fb61d0490d825f04ba071c2ac817701e225ec261886b087a35bc6a584a109aa03748ae425f80de0a2a12ec17701e248d40c1425b87322f7a0cbc97b02ee065c095c0f102562aea0bbc025158504ae07884a30aae21ac21e930b02ee4bfc6a5874106f61354095422d819e593415542179e063c143ab8efe83d33f7c7f087571fb1070620281c1048a3e3c205889311a202fc39691391f1a45b47c341c19f26383499188971086159a073c0cf01cd069e0658168819b47047ba40b783c64b5c892400f8502069c06680cf001e093c0d9958c801f0a0400f803f001e02dc35b41a7819a13340679081050201e43ee80cd019e58840d387c0819b0334048408585024204042827c819b007c310825b050200fc0d981350199069e06787bf0c42588439241a38e3e05620cbc025001e0f645618c3703c62f7c0cb8b150df200340f38c0314d630ec90885432eaa30cc5fb896d274e30b20cbcc3703020e5c90885410a9257e461d87410faa1e2490d806f074e195c2884175a62e060a09ec571045904ae90d8814800303440d3800110c20c1c49f4095804a0252067c06f0256033c2518690819f017c232806f0cc211a40b486a923e631c433284d1019e0f1c7c840e78946039cbb084130cda11542358417001e179c09e8a75012a1fc4437413d8946039cbb08413082e115424e866d08de003c2f3806f022a0f7413a40e7ad9204f4b64865b1576115400784a300de05d41ee80e70736270427241758bce11540ba41478036051c21541758cb62aec00784a300de1f1442587ab0d0e23da09ec3150bce1154140962d2a0a128c0378abb2c72212c0df873682432abc5558543155104560378158821f0b7c53b8b0a8163313c3fd8c82814757bc4ef406180aa0d2c0b69631004a028c261844b00c22a3caf7835f094101860128055069605b4b1880a3098604848ca844b07c2118c030804b167a0d2c8ca844b07c24c5c1a48025001e058438b835f032e104c1dc84a104362fcc263871d0e2e0d240b68025001e139c1dc81af053a02c41b4885104a60b4a051c055069604848ca816d2c620094051805f080e060c6278161021e1c7c02540a380aa0d2c090919502da58c40128a0b0305018602a806f024205b4b1880250112118c049840680ab028c0b69631004a112c23184c30242003c0ab8159138205a402a8061008226640e081e91b821bcc0ba811522ce1f841ce81f5042e20da051c0a300820562051c025001e04f42f180a30f6625bcaf782bb003a1b22051c737023605644e080a3034504f612e812102da0094007972b02ae056402a813d00fe255c11888f320da3ffc9e78edc84bb05b4b188025001e284c394916709ce055c08d8d110a761fea0fbc78703521e3a090c16d03ee5d5409087f88383055c0ac872912de050cb6381c082435d5409041f786be0d2c4e0416d88be0eb41618343004a003c0fb81e70df20b6c010801b02da09740d08d7284bb0b0c1d6834303ee1be40f3825f0a0107deb09825d058607dc1d6834b068601bc01282e3125e0b74229846d0d7228cc1a7805e85c7584c12e83ad05860d24037802508da101c274842885870eb416184e905c61f7403781f70d5d0b8e22f82e286bf00940e3924900820caa171c025075a584c20382c31b5623cc22984991096086c92442c383ee13a44ef425d83ee0eb403788a283ef0eb41a5834300de0094390871f0bc6117ca63846d05861f9caf7867b0d0207dc12e835f04db0b8c152826d18c10b0e1d682c307aa117c037961a87ab0eb404085e32492117c1a58025001e10c454789e507d90eb61d6845f07aa05644e0839309c601d4229969f09c90fb6479805e87ab056400e83ad89d21ca21cdc4110e8d0dbe0658154860b009467a42e18782252474940b3876202ca166cfe31fbe133c7524275860a2704972952504ea0e6a0fac3c103e90af6065857105050ae637981298faa04a2153c1770ff507f60dc885f056905d630c87150e361c7c0fe84e102e90a566e882bc8513119cb1841dd83c20774540420fa1ee083a115c661044e007c00787d70d6619ec33e8ed7044e1f5c29842278d46007c0078621000a12340888158832f37440cb4223a5de060a094c96f0e4e5dcc094919e841b12fc1d6806f07d9008e011867683f7065c1e041f780be058430341f5929204320f7c0410bca003c1ee80e7024e3264215406f869601ba0f6c3c703da07d2037c9b300dd061e13b89d8815f08fc751406f815e31c4332806f004a07ec0a8805f0cc20cb40c3820c81bb016406040af80de0b44074805e80df01bc25180250cbe1954057800f0fba2b4c4b3406f815e128c0128abb189e01bc14440af894600942ef812b157602bc037c455152e128c03796c9004a313c55d83150096037423f80eb08b207dc4dd81ee83ef2aec251805706860b320f7cbb303de2e2cac48c830812162c57740dd8096128c22e847101ba088c0fb9007247e1434445962d2e6208aa111c4a3004a088a037ca9709460f540378765247e00942818aba81bb)) (q (ReplayFast.packedGroup 6 0x1094b018485007a103444b8843146900de06782bf08fe01ec04a8465089e064c7ec8e491f6e3e842e78037081a223444c94131e7a13b4a2e419380f602540678465057e279cb1687fb09da033c16081c7049105e603d8ad700f6033c17f8b91012a19045c98189171e0afc0f18549045a47ec33a8b628253039c1684115879a05da04ac07b019e01bc15f856f02521bac3b582e3012901ee067806f057e196c335811500f6096c0bc844f1382067a0bcc179019e01bc02f8a39053501ee08a80cf057e01bc394807b08c211540f7407b80de5cac06782bf00f6064c22c89c11095064e03d805f019e19ac32d823b00de1cac15f930b034e033c336828100de0a9c6488fd9047a3df203dc06f2e56459c08a80cf0cda0afc1408465089e11a40748283032608c403d82d3192109c6345953084b7177c067806f0eca10c415f89c1058108b634580ed04590206638826080eb079c3f6405585723a8a020c4a326b209f2012c2db05ba006c67c401d872601d431080410102178c00e816d0c3231c402a89c1004a079c18f819f0b7a06140a3802904e20e720cfc19f04b65b1ca7f84a0863f186421f844104b609643f8831e830b061411583c484330f3c06882188573299402f421d807204aa012c21d0571007e012801e845b00941164121804a0482058c02501610cce10e839a861b0094186432b804a5912192c025101105d6012817483bb00940ee42a7804a0a9a0f7c02503dd0c8e10e834480d70874035431f843a0f42111c02504450b06012821d05810c5610e83f8825308740944311843a0ef2100c0250401001e0128006824f08740934307843a0c42179c21d07710aee10e82ba84cf009413342ef804a0cca174c21d07690b8e10e85fe833b08740ce42e1804a207216fc0252a7903be01280ee85a7087446c42c7843a202a0ccc02503310b0e10e8bf4855f009434e42ab804a216a14ac21d10290a1e0128a7a850b0094445427d804a121a13cc21d083509d610e88f684bf0094479425d843a3d2212dc21d1d79096610e8eb284930874223423b843a19a211bc025065508ae10e8d6e841f009484a420d804a4ce20fac21d123907ae0128aa083b7009455741b9804a2aaa014c21d0051065e0128a92832300945594185843a171a0c1c025153905de0128ab482d700945624163804a2ac20adc025157d054e0128a9e826f009455e4131804a29e2096c025155104ae143820f039504769dd891f284903ce7b8823b1c1d00ee01d812d218e224ca42914b1fbd0166b9183c6804f093c02c816b292a17ec01385e1237220b438d8295050a1b342e38d6f09c213241b6863f05461d2c1c180f2804f0a1408e96c70a0a1bf401387d50aee009419197732372046c294812b046209246e481ad06f2252417081f51ede5cbc7c2412b80b216bc088805e823b0164012824b0b5e0d0c088811d012206b4754840681e71784098871f021a3dbc7c28ef1102e08cc93e40f181ba008a073c02501cd03664e58b9d060244ca069c56f045609e200fcac5019e007c3ee80d300be584c85f880881a7001425184b30976309c61c80d301b202dc6ae80650a8226ec3fd40d981ba03645aa40d3894603745aa84b3184e12ec61c800512da034c06cc33517c1034e61780d303c20f241f18d5d07ce221c2a088b7250a2c5c0c281b9064a04ec2448bf9085e465410280d881bf3e943ac8fa681bb0d2c0ad409d8d9e009419d955905e626f2011cbdf01e22c5406e809d01e6008c1d28c3b097e0abc18f402381be008c9b980f12bf202747c840f381be008c9b980f12bf22c5404e8c0307163e4206fc023186603c458a816526e630dc0ef80dd004a2b0c0f8816302a60edc1d4812b1876300c07983cb02ee4de443c81b9026e037a0bbc0dd004a2b0c078816302a62f7c1d48c0305920b2c1f88bf682c7008c07893732bf202740b18b9102ee39220b1cbdf26e630dc0128ac3004630cc0788b1506fe2c64415909325a6309441388d310e603740f895f9013a060c61d820d18061cec981825902c6444c9258257177a2fdc164842f0676437c1634183804630cc0788b1506fe4dcc61b8b19225e23a441388d301ba07c40ef809d0f964ddc9b6923909461904217806108e505de0118c3301e22c541bf9373186e026c58c882710e6009456180dd076e0ea461d8c0317be1f2c0ed82ef222504ae0788b1501ba4dcc61b83b7075230ec601882917bd03c64bd80dd03d6344406fc0dd0692055a06ec0df001a4dcc61b8c110fa60094561802318662c540b295f90fd22e4406f80dd013a19b40788bdf01360e5cb209211110e128c43e847d08f205dc08640df804604ac0c8809b01bd04ae6088c3b025608dc9b98c37004630cc2a1837f2422128c0f292790c8202741d780cb17be300c17484788257304412d9373186e008c619854301ba30440f2809d06b6043436e84f481bb03740954177876210bc9258c028257027409589bb01bd04ae011897b013612040c840dfa6e630dc0118c331876150c60881e5013a2c5462f839124f248442178641147503760128ac326e630dc608809d004603740068b152bf22f7c1cb80df242103c606e9373013a008cafc8e4881bb00945619373186e30443e980231866026c0068b152bf205943f494011722300c379866d016502760129373186e) (q (ReplayFast.packedGroup 6 0x3ef40628fdc80170cf41f4400780b600b47ef800b0e3e3f8c7d280071c323a940228e4d21b2225c4128be5060200c405096b2808b016c0168fdf000e3864752800b1f4a1c7c7f1879f046a3c0c5f2828106020264219821503023dac1428296805b002c4dc80071f4a3a9470c91cf112e210c016947b1fc500b6003860b2b9a002c4dc80071f4a3a948e788971086182c02d8e19005a4e848838281043e1b3c0248053063233ac02282af030200ea029cea5000e002c4dc8fa5239e225c40280aa8093002c02d80071c3228cc029946d1e05011608c81170109002e02d8ea5000e386401680911fbe073cae6800b06020bec10f8fe31f2a1b3c2738fcf0e9a461408c8faf013a036c02280491e060c6429091b104e20f5a04ec0051d4a002c1808fe305f63e5419784e91fb606040c58e4d08c6017cb4782a68017001c04895cd1fbe3a9470c802d220e21048448803001502460028ea500b61c7c7f18301136e178c0038e1901223f6c22f8a7308da3c0c4118049046a0d52048c0051d4a016c38f8fe3060226dc2f180071c3229cc781823507ee0ecc9e288411f9e045c8448f6b025e062c72684630086115c02f81ff065502167b581ad1f9d016e0ac800780b602447d28ea5000e3e0409982f504663c0c4fe811f2619001e002805b0462004c0488fa50bba3a9404e871f0692067c5028fe317ca0a040038084813b08c400a804b00ae1c4c5008f6a80b702447d28ea52e5e3e040a880c71fbe49ec17d821f059a4e847ca805b050206cc04e8a330441031e38f879f1fc5024600e8fdf1d4a01fc7c089f71082422417a8039287603347e7407f800a07ba039c3390441016e7528fa507862f2c44782f511f63e0412582451fbe184c7814053809226e434a8fa4806b03bc28b401f88fe0efa00cc1db037204c488581ea800b31c43ee8005020e19ec33e87b9000a1f7412c8722800b006430d80050122007c35180350e3e014c06e976300be0aac06c860680a703741a181b0806b0374bb186a300be0aac33d8681000a033c3cd820102922d5c0d2401f800a024400f81590972031a00fc249044e001404880cf0552007c1e986a50781007e002809102b100663ee81a6800b037400c827f0b62034c04d87dd000a584c1f9805f003e0c9463884cd071a186c00e961304b209d40cf824e803f006406e803f00fe014c0c94019800a00d44ae8c71003e006406e84cd248208ec18d805b09960a1414c90b106320bf402f80d301360c94170830d14962554107401f806a08ec26680cf02fe006411d80dd099a42c418c82fd0636017c38f80d3019e031c103801f12ba0c9200fc0ff08da06644c880df14de4c3200ccc7112ba017c26680d301360374067801f00e60aac5a480e500320dcc5688a4b169d01ce069801f04a208ec266871f019e272c0ae846d0f76085c3ab807282bb08ec266871f1396034c067868f0132057401e840d112e2244402890500320f1c140829901561d5c8e08c7f0f76116c79a424f85c213d42ab824f0619007e6098c390fa6007a128c23b099a067c06984af1c1a033c0bf8f951de2175c198424f9496083a00cc019047509263ee86b4847700143ee8649000a1f7430d8615071a09d20d2c0dd153503362738728801f0bac705800f0b5e0a1414085b100fa012c9d0400f9c1608ec0138e0b00fa092401e81a50d1e003c22880cd1f010696489805304fe052c1ff87b3034a25ba124c1111c1508ee144811080fb01f47b8422d97222e34254818880fb01f402f8e0b045a01f411d423d84620074285423b803a08ec3498691004508ee00e8f7e84730c04748422d80f63e02055ce1905e23c0a041c185137501b63148083005601b42dc87fd100242bc2d480ab059e09920fec6f300f6587a0f7c15100c1073609c858e80bb073402e41c78d420bba0dbc0cf28b9069e06790be820f033c357405d80ba041a0d2c5e10575067e00c800d0e3e079c0c086f900c2067c535870b04420a04194419f8df20d0c0f3850105b6066c924417986ea0b5c025825104dd04264a28f4281634df400c8027001a02c4130854f02123e52058c019019602c49be8019029600340f380610df2009c2b88edb09ea0bcc23d843f09fd03a616581b681634df4137805e803315c41a1817901d2220466181ab0df24df40f380050fba017c00c80b10e3e3aa48b08607032709fc8b840b181d202c20bcc0e90c4202c2074c1e701d2032c0d281790df24df401387dd12620a94aa586ae830b1a8480041798df231c40f38221019606940489160828f04ec11c40e998e20daa058c4cd035502561e78309061607f203dc9b3004d00de2b884ee804f01ec04a80cf13ce58b401b82e901623d1c31982bf23ea01bcbb98c710bbe188c03c9403028e18ac01381588163025403d80cf006e3d1c15f812913ce58b417485df09ba0c1a01bc07b019e02540bc85e5057e01bc01b84a3138202c201bc07b019e02540bc85e5025200dca2e806f00be03a4127807914a105e603787288163033c3379505134900de03d8095019e279cb1680370162052c23284692ca613b40c240b180f60254067806f057e0c8c33785e50e5100de03d8095019e01bc15f8129006e11a422e8285055e11c402f92ff058e09540584037819e05e415f807b012a01bc01b8503064619bc2e485e50b02) (ReplayFast.packedGroup 6 0x2b403a805102b21c7c02e818c80a301d402f80ad00f61f94ac6808f000e0a0410683890e3e01440c6407580f61f94ac6808f050201d40e3820d007e11440f3937d08ce1fb4440816f02e201142df814c80eb458403a807b0fca0a0423180ad02b21c7c00382af017e024caac8ceb067e44540258c7507420e5456740bf8522061a056c07b0fca56340478281015a02fc02182df03ce097205fc07b000e0a4403d80072b3602b40ac80bb05421f941408f85030e02fc0918433052e060414240ad817601ec3f2958d011e0a840038281041a060404080ad025e431c449914b05223e12040c01d0005002e14080ed010203b4075828101de002c4d8807781de003463887d502da01da074c729007b00740ac400b81da03bc00380eb20fe174c840800d0ea20a0401e840d1126242c37086bd01d25074bb380ed01de420400682811466002ca0e40ef804e1e1406140ed80f61f92075c28101d61f9414780270bca5d840db403980723912075cc7105021bcc13040e9852638da06bc0a10c8e008a050c06d26e630e2036c16b004612ac03680a118e2304c1ae9210814305ac0768065004601b484b8b17014231c406b406d81da01b42c4802702d6008c255854101d203bc3fd80f517c212f4075801d0236214c8b394be81eb03bc076806502d6008c255809b01ee424c44280f503e2304c257934681eb03b42a080e90b1203bc3fd803f02ae07140de81f5046e0c4498840ef81d21504175816881d303b4032806d17f2008c3e7816b09560cb41a480ef18262f8437c911726f6301453580e881db01b45fc80ed01ea05640c280ef97c215042c48b170ff625b40778c2e81eb03b42a0806d17f216244dd8b170ff625b46178be101de0562075c47d01d611ea077c13b02d6008c19683491826445c2458883184e21a49149533180903b60b5802309560564196834905a9035e5c980230f9e05ac25581e30b122924609921106fe252406b81cd177d01b61a1806d02b103ae21e804880db5d540dd81410686208458b806d186a59b40b580230956019402b80eb013616bc84b805f0622150499d40eb8b12009c0758141068620848ca807918262c5c1648023054a1ae412b8c0512920d6491240eb8686110a036c02302d61514036921707422f82036c16b004612ac3e7966f11ce21cc0c0858914922e4c0238bbf008a1a2c07691f524ae095c6028c6b1eb1011e25587cf2cde23ac488909311ce21cc89a88f102ca15140f1867501a2086415a915701f2057c89193b1273a011c2f785cb00d9039e067875b09562d92002c00504590396002811481c300140bc4023800a008a051c00501450186002806081bf001412f40dd800a05d206dc00503b90366002810a81af001411140d3800a2d4a067c005172103360028a8e818f001417f40c5800a0402055c00505ed0276002829a81230014539408d800a09ba043c0051409021600288ca80e700141ba4067800a188a031c00515e50176028805e808301bc830804b2742383c1988ef28073010400e80391c95010601c81a31c9500e6002811909d204a400385cb008208f43e48e3900ba017c01c802280bb086c0be40418252001c028804100bd014600280848083056423181290112182c0208045137631c4379871d0e2e0bcc13083c1149e0a72020c41308c6166cbb081ed137607cc1c2825c80071ca42368051008613bc22b846300de0104211800319c2212cb1c84d905850146394806f000e02640f440038e5201bc00384630822010c22b846d09de01040ff816108fe038402886290256072c10e80031202511474c4051800a1ca423184110086115c23684ef008207fc0b0805f00de001c028859505350146002849d00be06ec0df884b06ee3cfc3498c3a80830014231825f00bd002618080088073039c016c693000d009600281611472092c00a8316801300240128a3900de02ec0b08fa70072386c0ec86d12742504401640398012009451c803902c201bc00380150082012c02b8a00808300147d393a12e462ca201cca390176058400480391f4d00960048fa702c202ec51c8025007308c4037800706ae393c02e93a0804b28e40b08009004900b620e82e710910096012800508620d0c0874025810e2ba2004c039003a3a9c0b08a3900de0244016805f0012393c22b846d004a0104782805106821fe202ec06f05021074424836100e50146002801d1c362a3c7d880871fae01441028fd08083001402f8a3902c2091c2fe8063011a5a3c0208228804b001402f801d04620364075825e801302ec0b08e1b01ea002411880d9011a00941a683610211002662c85c1108200244018066805b001400e82f708c6117c22589cb005a393a01ccfe102c228e40378007013241fc727805d0072017a02ec06f013900e651c806f000e02ec7f080991c9e26dc0b080391c3608f462c883b11f631ec24a80d7067e05440a781ad2a7201740eb4039947201bc0038fe10132393c83f8ea7007208fc87a96e3039220e451e8495020a22642d1844b2d1209047de409d800a1a4c1048b910462012c02dc6b900b50266002846300be0216349802280b70c6401240538de607f414f856f19c2014cbb097232492115c231884b0089014e0fe829f2ec215bc670972301ae10040224049800a052a022c005057d00c60258b44805b)))) (q (q (ReplayFast.packedGroup 6 0xc6074872100020584037834302da07da015c349005a178c00e8031049a00aa018c02d0bc60074126859b07d61c6c9b491b900ce01140df83a9038500b6055803c8057021c0354021aec24df4ab483c1078e0d8c1b080b901920084258968e804307cc2ca825d006a08dc12280d88027008c00b81e5002600ac09b800d0142079c37c9755032200840b1402b8026162401380170fa6079400581e7071e050c39b832d02b606241f183bb110e01b44769377094601cc065857108fa11e416c843f0665004e00b87d3095600ac009832d12e63574443887f0a82206443981e7071e074c032859326f602dc472809b035607541bf800d00da150c5dc8c0118421cd434f40138026005a015c4ab002e004c1968d5d0a82020c0cf80b1065a005c03280150b26026c76d823d19d9004e0ac802b0026150409a837f24c900ae0ac882102d204fc2d74021a74e000200bc017181a00ac01880010dda1bd411586dd26e6039400b802102ee078c01680851692002c5368b8700da008c2c791db22462c145d88571011500c69b980e5002e05dc0168021006605b403084ef03ce13144b2803080674dcc0728017004205dc0f1802d010a13d427885410ae213142c788e711a600ca018cc0d03c602142c788e711a600c4036403380da3034018d2931609005e01680311e36005c1304031960a05dc016802126e62d24022930501ca01b494d854903c602140118bfb22465c9c038402da6e600b4006802126e6002c0728b8703fa0ec401186f3160a2fec39d80632d5900b6013828b181900ae0159373009100ae02f937301c900869b98c0e803320a4000d373000201740168bdd004e0064006813103fa0a2cb11837f025a19c45e740198002076c0168bdd003204c40c7803a8033006419680010042026c0168bdd00ea2f3c0188d5c803300040118027000e076c322802d00be008404d800b003206042b880a9100e204444c88971212102c01580319db60482015c027000e3e8422583051f6d00660118027000e00040ed864500420174016800b17ba04c40ef85492536063c47388e9179e21cc8978921271a0dfc1d481eb00321cd49bc840322ca00cc08e402197ba00040108131005a00ac0ed827303d62f742a4800100ba00b41f78bcf00b205140c1832d062900ae0008021026201740168bdd004e588c0fe828b179e0dfc09683df16310086000805d005a2f741dd81db263a1be45e781eb070e484400b812080030004010805d0046002c5ee8027077601445758ba513ba011a000c02317ba31c45e7800124da01b2000c02118e200045e7805d00462f740158bab019630ac76d837f1752150c932402b8056000402e803106fe30aa018c0d1004619d46388bcf17ba078c016922307560c3c026860b042200c2015c02b000300846388bcf17ba078c01187cf005a2b7c57a804d2c8225cc4a480010eba150402793b1244e245445b803e80570174015832d057900ae6388bcf005a2f740158d5c80eb4c7402e402198e2008201fc42f087a00fa015c54106de0172010c023179e00845ee8027005649b42a2806d00a30a2c5ed402b80ba00ac01080752a9a008402e80cb179e008c016808112e60144443408b8196594c0f386a50d8a0b14030975521a210b2040c54107f901d6575817304a60172010cbdd004600b46388bcf24ca3574196837f03fa017418a80b5004101c68a788e9124244bc473887303c61f3cab9975f0806442c9bc809f022e171413140638ade1314277405d80760174011800b032e0f640168bdd00c649946ae837f01c60cb409e40638a8201741ec800b004e0d2c03182ad0746098478d40638de6067202ec3d9001600b45ee802700e235742a0805d044209843a1878880bb002c0168bdd07b201c46ae81fd055a3c6c1d1402b87762baa000d69511ce44d433a91fb1e521f3c6b5815f2246455c49f802b051a0d441a98001066e21b4640405997ba077c011802d2d2a06040058bcf2422063c1bf81fd050e27cc09c8a5a80a32f743e781e311da553c2c7403f8262018c4e18aec807731c45e7402dad920272014c37b052a0d1a000c67501a20f3c04a8000804346e44a44011801600b4067400b80a20a04005807b000e016401f801100760084014808f00ba007404c959680bb0a04005807b000e016401f8051002200ec0108029011e56cc260832100ba1d4417c832f0839017603d80d7000d00860108279055d00ee028800b00b20a0401f814f02a2022c1be807f0076219c0d084f500a20a0450c83d68077002c02c803f05020144008814f02a2022c014811306fa060403d80072b6600ec20e80810ba61fcc190403b8502002c03d805100b200fc0a7815101160df400395b3002200a408981810e3e00ec03f832080b30a04005807b000e01440ac9161030a0abc02c80750e3e565c052805d08ce11441c08ced036a51e2052c00b02b201d438f84e908ae118cb4780e100bd01d602c8281001601440c2916100f601d422b846308da0294b47838100ee1fea03ac07b000e5c8c06b405998e201d4140805100160614133805880eb002c02881850502099c1578159195a1c7c03a8fa31d461c4c7b4407580a2002c0c291610502099c03d800700ba114423382af195a219c142924901ae030c3bb804506ce124406097790a0a0a72028c07b000e) (q (ReplayFast.packedGroup 5 0x3c03f8013001e0004032840500fa28a417a832f09ce00148b386cf295a13a429d972b00f6270400a826b2dbe0bac22b8463109601cc02a80c51db9003e0078001003e263a007c00f0016000400683430336556420c401f801600349d0400f801600349d0800e802b1b3c135832f00f631c441084268027000431c82e505ea3a3a007c00100ca01f417a8e94801b08c4007800d18e2005c00a8001066a3a4417d8f6f147232b431c400f80f6004c02b800d0462003c1528079138216da009c00d046231c400b800b047a003c02581110a5e01ec00982a52c26031a009c04b046204443bc852f08fa11dc04b8013262e154c039401384f6238400083350c710036011800f00de007c0068c71047a001c2eb80010462582402b831d13c2009c4c7872f004a103444988d100261462013c06f00b5009603782a902c207ec1b483d6803f015c118800d01f631c4669801f00020adc28b88b300d2024a006c151065a08c46388017001608f4007806502ce033c000800d045e4dd4441884d00460844121860b004a51e403780071f0a070471d402580ae0c740a8800d000202ec65183c680470004025871f0049007e0a88c71001b000400697550df20984279401d87b64dd406d400f803e08c4032827f0b62012c11e8023001e007402f40238e3e0094000401f846205ec11880050b6226240058c711d0a005a00ec01f01bd00666388bb100561624013802307b2002c0a98b6300322b8c936806d0de602cc05e92650a8a007200cc02b00162d8c1dd86f9003100ae9b98bba8047008c0788b3680332efc0118b37005603c46388baf02a600b400c8ae0805b49b4571402b8056008c59b834b057900ae2c48c7100462cdc1898b670eb6039c01692110056150456b834b05d60552016c00b16c100ae00580cf24da2d82011c231004500662558018804731c40a980230056005c59b8bbb2ec22efc016806526fa2b8c950839f110621a4b0983fb03f2084c2519651176e2eb49048701028d00b60158bbb2ec22efc00b81e1004600b457192a1110e206411283fb176900b6015937d177500ae011802b00262b8a015c017166e00ac19a80008057005c0a984ab031e16240138d5d0a8a2efc00ec28b17710016018802d0056002c00e81a3019a028c3ef800508be47ca002c05f2d1e58440028453141900b6015800b018e017c00e81a3006203340519249005900c600e86c8805700740d1802a805b112c25080488057000405d8033006203a438c872100de00ac01a8341035a00b457386b8805b00ac01683c1019609b49be80dc806b178c03380a3060607441b28125006e0f02019c1610001) (ReplayFast.packedGroup 4 0x1c7c4e640258002008e001809280434c8c4c740098c1601bc00580cf00aa17440038e21089600241828e98802b000c0b04009aec207b2001cc710046002400a8003001e00840128343000213cc37c8102804b0024007802108da11bc151805306861c7438b81af2c6212f407e86870089008636784e70e9a17a4021846d00420d0c38e846308ae01140d48029024d000e0048003002b0024013801500f60092013c009001a009c197807b09d226ec21340278012001439480010046002c0048005001a2e744b081c9020a009c03b826080070014001402589d20222011c009000a00341a58254803f034406a80a6803737ec64f8df88013003400d800b0002003c03780090e3e007c118804b04ee44e417d8194803f006c007806f00121c7c0009061001a00bc005820b1082225400f82fb1d4637f49918e94803f002c517401b8026002c004800f0e3e003438e83432ab206a400d83f50081004e00686c88013004c0058001001a26045ce80092742008c057401380f60034017800b0026007c51c8007091e3172009c01300164e82009c0130001008e1188001001a00245ce913309a6024200fc00d01e5004e51482391da5003e0ac800d8002004c007810d05f6007c03d8005001a13a4044846300aa03c4069401f8026005605d80008027))) (q (ReplayFast.packedGroup 3 0x4c8c02f898f089631c4001801300020584273800b001a37cc2eb820b1082200c1b880270fde20f4482883911321ef4067832d002e002429a82ed007232947b04005800a005600080150e3e000c0068027040608fc1934005804a0014000800b00064e844c7400580260014231846d2d1e023402f400580020a94006800504d2005427489bb00320f94209825c80331bcc50b4005801a37cc00082a504ae00141bf801301a60cb40018019000e073c01381610d2613a402f844b1376006c63880168037002c1058841101e20e444c801301a619d40069343003a21fc89a82b305624ac400f80d51afe006a013c00302c2) (q (ReplayFast.packedGroup 1 0x1c002800b00060034000802706e2004487a805f1082118c44a8020800f0054005800d1be6001400385d70416210444a80030002008c01383710022) (ReplayFast.packedGroup 0 0x7b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33774 : (runProg 6 (evenMask 217) (s33774,get4 s33774 0) p33774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 40] [30] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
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
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h18 h24 h36 h74 h76 h82 h88 h90 h100 h102 h106 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u124 (R u106 (R u76 Z2284 76) 106) 124)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s33774 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3353,Z7617,(R u1 Z3 1)⟩,⟨(R u18 Z875 18),Z4446,(R u18 Z875 18),(R u18 Z875 18)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5667 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z194,Z3615,Z194,Z194⟩,⟨Z1076,Z4765,Z1076,Z1076⟩,⟨Z1978,Z6058,Z1978,Z1978⟩,⟨(R u127 Z2841 127),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z386,Z3810,Z386,Z386⟩,⟨(R u18 Z1308 18),Z5134,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2198,(R Z6332 u108 108),Z2198,Z2198⟩,⟨(R u63 Z3037 63),(R (R Z7317 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z671,Z4138,Z671,Z671⟩,⟨Z1501,(R (R Z5353 u36 36) u100 100),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6534,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3221,(R (R Z7510 u24 24) u88 88),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3417,Z7661,(R u65 Z28 65)⟩,⟨Z951,Z4502,Z951,Z951⟩,⟨Z1808,(R (R Z5763 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u124 Z2691 124),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨Z261,Z3649,Z261,Z261⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4814 u90 90),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2029,Z6087,Z2029,Z2029⟩,⟨Z2886,(R (R (R Z7091 u24 24) u74 74) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z449 65),Z3847,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1382,Z5189,Z1382,Z1382⟩,⟨Z2304,(R (R Z6370 u24 24) u88 88),Z2304,Z2304⟩,⟨(R u124 Z3115 124),Z7351,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z717,Z4190,Z717,Z717⟩,⟨Z1517,Z5414,Z1517,Z1517⟩,⟨(R u49 Z2511 49),(R Z6584 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3244 63),(R (R Z7527 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,(R Z7692 u108 108),(R u65 Z65 65)⟩,⟨Z990,(R (R Z4578 u36 36) u100 100),Z990,Z990⟩,⟨(R u102 Z1901 102),Z5827,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2753,(R (R Z6951 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨Z287,Z3697,Z287,Z287⟩,⟨(R Z1177 u88 88),(R (R Z4864 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2076,(R Z6139 u74 74),Z2076,Z2076⟩,⟨(R u49 Z2927 49),(R Z7114 u74 74),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3884,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u124 Z1429 124),(R Z5231 u90 90),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2348,(R (R Z6395 u24 24) u88 88),Z2348,Z2348⟩,⟨(R u127 Z3153 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4276 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1549 u90 90),Z5495,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2537 113),Z6631,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z7547 u24 24) u88 88) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3543,Z7766,(R u65 Z129 65)⟩,⟨Z1038,Z4684,Z1038,Z1038⟩,⟨(R u102 Z1962 102),Z5990,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 Z2793 102),Z6978,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3747,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1286 u90 90),Z5091,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2135,(R (R Z6240 u24 24) u88 88),Z2135,Z2135⟩,⟨(R (R Z2986 u42 42) u60 60),(R (R Z7164 u74 74) u108 108),(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R u15 Z619 15),Z4002,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1478,Z5316,Z1478,Z1478⟩,⟨Z2384,Z6442,Z2384,Z2384⟩,⟨Z3199,(R (R Z7493 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z766 15),(R Z4390 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1630 u24 24),(R (R (R Z5550 u36 36) u90 90) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2569 113),(R Z6676 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7565 u24 24) u88 88),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3373,(R Z7638 u108 108),(R u1 Z8 1)⟩,⟨(R u18 (R Z886 u17 17) 18),Z4454,(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5704,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2645,(R (R Z6793 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z213 1),Z3619,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1084,(R (R Z4774 u36 36) u100 100),Z1084,Z1084⟩,⟨Z1999,Z6070,Z1999,Z1999⟩,⟨(R u127 Z2850 127),(R Z7073 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3817,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1350,Z5144,Z1350,Z1350⟩,⟨(R Z2236 u108 108),(R (R Z6352 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7327 u108 108),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z688,(R (R Z4150 u36 36) u100 100),Z688,Z688⟩,⟨Z1505,Z5369,Z1505,Z1505⟩,⟨Z2454,Z6543,Z2454,Z2454⟩,⟨Z3225,(R (R Z7514 u24 24) u88 88),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,Z7667,(R u65 Z34 65)⟩,⟨Z965,Z4522,Z965,Z965⟩,⟨(R Z1814 u100 100),(R (R Z5774 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2707 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3665,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4821 u90 90),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2040,Z6096,Z2040,Z2040⟩,⟨Z2899,(R Z7096 u74 74),Z2899,Z2899⟩⟩,⟨⟨Z465,Z3861,Z465,Z465⟩,⟨Z1392,Z5196,Z1392,Z1392⟩,⟨Z2326,(R (R Z6376 u24 24) u88 88),Z2326,Z2326⟩,⟨(R u124 (R Z3121 u108 108) 124),Z7380,(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨Z721,Z4210,Z721,Z721⟩,⟨Z1528,(R Z5426 u90 90),Z1528,Z1528⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6603,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3249 127),(R (R Z7532 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,Z7705,(R u1 Z91 1)⟩,⟨Z1006,(R (R Z4587 u36 36) u100 100),Z1006,Z1006⟩,⟨Z1923,Z5859,Z1923,Z1923⟩,⟨(R Z2774 u38 38),(R (R Z6955 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z292 102),Z3706,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1235,Z4890,Z1235,Z1235⟩,⟨Z2099,(R Z6147 u74 74),Z2099,Z2099⟩,⟨(R u113 Z2940 113),(R Z7124 u74 74),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z555 79),(R Z3919 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u124 (R u76 Z1439 76) 124),(R (R Z5258 u36 36) u100 100),(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨Z2364,(R (R Z6400 u24 24) u88 88),Z2364,Z2364⟩,⟨(R u127 Z3164 127),Z7425,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4298,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5521 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,Z6638,Z2541,Z2541⟩,⟨(R u63 Z3266 63),(R (R Z7551 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3575,Z7814,(R (R Z163 u12 12) u36 36)⟩,⟨Z1052,Z4698,Z1052,Z1052⟩,⟨(R u102 Z1966 102),Z5999,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2797,Z6986,Z2797,Z2797⟩⟩,⟨⟨(R u79 Z343 79),Z3759,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1292,(R Z5104 u90 90),Z1292,Z1292⟩,⟨(R u106 Z2179 106),Z6263,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R Z2991 u42 42) u60 60),Z7296,(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨(R u15 Z631 15),Z4018,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1482,(R Z5327 u90 90),Z1482,Z1482⟩,⟨(R u102 Z2388 102),Z6450,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3203,(R (R Z7498 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z786 79),(R Z4404 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1653 u88 88),(R Z5573 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2575 113),(R Z6688 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3317,Z7571,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3380,Z7646,(R u65 Z19 65)⟩,⟨Z917,Z4468,Z917,Z917⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5714 u36 36) u100 100),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R Z2670 u36 36),(R (R Z6799 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3635,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u18 Z1094 18),Z4784,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2009,Z6075,Z2009,Z2009⟩,⟨Z2870,(R (R (R Z7083 u24 24) u74 74) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R Z405 u88 88),Z3829,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1357,(R (R Z5152 u36 36) u100 100),Z1357,Z1357⟩,⟨Z2241,(R (R Z6359 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u127 Z3062 127),Z7336,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z692,Z4168,Z692,Z692⟩,⟨Z1509,(R (R Z5379 u36 36) u100 100),Z1509,Z1509⟩,⟨Z2479,Z6559,Z2479,Z2479⟩,⟨Z3229,(R (R Z7518 u24 24) u88 88),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,Z7674,(R u1 Z39 1)⟩,⟨Z970,Z4550,Z970,Z970⟩,⟨Z1885,(R (R Z5779 u36 36) u100 100),Z1885,Z1885⟩,⟨(R u113 Z2732 113),Z6935,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z276,Z3680,Z276,Z276⟩,⟨(R Z1151 u24 24),(R (R Z4828 u36 36) u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u102 Z2058 102),(R (R (R Z6115 u24 24) u74 74) u88 88),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2908 u88 88),(R (R Z7102 u74 74) u108 108),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3874,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1396,Z5205,Z1396,Z1396⟩,⟨Z2338,(R (R (R Z6383 u24 24) u88 88) u108 108),Z2338,Z2338⟩,⟨(R u63 Z3125 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4238,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1535,(R (R Z5454 u36 36) u100 100),Z1535,Z1535⟩,⟨(R u113 Z2528 113),(R Z6611 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),(R (R Z7538 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3521,Z7717,(R u1 Z104 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4632,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u102 Z1954 102),Z5870,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2779 u38 38),Z6963,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3729,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1259 u17 17),(R (R Z5063 u36 36) u100 100),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2107 u42 42),(R Z6159 u74 74),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2952 113),(R (R Z7132 u74 74) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z608 76),Z3963,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1455,(R (R Z5273 u36 36) u100 100),Z1455,Z1455⟩,⟨(R u106 Z2375 106),Z6412,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3177,Z7440,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4332 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5537 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6647,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u63 Z3273 63),(R (R Z7556 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3587,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1059,Z4712,Z1059,Z1059⟩,⟨(R u102 Z1970 102),Z6040,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2806,Z7003,Z2806,Z2806⟩⟩,⟨⟨Z353,Z3764,Z353,Z353⟩,⟨Z1298,(R Z5111 u90 90),Z1298,Z1298⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z6280,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u124 Z3002 124),(R (R Z7309 u24 24) u88 88),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u79 Z647 79),Z4034,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1492,(R Z5332 u90 90),Z1492,Z1492⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6496,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3212,(R (R Z7502 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4418 u90 90),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1657 u88 88),Z5607,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2608 49),Z6712,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3321,Z7577,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3397,Z7653,(R u65 Z24 65)⟩,⟨(R Z940 u17 17),Z4490,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z1787 u36 36),Z5747,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u124 Z2682 124),(R (R Z6804 u24 24) u88 88),(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨Z244,Z3642,Z244,Z244⟩,⟨Z1110,Z4795,Z1110,Z1110⟩,⟨Z2024,Z6079,Z2024,Z2024⟩,⟨(R Z2882 u24 24),(R (R (R Z7087 u24 24) u74 74) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u1 Z415 1),Z3835,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,Z5167,Z1369,Z1369⟩,⟨(R (R (R (R Z2268 u12 12) u36 36) u42 42) u60 60),(R (R Z6364 u24 24) u88 88),(R (R (R (R Z2268 u12 12) u36 36) u42 42) u60 60),(R (R (R (R Z2268 u12 12) u36 36) u42 42) u60 60)⟩,⟨(R u124 Z3106 124),Z7345,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z706,Z4176,Z706,Z706⟩,⟨Z1513,Z5404,Z1513,Z1513⟩,⟨Z2504,Z6572,Z2504,Z2504⟩,⟨(R u63 Z3237 63),(R (R Z7522 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3488,Z7687,(R u18 (R u1 Z43 1) 18)⟩,⟨Z980,(R (R Z4570 u36 36) u100 100),Z980,Z980⟩,⟨(R Z1894 u38 38),(R (R Z5785 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2743 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3688,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1168,Z4858,Z1168,Z1168⟩,⟨Z2066,(R Z6122 u74 74),Z2066,Z2066⟩,⟨(R u49 Z2914 49),(R Z7109 u74 74),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z524 15),Z3879,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1425,(R Z5223 u90 90),Z1425,Z1425⟩,⟨Z2343,(R (R Z6390 u24 24) u88 88),Z2343,Z2343⟩,⟨(R u63 Z3137 63),(R (R Z7405 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4262,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1542,(R (R Z5468 u36 36) u100 100),Z1542,Z1542⟩,⟨(R u113 Z2532 113),Z6619,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),(R (R Z7543 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3536,Z7727,(R u65 Z118 65)⟩,⟨Z1025,Z4646,Z1025,Z1025⟩,⟨(R u102 Z1958 102),Z5970,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2788,Z6971,Z2788,Z2788⟩⟩,⟨⟨(R u15 Z318 15),Z3741,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1280,Z5083,Z1280,Z1280⟩,⟨(R u106 Z2113 106),(R Z6166 u74 74),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2958 113),(R Z7146 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z3986,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1468,Z5289,Z1468,Z1468⟩,⟨(R u106 Z2380 106),(R Z6432 u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3195,(R Z7481 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z758,(R Z4378 u90 90),Z758,Z758⟩,⟨Z1606,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1606,Z1606⟩,⟨(R u49 Z2549 49),Z6659,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3293 127),(R (R Z7561 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z179,Z3595,Z179,Z179⟩,⟨Z1071,(R Z4754 u90 90),Z1071,Z1071⟩,⟨(R u102 Z1974 102),(R (R Z6047 u24 24) u88 88),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u63 Z2826 63),Z7021,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z377 u24 24),Z3774,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1304,(R (R Z5117 u36 36) u100 100),Z1304,Z1304⟩,⟨Z2191,Z6298,Z2191,Z2191⟩,⟨Z3018,(R (R Z7313 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z658 79),Z4122,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1496,(R Z5339 u90 90),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6518,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3217,(R (R Z7506 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z794 79),Z4426,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5616 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),Z6723,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3327,Z7587,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,(R Z7624 u108 108),(R u1 Z4 1)⟩,⟨(R u18 Z881 18),Z4448,(R u18 Z881 18),(R u18 Z881 18)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5669 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6772,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3616,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u18 Z1081 18),Z4767,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1980,Z6062,Z1980,Z1980⟩,⟨(R u127 Z2846 127),(R Z7057 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z390,Z3811,Z390,Z390⟩,⟨Z1341,Z5137,Z1341,Z1341⟩,⟨Z2211,Z6335,Z2211,Z2211⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z7318 u24 24) u88 88),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z678,Z4140,Z678,Z678⟩,⟨Z1502,Z5359,Z1502,Z1502⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6538,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3222,(R (R Z7511 u24 24) u88 88),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3418,(R Z7662 u108 108),(R u65 Z29 65)⟩,⟨Z960,Z4510,Z960,Z960⟩,⟨Z1810,(R (R Z5764 u36 36) u100 100),Z1810,Z1810⟩,⟨(R Z2696 u100 100),(R Z6889 u74 74),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z268,Z3651,Z268,Z268⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4815 u90 90),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2030,Z6088,Z2030,Z2030⟩,⟨Z2891,(R (R (R Z7092 u24 24) u74 74) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z450 65),Z3848,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1388,Z5191,Z1388,Z1388⟩,⟨Z2312,(R (R Z6371 u24 24) u88 88),Z2312,Z2312⟩,⟨(R u124 (R Z3118 u108 108) 124),Z7360,(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R Z718 u74 74),(R Z4198 u90 90),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1518,(R Z5420 u90 90),Z1518,Z1518⟩,⟨(R u49 Z2514 49),Z6594,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3245 63),(R (R Z7528 u24 24) u88 88),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3496,Z7693,(R u65 Z68 65)⟩,⟨(R Z995 u24 24),(R (R Z4579 u36 36) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u102 Z1906 102),Z5828,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2755,(R (R Z6952 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u102 Z288 102),Z3699,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1179 u88 88),(R (R Z4865 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2081 u100 100),(R Z6142 u74 74),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u49 Z2930 49),(R Z7119 u74 74),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3885,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u124 (R u76 Z1430 76) 124),(R Z5232 u90 90),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨Z2351,(R (R Z6396 u24 24) u88 88),Z2351,Z2351⟩,⟨(R u127 Z3154 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4282,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1550,(R Z5510 u90 90),Z1550,Z1550⟩,⟨(R u113 Z2538 113),Z6632,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3262 127),(R (R Z7548 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3553,Z7767,(R u65 Z130 65)⟩,⟨(R Z1046 u17 17),Z4692,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u102 Z1963 102),Z5991,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2794,Z6980,Z2794,Z2794⟩⟩,⟨⟨(R u79 Z335 79),Z3749,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1287,(R (R Z5092 u36 36) u100 100),Z1287,Z1287⟩,⟨(R u106 Z2167 106),Z6244,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z2988 u42 42) u60 60),(R (R Z7166 u74 74) u108 108),(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨(R u15 Z621 15),Z4006,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1479,(R (R Z5317 u36 36) u100 100),Z1479,Z1479⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6444,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3200,(R (R Z7494 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z767 15),(R Z4392 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1631 u24 24),(R Z5562 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2570 113),(R Z6679 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3298 127),(R (R Z7566 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3375,Z7639,(R u1 Z9 1)⟩,⟨(R u18 (R Z887 u17 17) 18),Z4456,(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5709 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2647,(R (R Z6794 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z221 65),Z3620,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1085,Z4776,Z1085,Z1085⟩,⟨Z2001,Z6071,Z2001,Z2001⟩,⟨(R u127 Z2852 127),(R Z7076 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z402 u88 88),Z3823,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1351,Z5147,Z1351,Z1351⟩,⟨(R Z2237 u108 108),(R (R Z6354 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3056 127),Z7331,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z689,(R (R Z4152 u36 36) u100 100),Z689,Z689⟩,⟨Z1506,Z5372,Z1506,Z1506⟩,⟨Z2465,Z6547,Z2465,Z2465⟩,⟨Z3226,(R (R Z7515 u24 24) u88 88),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3455,Z7669,(R u1 Z36 1)⟩,⟨Z966,Z4534,Z966,Z966⟩,⟨(R Z1815 u100 100),(R (R Z5775 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2719 49),Z6920,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3666,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1129,(R Z4822 u90 90),Z1129,Z1129⟩,⟨Z2050,Z6098,Z2050,Z2050⟩,⟨Z2902,(R Z7098 u74 74),Z2902,Z2902⟩⟩,⟨⟨Z476,Z3866,Z476,Z476⟩,⟨Z1393,Z5197,Z1393,Z1393⟩,⟨Z2327,(R (R Z6378 u24 24) u88 88),Z2327,Z2327⟩,⟨(R u124 (R Z3122 u108 108) 124),Z7393,(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4214 u36 36) u100 100),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1529,(R Z5430 u90 90),Z1529,Z1529⟩,⟨(R u113 Z2525 113),Z6604,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),(R (R (R Z7534 u24 24) u88 88) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3506,Z7706,(R u1 Z92 1)⟩,⟨Z1016,(R (R Z4588 u36 36) u100 100),Z1016,Z1016⟩,⟨(R u102 Z1951 102),Z5863,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2776 u38 38),(R (R Z6956 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u102 Z293 102),Z3719,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1236,Z4894,Z1236,Z1236⟩,⟨Z2102,(R Z6148 u74 74),Z2102,Z2102⟩,⟨(R u113 Z2943 113),(R Z7127 u74 74),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3927,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u124 (R u76 Z1440 76) 124),(R (R Z5269 u36 36) u100 100),(R u124 (R u76 Z1440 76) 124),(R u124 (R u76 Z1440 76) 124)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6402,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3165 127),Z7428,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4302,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),Z6639,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3267 63),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3578,Z7822,(R Z164 u36 36)⟩,⟨Z1053,Z4706,Z1053,Z1053⟩,⟨(R u102 Z1967 102),Z6002,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2798 102),Z6990,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3761,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u18 Z1293 18),(R (R (R Z5105 u36 36) u90 90) u100 100),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R (R u106 Z2183 106) u108 108),Z6264,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u124 Z2992 124),Z7305,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u15 Z634 15),Z4026,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1483,(R Z5328 u90 90),Z1483,Z1483⟩,⟨(R u102 Z2389 102),Z6456,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3208,(R (R Z7499 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z787 79),(R Z4406 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1654 u88 88),(R Z5577 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2594,Z6695,Z2594,Z2594⟩,⟨Z3318,Z7572,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3392,(R Z7647 u108 108),(R u65 Z20 65)⟩,⟨Z922,Z4470,Z922,Z922⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z5716 u36 36) u100 100),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R (R Z2671 u36 36) u60 60),(R (R (R Z6801 u24 24) u88 88) u108 108),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3637,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1095 18),(R Z4785 u90 90),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2010,Z6076,Z2010,Z2010⟩,⟨Z2871,(R (R (R Z7084 u24 24) u74 74) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z406,Z3830,Z406,Z406⟩,⟨Z1361,(R (R Z5153 u36 36) u100 100),Z1361,Z1361⟩,⟨(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R Z6360 u24 24) u88 88),(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R (R Z2263 u36 36) u42 42) u60 60)⟩,⟨(R u127 Z3063 127),Z7339,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z694,Z4170,Z694,Z694⟩,⟨Z1510,(R (R Z5381 u36 36) u100 100),Z1510,Z1510⟩,⟨(R Z2501 u108 108),Z6563,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3232 63),(R (R Z7519 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,Z7676,(R u1 Z40 1)⟩,⟨(R u18 Z972 18),(R (R Z4558 u36 36) u100 100),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1886,(R (R Z5780 u36 36) u100 100),Z1886,Z1886⟩,⟨(R u113 Z2733 113),Z6939,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3682,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1153 u24 24),(R (R Z4839 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u102 Z2059 102),(R (R (R Z6116 u24 24) u74 74) u88 88),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2909 u88 88),(R Z7104 u74 74),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z484 u42 42),Z3875,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1399,Z5207,Z1399,Z1399⟩,⟨Z2339,(R (R Z6386 u24 24) u88 88),Z2339,Z2339⟩,⟨(R u63 Z3127 63),(R (R Z7402 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4242,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1536,Z5463,Z1536,Z1536⟩,⟨(R u113 Z2529 113),(R Z6612 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3254 127),(R (R Z7539 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,Z7721,(R u65 Z115 65)⟩,⟨(R Z1020 u82 82),Z4634,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u102 Z1955 102),Z5930,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2781,Z6967,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z309 15),Z3733,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1260 u17 17),(R Z5074 u90 90),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2108 u42 42),(R Z6162 u74 74),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2953 113),(R Z7136 u74 74),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z3971,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1456,(R (R Z5274 u36 36) u100 100),Z1456,Z1456⟩,⟨(R u102 Z2376 102),Z6416,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3185,Z7442,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z754 79),Z4356,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5538 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),Z6650,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3274 63),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z173,Z3589,Z173,Z173⟩,⟨Z1063,Z4718,Z1063,Z1063⟩,⟨(R u102 Z1971 102),Z6042,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u63 Z2814 63),Z7010,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z357,Z3765,Z357,Z357⟩,⟨(R u18 Z1299 18),(R Z5112 u90 90),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6288,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u124 (R u106 Z3003 106) 124),(R (R Z7310 u24 24) u88 88),(R u124 (R u106 Z3003 106) 124),(R u124 (R u106 Z3003 106) 124)⟩⟩,⟨⟨(R u79 Z648 79),Z4036,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1493,(R Z5335 u90 90),Z1493,Z1493⟩,⟨(R u106 Z2393 106),Z6498,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3213,(R (R Z7503 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4419 u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1659,(R (R Z5609 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u49 Z2609 49),(R Z6713 u74 74),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3324,Z7581,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3399,Z7656,(R u65 Z25 65)⟩,⟨(R Z941 u17 17),Z4492,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z1788 u36 36),Z5749,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u124 Z2684 124),(R (R Z6805 u24 24) u88 88),(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨Z247,Z3644,Z247,Z247⟩,⟨Z1111,Z4796,Z1111,Z1111⟩,⟨Z2025,Z6080,Z2025,Z2025⟩,⟨(R Z2883 u24 24),(R (R (R Z7088 u24 24) u74 74) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z426 1),Z3841,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1375,Z5168,Z1375,Z1375⟩,⟨Z2295,(R (R Z6366 u24 24) u88 88),Z2295,Z2295⟩,⟨(R u124 Z3108 124),Z7346,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨Z707,Z4178,Z707,Z707⟩,⟨Z1514,Z5408,Z1514,Z1514⟩,⟨(R Z2505 u108 108),Z6574,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3238 63),(R (R Z7524 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,Z7688,(R u1 Z44 1)⟩,⟨(R u18 Z984 18),(R (R Z4572 u36 36) u100 100),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R Z1896 u38 38),(R (R Z5787 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2744 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z284,Z3690,Z284,Z284⟩,⟨Z1171,(R (R Z4860 u36 36) u100 100),Z1171,Z1171⟩,⟨(R u102 Z2070 102),(R Z6126 u74 74),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u49 Z2920 49),(R Z7111 u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3880,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1426 76),(R Z5224 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2344,(R (R Z6391 u24 24) u88 88),Z2344,Z2344⟩,⟨(R u63 Z3140 63),(R (R (R Z7406 u24 24) u88 88) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4266,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1546,(R (R Z5469 u36 36) u100 100),Z1546,Z1546⟩,⟨(R u113 Z2533 113),Z6623,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3258 127),(R (R Z7544 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3538,Z7729,(R u65 Z126 65)⟩,⟨Z1026,Z4648,Z1026,Z1026⟩,⟨(R u102 Z1959 102),(R (R Z5974 u24 24) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2789 102),Z6973,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3742,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1282 u90 90),Z5084,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2115 106),(R Z6168 u74 74),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2961,(R (R Z7147 u74 74) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z3994 u90 90),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1469,Z5307,Z1469,Z1469⟩,⟨(R u106 Z2381 106),Z6435,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3196,(R (R Z7489 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4382 u36 36) u90 90) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1627 u24 24),(R (R (R Z5546 u36 36) u90 90) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6660,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3294 127),(R (R Z7562 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3596,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1072,Z4757,Z1072,Z1072⟩,⟨(R u102 Z1975 102),Z6050,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2834 127),Z7023,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3794,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u18 Z1305 18),Z5126,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2192,Z6311,Z2192,Z2192⟩,⟨(R u63 Z3030 63),(R (R Z7314 u24 24) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4126,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1497,Z5341,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6519,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3218,(R (R (R Z7507 u24 24) u88 88) u108 108),Z3218,Z3218⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4430 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5653 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),Z6729,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3328,(R Z7592 u108 108),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,(R Z7626 u108 108),(R u1 Z5 1)⟩,⟨(R u18 Z882 18),Z4450,(R u18 Z882 18),(R u18 Z882 18)⟩,⟨Z1712,(R (R Z5671 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2635 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3617,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u18 Z1082 18),Z4768,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1981,Z6063,Z1981,Z1981⟩,⟨(R u127 Z2847 127),(R (R Z7063 u74 74) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z392,Z3813,Z392,Z392⟩,⟨Z1343,(R (R Z5138 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2229,Z6344,Z2229,Z2229⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z7319 u24 24) u88 88),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z680,Z4142,Z680,Z680⟩,⟨Z1503,Z5362,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6539,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3223,(R (R Z7512 u24 24) u88 88),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3420,Z7665,(R u65 Z31 65)⟩,⟨Z961,(R (R Z4514 u36 36) u100 100),Z961,Z961⟩,⟨(R Z1812 u100 100),(R (R Z5765 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2700,(R Z6892 u74 74),Z2700,Z2700⟩⟩,⟨⟨(R Z269 u38 38),Z3661,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R (R Z4816 u36 36) u90 90) u100 100),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2038,Z6094,Z2038,Z2038⟩,⟨Z2896,(R (R (R Z7093 u24 24) u74 74) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z452 65),Z3849,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1389,(R Z5194 u90 90),Z1389,Z1389⟩,⟨Z2318,(R (R Z6374 u24 24) u88 88),Z2318,Z2318⟩,⟨(R u124 Z3119 124),Z7375,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R Z719 u74 74),Z4202,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1519,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1519,Z1519⟩,⟨(R u49 Z2515 49),Z6600,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3247 63),(R (R Z7529 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z88,Z3498,Z7697,Z88⟩,⟨Z1004,(R (R Z4580 u36 36) u100 100),Z1004,Z1004⟩,⟨(R u102 Z1907 102),Z5853,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2764,(R (R Z6953 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u102 Z289 102),Z3701,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1180 u88 88),(R (R Z4867 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2083,(R Z6143 u74 74),Z2083,Z2083⟩,⟨(R u49 Z2932 49),(R Z7121 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3886,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1437 76),(R Z5234 u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2352,(R (R Z6398 u24 24) u88 88),Z2352,Z2352⟩,⟨(R u127 Z3162 127),Z7412,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4290,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1551 u90 90),(R (R (R Z5511 u36 36) u90 90) u100 100),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2539 113),(R Z6635 u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3263 127),(R (R Z7549 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z141,Z3572,Z7768,Z141⟩,⟨(R Z1048 u17 17),Z4694,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u102 Z1964 102),Z5994,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u102 Z2795 102),Z6981,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3756,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u18 Z1290 18),(R Z5102 u90 90),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u106 Z2168 106),Z6255,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R (R Z2989 u42 42) u60 60),(R Z7171 u74 74),(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4010 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1480,Z5323,Z1480,Z1480⟩,⟨(R u106 Z2386 106),Z6446,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3201,(R (R (R Z7496 u24 24) u88 88) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z768 15),(R Z4400 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1644,(R Z5563 u90 90),Z1644,Z1644⟩,⟨(R u113 Z2572 113),(R Z6683 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3299 127),Z7567,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3376,Z7642,(R u1 Z12 1)⟩,⟨(R u18 (R Z888 u17 17) 18),Z4458,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5712 u36 36) u100 100),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2654,(R (R Z6795 u24 24) u88 88),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z225 65),Z3632,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1086,Z4780,Z1086,Z1086⟩,⟨Z2002,Z6072,Z2002,Z2002⟩,⟨Z2855,(R (R Z7077 u74 74) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R Z403 u88 88),Z3826,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1355,(R (R Z5149 u36 36) u100 100),Z1355,Z1355⟩,⟨(R Z2238 u108 108),(R (R Z6355 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3057 127),Z7332,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z690,Z4158,Z690,Z690⟩,⟨Z1507,(R (R Z5374 u36 36) u100 100),Z1507,Z1507⟩,⟨Z2477,(R Z6551 u108 108),Z2477,Z2477⟩,⟨Z3227,(R (R Z7516 u24 24) u88 88),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,Z7671,(R u1 Z37 1)⟩,⟨Z967,Z4538,Z967,Z967⟩,⟨Z1817,(R (R Z5776 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u113 Z2727 113),Z6926,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3668,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1141,(R Z4823 u90 90),Z1141,Z1141⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6110 u74 74),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2906,(R Z7100 u74 74),Z2906,Z2906⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3868,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1394,(R (R Z5198 u36 36) u100 100),Z1394,Z1394⟩,⟨Z2328,(R (R Z6380 u24 24) u88 88),Z2328,Z2328⟩,⟨(R u124 (R Z3123 u108 108) 124),(R (R Z7399 u24 24) u88 88),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4216 u36 36) u100 100),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1530,(R (R Z5433 u36 36) u100 100),Z1530,Z1530⟩,⟨(R u113 Z2526 113),Z6607,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3251 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3510,Z7712,(R u1 Z102 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4628,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1952 102),Z5865,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2777 u38 38),(R (R Z6957 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z294,Z3725,Z294,Z294⟩,⟨Z1248,(R Z5059 u90 90),Z1248,Z1248⟩,⟨(R Z2104 u42 42),(R (R Z6152 u74 74) u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2946 113),(R Z7128 u74 74),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3931,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,(R (R Z5271 u36 36) u100 100),Z1447,Z1447⟩,⟨(R (R Z2370 u38 38) u42 42),Z6406,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3166 127),(R Z7429 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4310,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5531 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),Z6640,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3268 63),(R (R Z7553 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3581,Z7827,(R (R Z165 u12 12) u36 36)⟩,⟨Z1057,Z4708,Z1057,Z1057⟩,⟨(R u102 Z1968 102),Z6022,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 Z2799 102),Z6992,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3762,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u18 Z1296 18),(R Z5107 u90 90),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z6272,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u124 (R u106 Z2994 106) 124),(R (R Z7307 u24 24) u88 88),(R u124 (R u106 Z2994 106) 124),(R u124 (R u106 Z2994 106) 124)⟩⟩,⟨⟨(R u79 Z645 79),Z4028,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1490,(R Z5329 u90 90),Z1490,Z1490⟩,⟨Z2390,(R Z6476 u108 108),Z2390,Z2390⟩,⟨Z3210,(R (R Z7500 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z788 79),(R Z4408 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1655,(R Z5581 u90 90),Z1655,Z1655⟩,⟨(R u49 Z2597 49),Z6696,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3319,(R Z7573 u108 108),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3393,Z7651,(R u65 Z21 65)⟩,⟨Z934,(R (R Z4474 u36 36) u100 100),Z934,Z934⟩,⟨Z1765,Z5743,Z1765,Z1765⟩,⟨(R u124 Z2678 124),(R (R Z6802 u24 24) u88 88),(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨(R u65 Z237 65),Z3639,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1096,(R (R Z4789 u36 36) u100 100),Z1096,Z1096⟩,⟨Z2015,Z6077,Z2015,Z2015⟩,⟨Z2880,(R (R (R Z7085 u24 24) u74 74) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u1 Z411 1),Z3831,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1364,(R (R Z5154 u36 36) u100 100),Z1364,Z1364⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R Z6362 u24 24) u88 88),(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨(R u124 Z3099 124),Z7341,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z695,Z4172,Z695,Z695⟩,⟨Z1511,Z5393,Z1511,Z1511⟩,⟨(R Z2502 u108 108),Z6566,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u63 Z3234 63),(R (R Z7520 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3465,(R Z7680 u108 108),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z973 18),(R (R Z4560 u36 36) u100 100),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z1892 u38 38),(R (R Z5782 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2738 113),(R Z6941 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z281,Z3684,Z281,Z281⟩,⟨(R Z1154 u24 24),(R (R Z4849 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u102 Z2060 102),(R Z6118 u74 74),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z2910 u88 88),(R Z7106 u74 74),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3876,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1405,(R Z5208 u90 90),Z1405,Z1405⟩,⟨Z2340,(R (R Z6387 u24 24) u88 88),Z2340,Z2340⟩,⟨(R u63 Z3128 63),(R (R Z7403 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4250,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1540,(R (R Z5465 u36 36) u100 100),Z1540,Z1540⟩,⟨(R u113 Z2530 113),Z6615,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3255 127),(R (R (R Z7541 u24 24) u88 88) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,(R Z7724 u108 108),(R u65 Z116 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4636,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u102 Z1956 102),Z5954,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2782 102),Z6969,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u15 Z314 15),Z3735,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1273,Z5077,Z1273,Z1273⟩,⟨(R u106 Z2110 106),(R Z6163 u74 74),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2955 113),(R Z7137 u74 74),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z3978,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1464,(R (R Z5276 u36 36) u100 100),Z1464,Z1464⟩,⟨Z2377,Z6420,Z2377,Z2377⟩,⟨Z3191,Z7461,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z755 79),(R Z4370 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5539 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),Z6652,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R (R Z7559 u24 24) u88 88) u108 108),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3591,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1069,Z4720,Z1069,Z1069⟩,⟨(R u102 Z1972 102),Z6044,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u63 Z2815 63),Z7014,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z366,Z3769,Z366,Z366⟩,⟨(R u18 Z1302 18),(R Z5114 u90 90),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z6292,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u124 (R u106 Z3005 106) 124),(R (R Z7311 u24 24) u88 88),(R u124 (R u106 Z3005 106) 124),(R u124 (R u106 Z3005 106) 124)⟩⟩,⟨⟨(R u79 Z656 79),Z4038,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1494,(R Z5336 u90 90),Z1494,Z1494⟩,⟨(R u102 Z2394 102),Z6506,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3214,(R (R Z7504 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z792 79),(R Z4420 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5613 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3325,(R Z7583 u108 108),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3412,Z7658,(R u65 Z26 65)⟩,⟨Z948,Z4494,Z948,Z948⟩,⟨(R Z1789 u36 36),Z5751,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2686,Z6835,Z2686,Z2686⟩⟩,⟨⟨Z249,Z3645,Z249,Z249⟩,⟨Z1112,(R Z4799 u90 90),Z1112,Z1112⟩,⟨Z2027,(R Z6084 u108 108),Z2027,Z2027⟩,⟨(R Z2884 u24 24),(R (R (R Z7089 u24 24) u74 74) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z446 65),Z3842,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,Z5184,Z1376,Z1376⟩,⟨Z2300,(R (R Z6367 u24 24) u88 88),Z2300,Z2300⟩,⟨(R u124 Z3110 124),(R Z7348 u108 108),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z711,Z4186,Z711,Z711⟩,⟨Z1515,Z5411,Z1515,Z1515⟩,⟨(R u49 Z2509 49),Z6576,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3239 63),(R (R Z7525 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3491,Z7690,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z985 18),(R (R Z4574 u36 36) u100 100),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u102 Z1899 102),Z5824,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2745 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z285,Z3691,Z285,Z285⟩,⟨Z1174,(R (R Z4862 u36 36) u100 100),Z1174,Z1174⟩,⟨(R u102 Z2071 102),(R Z6130 u74 74),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u49 Z2921 49),(R Z7112 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3881,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u124 Z1427 124),(R (R (R Z5225 u36 36) u90 90) u100 100),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2345,(R (R Z6392 u24 24) u88 88),Z2345,Z2345⟩,⟨(R u127 Z3151 127),(R (R Z7407 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4270,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1547 u90 90),(R (R Z5470 u36 36) u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2534 113),Z6624,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3259 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3540,(R Z7743 u108 108),(R u65 Z127 65)⟩,⟨Z1027,Z4676,Z1027,Z1027⟩,⟨(R u102 Z1960 102),Z5978,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2790,Z6975,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z328 79),Z3745,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1283 u90 90),Z5087,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2116 106),Z6236,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2965,(R Z7154 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R Z3996 u90 90),(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨Z1470,(R Z5313 u90 90),Z1470,Z1470⟩,⟨(R u102 Z2382 102),Z6436,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3197,(R (R Z7490 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4383 u36 36) u90 90) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1628 u24 24),(R (R (R Z5547 u36 36) u90 90) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6668,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7563 u24 24) u88 88),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3613,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1074,(R (R Z4758 u36 36) u100 100),Z1074,Z1074⟩,⟨(R u102 Z1976 102),Z6052,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u127 Z2837 127),Z7025,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z379 u24 24),Z3797,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u18 Z1306 18),Z5127,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2193,Z6314,Z2193,Z2193⟩,⟨(R u63 Z3031 63),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4134 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1499,(R (R Z5342 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6530,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3219,(R (R Z7508 u24 24) u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4432 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5659,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),(R (R (R Z6734 u24 24) u74 74) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3351,Z7608,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3372,Z7631,(R u1 Z7 1)⟩,⟨(R u18 (R Z885 u17 17) 18),Z4452,(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5694,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2636 113),Z6783,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3618,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u18 Z1083 18),(R Z4770 u90 90),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1990,Z6066,Z1990,Z1990⟩,⟨(R u127 Z2849 127),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z397,Z3814,Z397,Z397⟩,⟨Z1349,Z5143,Z1349,Z1349⟩,⟨Z2235,(R (R Z6350 u24 24) u88 88),Z2235,Z2235⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7321,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z684,Z4146,Z684,Z684⟩,⟨Z1504,(R (R Z5363 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6542,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3224,(R (R Z7513 u24 24) u88 88),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,Z7666,(R u65 Z32 65)⟩,⟨Z964,(R (R Z4516 u36 36) u100 100),Z964,Z964⟩,⟨(R Z1813 u100 100),(R (R Z5767 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2706 49),(R Z6895 u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3663,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1127 u82 82),(R Z4818 u90 90),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2039,Z6095,Z2039,Z2039⟩,⟨Z2897,(R (R (R Z7094 u24 24) u74 74) u88 88),Z2897,Z2897⟩⟩,⟨⟨(R Z455 u74 74),Z3854,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1390,Z5195,Z1390,Z1390⟩,⟨Z2319,(R (R Z6375 u24 24) u88 88),Z2319,Z2319⟩,⟨(R u124 (R Z3120 u108 108) 124),Z7379,(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R Z720 u74 74),Z4206,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1520,(R Z5423 u90 90),Z1520,Z1520⟩,⟨(R u49 Z2518 49),Z6602,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3248 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3501,Z7699,(R u1 Z90 1)⟩,⟨Z1005,(R (R Z4586 u36 36) u100 100),Z1005,Z1005⟩,⟨Z1911,Z5857,Z1911,Z1911⟩,⟨Z2768,(R (R (R Z6954 u24 24) u88 88) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u102 Z291 102),Z3703,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1181,Z4879,Z1181,Z1181⟩,⟨Z2095,(R Z6144 u74 74),Z2095,Z2095⟩,⟨Z2935,(R (R Z7123 u74 74) u108 108),Z2935,Z2935⟩⟩,⟨⟨(R u79 Z551 79),Z3907,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u124 Z1438 124),(R (R Z5248 u36 36) u100 100),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2358,(R (R Z6399 u24 24) u88 88),Z2358,Z2358⟩,⟨(R u127 Z3163 127),Z7423,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4294,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1552 u90 90),(R Z5520 u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2540 113),(R Z6636 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3264,(R (R Z7550 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3574,Z7797,(R Z162 u12 12)⟩,⟨Z1051,Z4696,Z1051,Z1051⟩,⟨(R u102 Z1965 102),Z5998,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u102 Z2796 102),Z6983,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3758,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1291,(R Z5103 u90 90),Z1291,Z1291⟩,⟨(R u106 Z2170 106),Z6256,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2990 u42 42),(R (R Z7293 u24 24) u88 88),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4012 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1481,Z5326,Z1481,Z1481⟩,⟨(R u106 Z2387 106),Z6448,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3202,(R (R Z7497 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4402 u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1648,(R Z5572 u90 90),Z1648,Z1648⟩,⟨(R u113 Z2573 113),(R Z6684 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3300 127),Z7569,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3378,Z7643,(R (R u1 Z18 1) u17 17)⟩,⟨(R u18 (R Z889 u17 17) 18),Z4466,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5713 u36 36) u100 100),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R (R Z2668 u36 36) u60 60),(R (R Z6796 u24 24) u88 88),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3633,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u18 Z1093 18),Z4781,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2004,Z6074,Z2004,Z2004⟩,⟨Z2859,(R (R (R Z7082 u24 24) u74 74) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z404 u88 88),Z3827,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1356,(R (R Z5151 u36 36) u100 100),Z1356,Z1356⟩,⟨(R Z2240 u108 108),(R (R Z6358 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3061 127),Z7335,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z691,Z4160,Z691,Z691⟩,⟨Z1508,(R (R Z5378 u36 36) u100 100),Z1508,Z1508⟩,⟨Z2478,Z6555,Z2478,Z2478⟩,⟨Z3228,(R (R (R Z7517 u24 24) u88 88) u108 108),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3458,Z7672,(R u18 (R u1 Z38 1) 18)⟩,⟨Z969,Z4542,Z969,Z969⟩,⟨Z1871,(R (R Z5778 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u113 Z2731 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z275,Z3670,Z275,Z275⟩,⟨Z1142,(R Z4825 u90 90),Z1142,Z1142⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z6114 u24 24) u74 74) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2907 u88 88),(R Z7101 u74 74),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3873,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1395,Z5204,Z1395,Z1395⟩,⟨Z2330,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2330,Z2330⟩,⟨Z3124,(R (R Z7400 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z726 15),Z4234,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1534,(R (R Z5444 u36 36) u100 100),Z1534,Z1534⟩,⟨(R u113 Z2527 113),Z6608,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3252 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3517,Z7714,(R u1 Z103 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4630,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u102 Z1953 102),Z5867,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2778 u38 38),(R (R Z6958 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z300,Z3726,Z300,Z300⟩,⟨Z1254,Z5062,Z1254,Z1254⟩,⟨(R Z2105 u42 42),(R Z6158 u74 74),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2947 113),(R Z7131 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z599 76),Z3943,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1452,(R (R Z5272 u36 36) u100 100),Z1452,Z1452⟩,⟨(R (R Z2373 u38 38) u42 42),Z6410,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3175,Z7437,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4330 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5532 u36 36) u90 90) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),Z6643,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3272 63),(R (R Z7555 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3582,Z7832,(R (R Z167 u12 12) u36 36)⟩,⟨Z1058,Z4710,Z1058,Z1058⟩,⟨(R u102 Z1969 102),(R Z6030 u74 74),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2801,Z6995,Z2801,Z2801⟩⟩,⟨⟨Z349,Z3763,Z349,Z349⟩,⟨(R u18 Z1297 18),(R Z5110 u90 90),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R Z6276 u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u106 Z2997 106),(R (R Z7308 u24 24) u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z646 79),Z4030,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1491,(R (R (R Z5330 u36 36) u90 90) u100 100),Z1491,Z1491⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6492,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3211,(R (R Z7501 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4410 u90 90),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1656 u88 88),(R Z5583 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2598 49),Z6703,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3320,Z7574,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3395,Z7652,(R u65 Z22 65)⟩,⟨Z935,Z4482,Z935,Z935⟩,⟨(R Z1786 u36 36),Z5746,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2680,(R (R Z6803 u24 24) u88 88),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z239 65),Z3641,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1100 u24 24),Z4791,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2016,Z6078,Z2016,Z2016⟩,⟨(R Z2881 u24 24),(R (R (R Z7086 u24 24) u74 74) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z414 1),Z3832,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,(R (R Z5156 u36 36) u100 100),Z1366,Z1366⟩,⟨(R (R (R (R Z2266 u12 12) u36 36) u42 42) u60 60),(R (R Z6363 u24 24) u88 88),(R (R (R (R Z2266 u12 12) u36 36) u42 42) u60 60),(R (R (R (R Z2266 u12 12) u36 36) u42 42) u60 60)⟩,⟨(R u124 Z3101 124),Z7343,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z705,Z4174,Z705,Z705⟩,⟨Z1512,Z5394,Z1512,Z1512⟩,⟨(R Z2503 u108 108),Z6570,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3235 63),(R (R Z7521 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,Z7683,(R u1 Z42 1)⟩,⟨(R u18 Z974 18),(R (R Z4568 u36 36) u100 100),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z1893 u38 38),(R (R Z5783 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2739 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3686,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1167,Z4855,Z1167,Z1167⟩,⟨Z2064,(R Z6120 u74 74),Z2064,Z2064⟩,⟨(R Z2911 u88 88),(R Z7107 u74 74),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z512,Z3877,Z512,Z512⟩,⟨(R (R Z1418 u12 12) u60 60),(R (R Z5212 u36 36) u100 100),(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨Z2342,(R (R Z6388 u24 24) u88 88),Z2342,Z2342⟩,⟨(R u63 Z3136 63),(R (R Z7404 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4258 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1541,(R (R Z5467 u36 36) u100 100),Z1541,Z1541⟩,⟨(R u113 Z2531 113),Z6616,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3528,(R Z7726 u108 108),(R u65 Z117 65)⟩,⟨Z1023,Z4638,Z1023,Z1023⟩,⟨(R u102 Z1957 102),(R Z5958 u74 74),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2787 102),Z6970,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3739,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1274,(R (R Z5078 u36 36) u100 100),Z1274,Z1274⟩,⟨(R u106 Z2112 106),(R Z6164 u74 74),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2956 113),(R (R Z7140 u74 74) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z3982,(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1465,Z5288,Z1465,Z1465⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6428,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3194,Z7470,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z757 79),(R Z4374 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5541 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6656 u108 108),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 Z3292 127),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3594,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1070,Z4726,Z1070,Z1070⟩,⟨(R u102 Z1973 102),(R (R Z6046 u24 24) u88 88),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u63 Z2824 63),Z7018,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z376 u24 24),Z3773,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u18 Z1303 18),Z5116,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2189,(R (R Z6294 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u106 Z3008 106),(R (R Z7312 u24 24) u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z657 79),Z4046,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1495,(R Z5337 u90 90),Z1495,Z1495⟩,⟨Z2401,(R Z6516 u108 108),Z2401,Z2401⟩,⟨Z3216,(R (R Z7505 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z793 79),Z4422,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5614 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),Z6721,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3326,Z7584,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3413,Z7660,(R u65 Z27 65)⟩,⟨Z950,Z4498,Z950,Z950⟩,⟨Z1791,(R (R Z5762 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u124 Z2688 124),Z6866,(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨Z258,Z3647,Z258,Z258⟩,⟨Z1122,(R (R Z4803 u36 36) u100 100),Z1122,Z1122⟩,⟨Z2028,Z6086,Z2028,Z2028⟩,⟨(R Z2885 u24 24),(R (R (R (R Z7090 u24 24) u74 74) u88 88) u108 108),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z447 65),Z3845,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,Z5187,Z1381,Z1381⟩,⟨Z2303,(R (R Z6368 u24 24) u88 88),Z2303,Z2303⟩,⟨(R u124 Z3112 124),Z7349,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨Z712,Z4188,Z712,Z712⟩,⟨Z1516,Z5412,Z1516,Z1516⟩,⟨(R u49 Z2510 49),Z6580,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3240 63),(R (R (R Z7526 u24 24) u88 88) u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3493,Z7691,(R u65 Z62 65)⟩,⟨(R u18 Z986 18),(R (R Z4576 u36 36) u100 100),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u102 Z1900 102),Z5825,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2750,(R (R Z6950 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u102 Z286 102),Z3696,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1176 u88 88),(R (R Z4863 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2072 102),(R Z6131 u74 74),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u49 Z2926 49),(R (R Z7113 u74 74) u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3882,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1428 76),(R Z5230 u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2347,(R (R Z6394 u24 24) u88 88),Z2347,Z2347⟩,⟨(R u127 Z3152 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4274 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1548 u90 90),(R (R Z5472 u36 36) u100 100),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2536 113),Z6630,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3260 127),(R (R Z7546 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3542,(R Z7754 u108 108),(R u65 Z128 65)⟩,⟨Z1037,Z4680,Z1037,Z1037⟩,⟨(R u102 Z1961 102),Z5986,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u102 Z2791 102),Z6976,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3746,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1285 u90 90),(R Z5088 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 Z2119 106),(R (R Z6238 u24 24) u88 88),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z2972,(R Z7157 u74 74),Z2972,Z2972⟩⟩,⟨⟨Z618,Z3998,Z618,Z618⟩,⟨Z1471,Z5315,Z1471,Z1471⟩,⟨(R u102 Z2383 102),Z6438,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3198,(R (R Z7491 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1629,(R (R (R Z5548 u36 36) u90 90) u100 100),Z1629,Z1629⟩,⟨(R u113 Z2568 113),Z6672,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7564 u24 24) u88 88),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3614,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1075,Z4764,Z1075,Z1075⟩,⟨Z1977,Z6054,Z1977,Z1977⟩,⟨(R u127 Z2840 127),Z7033,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z380,Z3799,Z380,Z380⟩,⟨Z1307,(R (R Z5128 u36 36) u100 100),Z1307,Z1307⟩,⟨Z2197,Z6322,Z2197,Z2197⟩,⟨(R u63 Z3036 63),(R (R Z7316 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z669,(R Z4136 u90 90),Z669,Z669⟩,⟨Z1500,Z5352,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6532,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3220,(R (R Z7509 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4438,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5662,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6738 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3352,Z7614,Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33774 ok33774)
