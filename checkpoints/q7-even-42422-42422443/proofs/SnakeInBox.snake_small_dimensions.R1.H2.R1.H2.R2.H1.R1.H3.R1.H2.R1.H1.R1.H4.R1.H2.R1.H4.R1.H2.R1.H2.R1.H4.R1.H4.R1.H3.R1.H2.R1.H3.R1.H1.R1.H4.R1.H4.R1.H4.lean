import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s16282 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8117369107938839773192) (lf 57349) (lf 57349)) (node (lf 532543) (lf 1098993765584830546) (lf 532543) (lf 532543)) (lf 136905641107641) (lf 1134992876326158364)) (node (node (lf 3422724115) (lf 1044936275599491084) (lf 3422724115) (lf 3422724115)) (lf 1728595) (lf 17249018049) (lf 1135043453861691432)) (node (node (lf 33537050976269) (lf 9002902902068126203924) (lf 33537050976269) (lf 33537050976269)) (lf 14832853149) (lf 3342663) (lf 9150666042126304673878)) (node (node (lf 1974447) (lf 891810590002561074) (lf 1974447) (lf 1974447)) (lf 16040943823) (lf 131948912214051) (lf 122610311200828))) (node (node (node (lf 1543577607) (lf 1044909887320457224) (lf 1543577607) (lf 1543577607)) (lf 680003) (lf 16846315707) (lf 864776895999770652)) (node (node (lf 1243039678052057092) (lf 990910671452045324) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 64327135158293) (lf 3260685) (lf 1116992771199762486)) (node (node (lf 1564833) (lf 6789203551122010554406) (lf 1564833) (lf 1564833)) (lf 1925351) (lf 3490139) (lf 122610042732556)) (node (node (lf 1466517) (lf 1044936275599523896) (lf 1466517) (lf 1466517)) (lf 7852679219) (lf 927820693310341136) (lf 1044957723190165586))) (node (node (node (lf 1187977) (lf 828743699054886924) (lf 1187977) (lf 1187977)) (lf 14564253833) (lf 139105000128732) (lf 9298239962830412316700)) (node (node (lf 10134659209) (lf 891794094777778196) (lf 10134659209) (lf 10134659209)) (lf 9076798001593970114710) (lf 3162411) (lf 9150666026733141884986)) (node (node (lf 4362346513) (lf 9003056034351061729318) (lf 4362346513) (lf 4362346513)) (lf 16577781959) (lf 3309929) (lf 122605479493652)) (node (node (lf 9076653869361651826838) (lf 990900775847247932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 13724936103172250681428) (lf 7600923328666862616592) (lf 74770817318920))) (node (node (node (lf 5301985295) (lf 120952453414924) (lf 5301985295) (lf 5301985295)) (lf 15772246155) (lf 1958079) (lf 1080969471201902632)) (node (node (lf 972878685320413320) (lf 828743699323617300) (lf 972878685320413320) (lf 972878685320413320)) (lf 121510733373595) (lf 3391803) (lf 9298276011418640646208)) (node (node (lf 126456052375686) (lf 1098997064119549994) (lf 126456052375686) (lf 126456052375686)) (lf 7315742763) (lf 3449251) (lf 1099000915765919782)) (node (node (lf 33539064487979) (lf 1044956066809086012) (lf 33539064487979) (lf 33539064487979)) (lf 16577880279) (lf 1116971880478834704) (lf 747672307753074696)))) (node (node (node (node (lf 90119) (lf 7305739390291907379208) (lf 90119) (lf 90119)) (node (lf 1581247) (lf 9003056061838852423768) (lf 1581247) (lf 1581247)) (lf 9187586568371679461560) (lf 6863008536317934354460)) (node (node (lf 10403094675) (lf 111055640952844) (lf 10403094675) (lf 10403094675)) (lf 102158438002440724053245970) (lf 3227907) (lf 9150512897748741242926)) (node (node (lf 85837127663781805736280084) (lf 8117513229723985657876) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1827031) (lf 3293515) (lf 1004384089891045384)) (node (node (lf 131954281660560) (lf 8117540267814424346674) (lf 131954281660560) (lf 131954281660560)) (lf 16040714415) (lf 6715317483540607893520) (lf 134155384815676))) (node (node (node (lf 10134560903) (lf 909801898767892488) (lf 10134560903) (lf 10134560903)) (lf 12027736550504854511682) (lf 2072701) (lf 9298023790048298139676)) (node (node (lf 1220755) (lf 120953527566348) (lf 1220755) (lf 1220755)) (lf 64327672045589) (lf 3195157) (lf 7600923351756606799930)) (node (node (lf 1564827) (lf 828753598149492774) (lf 1564827) (lf 1564827)) (lf 7315726437) (lf 3408225) (lf 134155384815628)) (node (node (lf 2007225) (lf 9002920936257845018680) (lf 2007225) (lf 2007225)) (lf 16443662547) (lf 1080943082922639376) (lf 122610042896472))) (node (node (node (lf 5033517067) (lf 81371108376588) (lf 5033517067) (lf 5033517067)) (lf 1908873) (lf 2105591) (lf 927841584031383592)) (node (node (lf 10805747849) (lf 1044916484390076436) (lf 10805747849) (lf 10805747849)) (lf 8120901719) (lf 3359023) (lf 8043708263219759530048)) (node (node (lf 1319057) (lf 990893079265738794) (lf 1319057) (lf 1319057)) (lf 1908841) (lf 3260781) (lf 1004400584578973734)) (node (node (lf 66524279136297) (lf 972888576092618812) (lf 66524279136297) (lf 66524279136297)) (lf 16712114419) (lf 8855301925681393827856) (lf 990866690986311688))) (node (node (node (lf 11745222795) (lf 828760191729549324) (lf 11745222795) (lf 11745222795)) (lf 5302214727) (lf 1056893) (lf 1080977167783411752)) (node (node (lf 10537361555) (lf 8560117993903508357140) (lf 10537361555) (lf 10537361555)) (lf 9224371956382669815962) (lf 3326269) (lf 1117005965339295822)) (node (node (lf 57728185999369) (lf 1099005860212703274) (lf 57728185999369) (lf 57728185999369)) (lf 1639371844329750628) (lf 3219847) (lf 14966161450)) (node (node (lf 94905178124558541550665754) (lf 1099005860212703292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16577650871) (lf 9298122862643030704144) (lf 747672312182259720)))) (node (node (node (node (lf 1138823) (lf 8560117987306438590472) (lf 1138823) (lf 1138823)) (node (lf 1581121) (lf 1098999263142969436) (lf 1581121) (lf 1581121)) (lf 8389615707) (lf 9150404801462079504412)) (node (node (lf 14161207443) (lf 7248248844) (lf 14161207443) (lf 14161207443)) (lf 119861130453138) (lf 3178761) (lf 9297996782744185028662)) (node (node (lf 120956816408724) (lf 9002983966861419020308) (lf 120956816408724) (lf 120956816408724)) (lf 843877) (lf 3162451) (lf 1099000913752653832)) (node (node (lf 12550856883) (lf 990889781804892210) (lf 12550856883) (lf 12550856883)) (lf 8657969261) (lf 702640712344371216) (lf 1044957722384859206))) (node (node (node (lf 13356032135) (lf 8560280116893024223240) (lf 13356032135) (lf 13356032135)) (lf 15503843527) (lf 68726792364093) (lf 9150512887853136592924)) (node (node (lf 1237127) (lf 134148204101644) (lf 1237127) (lf 1237127)) (lf 65426781003847) (lf 3391773) (lf 9298023806540972556346)) (node (node (lf 1826967) (lf 990883183661121574) (lf 1826967) (lf 1826967)) (lf 7047274567) (lf 3539297) (lf 801722101760671764)) (node (node (lf 31339772796967) (lf 9002983986652628320312) (lf 31339772796967) (lf 31339772796967)) (lf 16846315731) (lf 6863008529720864587792) (lf 1099000919389798492))) (node (node (node (lf 9887580933094851559428) (lf 990883183660941324) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 12175256455500754599946) (lf 2056439) (lf 864793387331960872)) (node (node (lf 14564139157) (lf 801722101559345172) (lf 14564139157) (lf 14564139157)) (lf 1777879) (lf 3227955) (lf 1080969471202066496)) (node (node (lf 417827) (lf 118753161871402) (lf 417827) (lf 417827)) (lf 13282196222757368004648) (lf 3482023) (lf 122606687060006)) (node (node (lf 1515703) (lf 972892974139195452) (lf 1515703) (lf 1515703)) (lf 8121147479) (lf 7896134284241535614992) (lf 666607514460258312))) (node (node (node (lf 13892968591) (lf 972875381952888844) (lf 13892968591) (lf 13892968591)) (lf 1071978770998050958) (lf 8658034753) (lf 136347495596072)) (node (node (lf 12550627475) (lf 909808493555843092) (lf 12550627475) (lf 12550627475)) (lf 6241869853) (lf 3440961) (lf 9150666037728258162766)) (node (node (lf 10994736881380117200906) (lf 8560118010396182773810) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 7584211051) (lf 3359103) (lf 1004423675128807474)) (node (node (lf 1126004372998078618) (lf 9003056051943247773766) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 66528306077785) (lf 9298239956233342550032) (lf 972852292208640008)))) (node (node (node (node (lf 872488965) (lf 909801896486076424) (lf 872488965) (lf 872488965)) (lf 11806492703664705568800) (lf 16980599019) (lf 8855274910680699322396)) (node (node (lf 7748434236364146507923) (lf 108858899480588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 64327403610195) (lf 3326217) (lf 9150449851752004452406)) (node (node (lf 10551816850932691550222) (lf 1098959680724369428) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 942183) (lf 3490135) (lf 122607894986764)) (node (node (lf 16308986035) (lf 891813885987225656) (lf 16308986035) (lf 16308986035)) (lf 140753663541480) (lf 783705503087001616) (lf 1044957722653294666))) (node (node (node (lf 9740061023700435124228) (lf 9003056017858387312648) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1035945575865442438) (lf 141304224719069) (lf 1116978477548601372)) (node (node (lf 14429642899) (lf 747678909252026388) (lf 14429642899) (lf 14429642899)) (lf 9076798002144061571270) (lf 3490079) (lf 1080966172667183162)) (node (node (lf 1318945) (lf 909818391442309158) (lf 1318945) (lf 1318945)) (lf 16577798375) (lf 3178857) (lf 1004418175557320724)) (node (node (lf 135802102669479) (lf 1044936275868319800) (lf 135802102669479) (lf 135802102669479)) (lf 2007157) (lf 7084387473004291375120) (lf 666607512983797768))) (node (node (node (lf 1206980094170578948) (lf 101158828195852) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 15772278987) (lf 2023663) (lf 927847081589604392)) (node (node (lf 972865490509791368) (lf 8117369114535909539860) (lf 972865490509791368) (lf 972865490509791368)) (lf 12765561280206010400794) (lf 3506487) (lf 8855419045659984740416)) (node (node (lf 127005875298439) (lf 1044943972181000234) (lf 127005875298439) (lf 127005875298439)) (lf 16712016103) (lf 3277173) (lf 1004423674323501094)) (node (node (lf 1581241) (lf 990910671452045372) (lf 1581241) (lf 1581241)) (lf 16712130803) (lf 9298086833846011674640) (lf 8117233999950018412552))) (node (node (node (lf 1140957193) (lf 1098976173398310924) (lf 1140957193) (lf 1140957193)) (lf 647185) (lf 17249050873) (lf 1080983764853276712)) (node (node (lf 14698373275) (lf 81371108704276) (lf 14698373275) (lf 14698373275)) (lf 6241820701) (lf 3162439) (lf 1135026961187029076)) (node (node (lf 16040452263) (lf 1044932977064640562) (lf 16040452263) (lf 16040452263)) (lf 7449731119) (lf 3539327) (lf 1004411580903374904)) (node (node (lf 68723570860061) (lf 9003056054142271029322) (lf 68723570860061) (lf 68723570860061)) (lf 66527500640313) (lf 864776894657396764) (lf 6789203534629336137736))))) (node (node (node (node (node (lf 90117) (lf 801715507710803976) (lf 90117) (lf 90117)) (node (lf 516155) (lf 990910672525819992) (lf 516155) (lf 516155)) (lf 9445854497302812360920) (lf 7600842270470639566876)) (node (node (lf 5570207763) (lf 101162317971468) (lf 5570207763) (lf 5570207763)) (lf 50033618231379) (lf 3162371) (lf 9150422825756193669166)) (node (node (lf 51129237020685) (lf 8560199058696801173524) (lf 51129237020685) (lf 51129237020685)) (lf 16980353181) (lf 3162443) (lf 9150666044325327929434)) (node (node (lf 1581201) (lf 9002902918560800620594) (lf 1581201) (lf 1581201)) (lf 16040943791) (lf 131948912214083) (lf 127550328660028))) (node (node (node (lf 2617319431) (lf 74774038937608) (lf 2617319431) (lf 2617319431)) (lf 1630279) (lf 16846250203) (lf 8043645193033766928412)) (node (node (lf 10182981046450943836164) (lf 118754504278028) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 64327672078421) (lf 3293453) (lf 8855401025763917086774)) (node (node (lf 1826977) (lf 8560090982201348735014) (lf 1826977) (lf 1826977)) (lf 1990887) (lf 3539291) (lf 122610311200780)) (node (node (lf 2007219) (lf 101162318004280) (lf 2007219) (lf 2007219)) (lf 7718199347) (lf 79170474672144) (lf 1099000918718709842))) (node (node (node (lf 2885787659) (lf 81367887151116) (lf 2885787659) (lf 2885787659)) (lf 15637995657) (lf 140754468896988) (lf 9298275991627431346204)) (node (node (lf 14563860629) (lf 909808493555695636) (lf 14563860629) (lf 14563860629)) (lf 1777753) (lf 3244331) (lf 9298239979323086733370)) (node (node (lf 270353) (lf 1098969576329019430) (lf 270353) (lf 270353)) (lf 16577781927) (lf 3178861) (lf 1099000914557960212)) (node (node (lf 1515577) (lf 1044943972181000252) (lf 1515577) (lf 1515577)) (lf 13724918087124272316500) (lf 864770298930003984) (lf 891787497707765768))) (node (node (node (lf 9731956875) (lf 127550328487948) (lf 9731956875) (lf 9731956875)) (lf 1053962173398212746) (lf 9445859000902036996286) (lf 1116998268757737512)) (node (node (lf 3959660571) (lf 7305739396888977145876) (lf 3959660571) (lf 3959660571)) (lf 9224371956933029675210) (lf 3178813) (lf 963883575726997582)) (node (node (lf 31338833174537) (lf 1044956066809085994) (lf 31338833174537) (lf 31338833174537)) (lf 7181262891) (lf 3506553) (lf 122608834625578)) (node (node (lf 67624059232307) (lf 120953527566396) (lf 67624059232307) (lf 67624059232307)) (lf 16577880247) (lf 1134986279256752144) (lf 6567788562548890320904)))) (node (node (node (node (lf 155655) (lf 7453313342881852227592) (lf 155655) (lf 155655)) (node (lf 1564859) (lf 1098997064119713880) (lf 1564859) (lf 1564859)) (lf 9445854497302006923448) (lf 7084369465202851627036)) (node (node (lf 12013707411) (lf 118753161871372) (lf 12013707411) (lf 12013707411)) (lf 133605361377491) (lf 3318163) (lf 9298086850338686091310)) (node (node (lf 85837127663781805736280076) (lf 9002956945263654748180) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1827023) (lf 3342667) (lf 1004393985495842824)) (node (node (lf 1466419) (lf 972875383295377458) (lf 1466419) (lf 1466419)) (lf 1974385) (lf 6862891436130552741904) (lf 1004418178912763974))) (node (node (node (lf 11208302727) (lf 9002956938666584981512) (lf 11208302727) (lf 11208302727)) (lf 12027736546106338197510) (lf 68727329366109) (lf 927827290783072284)) (node (node (lf 1286293) (lf 1098999263142838284) (lf 1286293) (lf 1286293)) (lf 1761367) (lf 3227925) (lf 864793388674187322)) (node (node (lf 1826971) (lf 9002839861568947552294) (lf 1826971) (lf 1826971)) (lf 7852597349) (lf 3440993) (lf 860278798225293332)) (node (node (lf 2007189) (lf 9002956965054864048184) (lf 2007189) (lf 2007189)) (lf 16443662515) (lf 1116971880478474256) (lf 1099000919121363032))) (node (node (node (lf 13624270987) (lf 1098959680723648524) (lf 13624270987) (lf 13624270987)) (lf 15638143113) (lf 2105583) (lf 100061195714600)) (node (node (lf 12416458901) (lf 81371108556820) (lf 12416458901) (lf 12416458901)) (lf 8120901717) (lf 3457327) (lf 8855365002464456196160)) (node (node (lf 1581217) (lf 1044936275599491114) (lf 1581217) (lf 1581217)) (lf 66528037642281) (lf 3309933) (lf 860288695038050342)) (node (node (lf 66524816023593) (lf 1044946171204288572) (lf 66524816023593) (lf 66524816023593)) (lf 16980549875) (lf 9150449830861283524624) (lf 1044909887320064008))) (node (node (node (lf 13892706443) (lf 97860561813516) (lf 13892706443) (lf 13892706443)) (lf 5302214671) (lf 8658067521) (lf 1117005965339246632)) (node (node (lf 10537361547) (lf 828743702544842772) (lf 10537361547) (lf 10537361547)) (lf 1810525) (lf 3350935) (lf 8855401038958056620110)) (node (node (lf 1333096278779019272) (lf 134148204101674) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 1639378441600868458) (lf 3391869) (lf 134155384815658)) (node (node (lf 94905178124558541550600218) (lf 134148204101692) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 2039929) (lf 8855419019271705673744) (lf 9002758780282980319240)))) (node (node (node (node (lf 1204359) (lf 828737105475076104) (lf 1204359) (lf 1204359)) (node (lf 11806492703664705601592) (lf 1099005860212736104) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 8389615675) (lf 9297978754052024352796)) (node (node (lf 12013756563) (lf 134148203708428) (lf 12013756563) (lf 12013756563)) (lf 133055269986450) (lf 3211529) (lf 7600923349557583544374)) (node (node (lf 120957017759892) (lf 990873289130475540) (lf 120957017759892) (lf 120957017759892)) (lf 876645) (lf 3359063) (lf 122605478772748)) (node (node (lf 12282388627) (lf 1044932977333436466) (lf 12282388627) (lf 12282388627)) (lf 13577380161132323242088) (lf 8855139796094808195088) (lf 122608834936902))) (node (node (node (lf 7305658333200028598407) (lf 990866692060708872) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 13893165191) (lf 114852675792889672658288700) (lf 9298086840443081441308)) (node (node (lf 1499287) (lf 6567788569145960087572) (lf 1499287) (lf 1499287)) (lf 47834326425623) (lf 3490077) (lf 7896134307331279798330)) (node (node (lf 1564815) (lf 1044926379994873894) (lf 1564815) (lf 1564815)) (lf 7047274535) (lf 3162467) (lf 105013293056020)) (node (node (lf 93696104730989123407855638) (lf 8560280143281303289912) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16846315699) (lf 7084369458605781860368) (lf 127558314983528))) (node (node (node (lf 9887580933094851559428) (lf 1044926379994693644) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 12175328513094792527882) (lf 2056431) (lf 1080966172666970152)) (node (node (lf 12416458889) (lf 7305712375291212873748) (lf 12416458889) (lf 12416458889)) (lf 16711885015) (lf 3309875) (lf 1116998268757901376)) (node (node (lf 1368103) (lf 120952453562410) (lf 1368103) (lf 1368103)) (lf 13282196226605860044840) (lf 3539313) (lf 1004411579695415334)) (node (node (lf 16711622839) (lf 990907372917112892) (lf 16711622839) (lf 16711622839)) (lf 8121147447) (lf 8043708236831480463376) (lf 6567707497755597504520))) (node (node (node (lf 1187857) (lf 990889780730806284) (lf 1187857) (lf 1187857)) (lf 1071978770998018190) (lf 1056881) (lf 138546787287080)) (node (node (lf 14698111123) (lf 945837291111677972) (lf 14698111123) (lf 14698111123)) (lf 51133398294557) (lf 3506497) (lf 9298239990318203011150)) (node (node (lf 1433647) (lf 9002839868166017318962) (lf 1433647) (lf 1433647)) (lf 7584211023) (lf 3383707) (lf 1044957721042681906)) (node (node (lf 137451705688218) (lf 1098987168515063878) (lf 137451705688218) (lf 137451705688218)) (lf 66528306077753) (lf 9298275985030361579536) (lf 1044909887320309768)))) (node (node (node (node (lf 1409359877) (lf 945830694041911304) (lf 1409359877) (lf 1409359877)) (lf 1153027620231119008) (lf 16980599003) (lf 9150422815860589019164)) (node (node (lf 1220629) (lf 1044946171204288524) (lf 1220629) (lf 1220629)) (lf 48933972369429) (lf 3178765) (lf 9298023804341949300790)) (node (node (lf 1319067) (lf 828753594659717158) (lf 1319067) (lf 1319067)) (lf 843811) (lf 3178841) (lf 122608834625548)) (node (node (lf 16308920467) (lf 909828284765143096) (lf 16308920467) (lf 16308920467)) (lf 1990771) (lf 819734300642836496) (lf 1099000918181838922))) (node (node (node (lf 1188972292932182022) (lf 1098953083654602760) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 1777863) (lf 1153060609606975708) (lf 1134992876326518812)) (node (node (lf 12282159239) (lf 801722100888190996) (lf 12282159239) (lf 12282159239)) (lf 8191327264458147414166) (lf 3522847) (lf 1135009369000935482)) (node (node (lf 2214830097) (lf 9002983976757023670310) (lf 2214830097) (lf 2214830097)) (lf 15638257863) (lf 3211625) (lf 1004421474092253204)) (node (node (lf 7010591510958326464662) (lf 9003056044246666379320) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 66528306159701) (lf 8855274904083629555728) (lf 747672307484426248))) (node (node (node (lf 1206980094371930116) (lf 108856349114380) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 13893197963) (lf 2023647) (lf 105558753935400)) (node (node (lf 972878685320429716) (lf 8560090972305744085012) (lf 972878685320429716) (lf 972878685320429716)) (lf 12765696388745191374874) (lf 3522871) (lf 9298140903429819285568)) (node (node (lf 100067236438150) (lf 1044946171204288554) (lf 100067236438150) (lf 100067236438150)) (lf 16712081641) (lf 3309941) (lf 105014501408806)) (node (node (lf 2039993) (lf 1044953867785797692) (lf 2039993) (lf 2039993)) (lf 16712130791) (lf 963849490866536464) (lf 8559955857719852957704))) (node (node (node (lf 2214731785) (lf 101159096745996) (lf 2214731785) (lf 2214731785)) (lf 7583948817) (lf 17249050865) (lf 1117012562409111592)) (node (node (lf 8043618171440365453450) (lf 1098959680723976212) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 8389369885) (lf 3211591) (lf 1117024657037197396)) (node (node (lf 1071961176664227982) (lf 97863783120946) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 16175194347) (lf 131948911853603) (lf 1004423675531460664)) (node (node (lf 68723839311901) (lf 8117540285406610391122) (lf 68723839311901) (lf 68723839311901)) (lf 113643749955258445950812216) (lf 85767544438812) (lf 801715504489578504))))) (node (node (node (node (node (lf 155653) (lf 9002812823478508863496) (lf 155653) (lf 155653)) (node (lf 516151) (lf 9003002018643323879512) (lf 516151) (lf 516151)) (lf 9445854497302812360888) (lf 783712102706954268)) (node (node (lf 5570453523) (lf 1098979471933243404) (lf 5570453523) (lf 5570453523)) (lf 63228026216531) (lf 3187075) (lf 8855301942174068244526)) (node (node (lf 51131384569877) (lf 909808495837659156) (lf 51131384569877) (lf 51131384569877)) (lf 138553297944732) (lf 3195211) (lf 9298276037806919712880)) (node (node (lf 1974465) (lf 8560199075189475590194) (lf 1974465) (lf 1974465)) (lf 16040911055) (lf 702640709391581200) (lf 127558314950716))) (node (node (node (lf 4764803079) (lf 1098953083654209544) (lf 4764803079) (lf 4764803079)) (lf 56630687948871) (lf 16846250171) (lf 8855301932278463594524)) (node (node (lf 1243039678521843716) (lf 1098997064119549964) (lf 1243039678521843716) (lf 1243039678521843716)) (lf 51133264076821) (lf 3326221) (lf 9298239977124063477814)) (node (node (lf 1269911) (lf 9002812839971183280166) (lf 1269911) (lf 1269911)) (lf 1990891) (lf 3318163) (lf 127558314950668)) (node (node (lf 16443138197) (lf 1098979471933276216) (lf 16443138197) (lf 16443138197)) (lf 16577896691) (lf 963849490866176016) (lf 1004423677678944344))) (node (node (node (lf 5033271307) (lf 909808493555515404) (lf 5033271307) (lf 5033271307)) (lf 1908953) (lf 14093889000144529899582) (lf 837769590141796392)) (node (node (lf 12416376969) (lf 972858889278406676) (lf 12416376969) (lf 12416376969)) (lf 5973401685) (lf 3309867) (lf 9298276008120105762874)) (node (node (lf 532513) (lf 1098976173398310954) (lf 532513) (lf 532513)) (lf 15503777959) (lf 3195245) (lf 105014500868134)) (node (node (lf 35737953558569) (lf 108858899480636) (lf 35737953558569) (lf 35737953558569)) (lf 13724936101522781798484) (lf 7896071233846752313360) (lf 909801896485683208))) (node (node (node (lf 9731956871) (lf 7248101388) (lf 9731956871) (lf 9731956871)) (lf 1810635) (lf 2105473) (lf 1135012667535654952)) (node (node (lf 6107144219) (lf 7969822183543728963604) (lf 6107144219) (lf 6107144219)) (lf 9224371956933029675162) (lf 3244349) (lf 981897974504915022)) (node (node (lf 57728185999399) (lf 1098999263142838314) (lf 57728185999399) (lf 57728185999399)) (lf 137454927306954) (lf 3539321) (lf 122609640030250)) (node (node (lf 67624059232299) (lf 1098999263142838332) (lf 67624059232299) (lf 67624059232299)) (lf 16577781975) (lf 8855401004873196158992) (lf 747672308961034248)))) (node (node (node (node (lf 155659) (lf 7969822176946659196936) (lf 155659) (lf 155659)) (node (lf 1564855) (lf 1044956067077619804) (lf 1564855) (lf 1564855)) (lf 9445854496202495295672) (lf 819740899725983772)) (node (node (lf 14161191059) (lf 120952453562380) (lf 14161191059) (lf 14161191059)) (lf 133605092909203) (lf 3326211) (lf 8855274924974350483510)) (node (node (lf 87971467575444) (lf 8117540251321749930004) (lf 87971467575444) (lf 87971467575444)) (lf 761945) (lf 3178833) (lf 1004411577682149384)) (node (node (lf 11289920813158002606098) (lf 9002983983354093436978) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 62129856946281) (lf 7084252365015470014480) (lf 1004421477447696454))) (node (node (node (lf 11208351879) (lf 972852293551194120) (lf 11208351879) (lf 11208351879)) (lf 12027736550504384708614) (lf 68727329366077) (lf 7896134290838605381660)) (node (node (lf 5838921751) (lf 127550597431308) (lf 5838921751) (lf 5838921751)) (lf 48934106587207) (lf 3277077) (lf 8855301948771138011194)) (node (node (lf 1237135) (lf 891803990382575654) (lf 1237135) (lf 1237135)) (lf 7852630117) (lf 3490145) (lf 1004393986301149204)) (node (node (lf 134152768077972) (lf 8560262128882793775160) (lf 134152768077972) (lf 134152768077972)) (lf 16577880275) (lf 1134986279256391696) (lf 1044957723861254236))) (node (node (node (lf 13624369291) (lf 828753594659684364) (lf 13624369291) (lf 13624369291)) (lf 127557845958792) (lf 2105567) (lf 1080963973643681832)) (node (node (lf 14563942549) (lf 1098959680723828756) (lf 14563942549) (lf 14563942549)) (lf 1549304248486510676) (lf 3522863) (lf 9150512907644345892928)) (node (node (lf 319523) (lf 1098979471933243434) (lf 319523) (lf 319523)) (lf 13282196226605860044900) (lf 3342701) (lf 1004403883113906214)) (node (node (lf 1405189058732695592) (lf 111057922768956) (lf 1405189058732695592) (lf 1405189058732695592)) (lf 16980582645) (lf 9298023783451228373008) (lf 74774038544392))) (node (node (node (lf 11745222791) (lf 891810587452260364) (lf 11745222791) (lf 11745222791)) (lf 1071978770998051014) (lf 8658034801) (lf 117653516222504)) (node (node (lf 12550643867) (lf 9002839851673342902292) (lf 12550643867) (lf 12550643867)) (lf 6241869909) (lf 3375425) (lf 9150548944137946316878)) (node (node (lf 1333122668064743462) (lf 7969822200036403380274) (lf 1333122668064743462) (lf 1333122668064743462)) (lf 1639378441399517284) (lf 3416479) (lf 1004411580500721714)) (node (node (lf 104466155454618) (lf 9002983994349209714758) (lf 104466155454618) (lf 104466155454618)) (lf 66528440295481) (lf 9298140877041540218896) (lf 828737101985300488)))) (node (node (node (node (lf 1204363) (lf 9002839845076273135624) (lf 1204363) (lf 1204363)) (lf 96718788228421268288241696) (lf 8255135803) (lf 7084387479601361141788)) (node (node (lf 14161240211) (lf 990900775847247884) (lf 14161240211) (lf 14161240211)) (lf 133055538421906) (lf 3227913) (lf 864791189650931766)) (node (node (lf 270359) (lf 1044916484659019796) (lf 270359) (lf 270359)) (lf 942181) (lf 3408215) (lf 105014500835340)) (node (node (lf 16308953267) (lf 9003056040948131495986) (lf 16308953267) (lf 16308953267)) (lf 16175194345) (lf 9150287701274697891856) (lf 1099000917913403462))) (node (node (node (lf 1122313) (lf 9003001974662858768392) (lf 1122313) (lf 1122313)) (lf 15503909063) (lf 114852675792889672121417788) (lf 981870486714220572)) (node (node (lf 1761431) (lf 747678906030800916) (lf 1761431) (lf 1761431)) (lf 12618104419557713788998) (lf 3522845) (lf 8855364999165921312826)) (node (node (lf 1826959) (lf 91266713354278) (lf 1826959) (lf 1826959)) (lf 6912794663) (lf 3309923) (lf 1004411578487455764)) (node (node (lf 93696104730989123407757334) (lf 990893080339775544) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16309182643) (lf 9150404794865009737744) (lf 1099005867393450088))) (node (node (node (lf 1206973497100812292) (lf 91266713174028) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 12175328519691862294538) (lf 2056415) (lf 1116994970222805032)) (node (node (lf 14564139145) (lf 7453286327881157722132) (lf 14564139145) (lf 14564139145)) (lf 2040025) (lf 3326259) (lf 1135012667535818816)) (node (node (lf 30239724216359) (lf 127550328635434) (lf 30239724216359) (lf 30239724216359)) (lf 13282196226605860028456) (lf 3178869) (lf 1004418176765280294)) (node (node (lf 12953526455) (lf 1044950569250865212) (lf 12953526455) (lf 12953526455)) (lf 7986798647) (lf 8855364976076177129488) (lf 6789068426640514777096))) (node (node (node (lf 1140973581) (lf 1044932977064558604) (lf 1140973581) (lf 1140973581)) (lf 8781650092016033906830) (lf 8657969217) (lf 1080981565829988392)) (node (node (lf 12550627467) (lf 972858889278554132) (lf 12550627467) (lf 12550627467)) (lf 68725718605853) (lf 3522881) (lf 1080981565829988436)) (node (node (lf 11142328850567594819598) (lf 972875381952970802) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 7584210991) (lf 3441023) (lf 122607492759602)) (node (node (lf 35738222026781) (lf 9002983996548232970314) (lf 35738222026781) (lf 35738222026781)) (lf 66528305946681) (lf 819740897712603164) (lf 74774038790152)))) (node (node (node (node (lf 1409392645) (lf 972852292208787464) (lf 1409392645) (lf 1409392645)) (lf 581699) (lf 16980598971) (lf 9297996768450533867548)) (node (node (lf 1243008891726479364) (lf 111057922768908) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 64327672045651) (lf 3195149) (lf 9150512902146787754038)) (node (node (lf 1319063) (lf 1044926379994726438) (lf 1319063) (lf 1319063)) (lf 942187) (lf 3359067) (lf 122609103093772)) (node (node (lf 1089973376620322962) (lf 972878680487854136) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 7986913395) (lf 837748699420753936) (lf 1004421478253002834))) (node (node (node (lf 1188972292932182020) (lf 81366679191564) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 1908935) (lf 140754468946164) (lf 9298140883638609985564)) (node (node (lf 14429642887) (lf 828743699055067156) (lf 14429642887) (lf 14429642887)) (lf 9076798002144061571222) (lf 3162407) (lf 9150548933142830039098)) (node (node (lf 4362346525) (lf 8560280133385698639910) (lf 4362346525) (lf 4362346525)) (lf 15638257831) (lf 3228009) (lf 1004423673115541524)) (node (node (lf 9076653869361651925158) (lf 1098979471933669432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 68727597867093) (lf 9150422809263519252496) (lf 801715503818178568))) (node (node (node (lf 3154255887) (lf 111055640805388) (lf 3154255887) (lf 3154255887)) (lf 15772377291) (lf 2023615) (lf 963875879145439272)) (node (node (lf 972878684649324680) (lf 801722104780570644) (lf 972878684649324680) (lf 972878684649324680)) (lf 12765696388745191309338) (lf 3326265) (lf 9150666030031676768320)) (node (node (lf 126456052433063) (lf 1098989367538040874) (lf 126456052433063) (lf 126456052433063)) (lf 136355549880550) (lf 3252619) (lf 122606687453222)) (node (node (lf 16711688377) (lf 118754504278076) (lf 16711688377) (lf 16711688377)) (lf 16712130775) (lf 981863889644453904) (lf 666607518889443336))) (node (node (node (lf 87970662170760) (lf 972878680487821324) (lf 87970662170760) (lf 87970662170760)) (lf 925713) (lf 17249050817) (lf 1117024657037197352)) (node (node (lf 15944730714125) (lf 7453376399873705295892) (lf 15944730714125) (lf 15944730714125)) (lf 68725718556701) (lf 3227975) (lf 1135039055815114836)) (node (node (lf 1581231) (lf 1098976173398392882) (lf 1581231) (lf 1581231)) (lf 16175194343) (lf 131948912074792) (lf 122608834625596)) (node (node (lf 1423205656064114716) (lf 9002984000946279481426) (lf 1423205656064114716) (lf 1423205656064114716)) (lf 113643491687329514818043960) (lf 1080949679992406044) (lf 7453286321284087955464))))) (node (node (node (node (node (lf 548869) (lf 828737102253850632) (lf 548869) (lf 548869)) (node (lf 516143) (lf 1044953868054364248) (lf 516143) (lf 516143)) (lf 9445854497302812229816) (lf 8855220867485170778140)) (node (node (lf 10134659219) (lf 108856349261836) (lf 10134659219) (lf 10134659219)) (lf 63228026183699) (lf 3219847) (lf 9150449847353957941294)) (node (node (lf 51131384569869) (lf 7969939277134040809492) (lf 51131384569869) (lf 51131384569869)) (lf 1827035) (lf 3244363) (lf 127558314950719)) (node (node (lf 1974417) (lf 909824988512075826) (lf 1974417) (lf 1974417)) (lf 16040911023) (lf 6420169578360718196752) (lf 14966161468))) (node (node (node (lf 4765048839) (lf 891787500258377736) (lf 4765048839) (lf 4765048839)) (lf 56630687883271) (lf 16846119099) (lf 9150449837458353291292)) (node (node (lf 10537312403) (lf 1044956066809085964) (lf 10537312403) (lf 10537312403)) (lf 64327403610133) (lf 3178773) (lf 9298276005921082507318)) (node (node (lf 1269903) (lf 828753594928267302) (lf 1269903) (lf 1269903)) (lf 16242262246) (lf 3375457) (lf 14966161420)) (node (node (lf 1515669) (lf 9002902921859335503928) (lf 1515669) (lf 1515669)) (lf 16846332147) (lf 981863889644093456) (lf 1044957723592818776))) (node (node (node (lf 5033385995) (lf 972858889278226444) (lf 5033385995) (lf 5033385995)) (lf 1777801) (lf 2105595) (lf 864791188308672552)) (node (node (lf 14564139159) (lf 990873288056324116) (lf 14564139159) (lf 14564139159)) (lf 66526426882133) (lf 3326251) (lf 927847081992372288)) (node (node (lf 1319069) (lf 972878680487821354) (lf 1319069) (lf 1319069)) (lf 9076870068535266164902) (lf 3244397) (lf 860285396503117862)) (node (node (lf 66524816023607) (lf 1098987168514752572) (lf 66524816023607) (lf 66524816023607)) (lf 13724936103172250566740) (lf 8043645186436697161744) (lf 972852292208394248))) (node (node (node (lf 13892722831) (lf 134148203560972) (lf 13892722831) (lf 13892722831)) (lf 1802442) (lf 8658067577) (lf 113255335444520)) (node (node (lf 6107389979) (lf 8117396136133673811988) (lf 6107389979) (lf 6107389979)) (lf 9224371956933029609626) (lf 3277117) (lf 1080977167783460942)) (node (node (lf 57727112241161) (lf 127550597431338) (lf 57727112241161) (lf 57727112241161)) (lf 13429788193594314408036) (lf 3187075) (lf 122610311200810)) (node (node (lf 67623924949035) (lf 127550597431356) (lf 67623924949035) (lf 67623924949035)) (lf 16577781943) (lf 9150548910053085855760) (lf 8117315064743311228936)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8117396129536604045320) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1564847) (lf 9003056064037875679324) (lf 1564847) (lf 1564847)) (lf 2056315) (lf 8855256896282189807644)) (node (node (lf 12013723795) (lf 127550328635404) (lf 12013723795) (lf 12013723795)) (lf 133055538446547) (lf 3350935) (lf 9150422830154240180278)) (node (node (lf 120957017759898) (lf 972858890620960788) (lf 120957017759898) (lf 120957017759898)) (lf 1585337443753328672) (lf 3211601) (lf 1044957718224109576)) (node (node (lf 11289920815357025861650) (lf 8560280139982768406578) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 7584194665) (lf 7600761199080276983824) (lf 1004423676470984774))) (node (node (node (lf 11208417415) (lf 9002983960264349253640) (lf 11208417415) (lf 11208417415)) (lf 14430101703) (lf 68727329235005) (lf 8855364982673246896156)) (node (node (lf 1237139) (lf 1099005860212703244) (lf 1237139) (lf 1237139)) (lf 48934106587159) (lf 3293461) (lf 9150449853951027707962)) (node (node (lf 1564823) (lf 972868784883204134) (lf 1564823) (lf 1564823)) (lf 1892455) (lf 3514795) (lf 122605478952980)) (node (node (lf 1499191) (lf 972878681830260792) (lf 1499191) (lf 1499191)) (lf 16577880243) (lf 9150368766067990708240) (lf 122610311331932))) (node (node (node (lf 111061010333835) (lf 91263491948556) (lf 111061010333835) (lf 111061010333835)) (lf 1663051) (lf 2105535) (lf 1135007169977434152)) (node (node (lf 14563844233) (lf 6789203541226405904404) (lf 14563844233) (lf 14563844233)) (lf 16711885015) (lf 3162419) (lf 9298086860234290741312)) (node (node (lf 352291) (lf 111055640952874) (lf 352291) (lf 352291)) (lf 13282160193960349040680) (lf 3285391) (lf 105014501015590)) (node (node (lf 12953526455) (lf 1098989367538040892) (lf 12953526455) (lf 12953526455)) (lf 138555110105330) (lf 927820693713305616) (lf 1098953083653816328))) (node (node (node (lf 13892706439) (lf 909824986230177804) (lf 13892706439) (lf 13892706439)) (lf 999912930287337614) (lf 1056889) (lf 131948912214056)) (node (node (lf 14698127515) (lf 891794094777925652) (lf 14698127515) (lf 14698127515)) (lf 8389369947) (lf 3408193) (lf 8855419053356566134862)) (node (node (lf 10994736874783047434250) (lf 8117396152626348228658) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 1639378441600868452) (lf 3539325) (lf 1004418177570586674)) (node (node (lf 137451705688242) (lf 1044943972449714246) (lf 137451705688242) (lf 137451705688242)) (lf 70926621122665) (lf 9150666003643397701648) (lf 74770817564680)))) (node (node (node (node (lf 9799024774) (lf 891787497708158984) (lf 9799024774) (lf 9799024774)) (lf 11806492703664705601568) (lf 16980599027) (lf 837755298235498524)) (node (node (lf 14161436819) (lf 1044943972181000204) (lf 14161436819) (lf 14161436819)) (lf 1089990970954113170) (lf 3293449) (lf 8855301946572114755638)) (node (node (lf 221199) (lf 9003056024455457079316) (lf 221199) (lf 221199)) (lf 876647) (lf 3424599) (lf 122606686879756)) (node (node (lf 12550824083) (lf 1098976173398786098) (lf 12550824083) (lf 12550824083)) (lf 17248952553) (lf 9297861653864642740240) (lf 1004421477716131914))) (node (node (node (lf 1188959098322862084) (lf 1044909887589253128) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 14430036103) (lf 139105067245789) (lf 1080949679992766492)) (node (node (lf 12282159251) (lf 8117315071340380995604) (lf 12282159251) (lf 12282159251)) (lf 12618104419557713788950) (lf 3440927) (lf 9298086856935755857978)) (node (node (lf 8191210140627507527822) (lf 891803992932794406) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 16040927463) (lf 3342691) (lf 1004413777510744084)) (node (node (lf 101717107859607) (lf 9003002001051137835064) (lf 101717107859607) (lf 101717107859607)) (lf 9224480056519836713138) (lf 9297978747454954586128) (lf 134155384815724))) (node (node (node (lf 1206980094371930122) (lf 1098969576328445964) (lf 1206980094371930122) (lf 1206980094371930122)) (lf 14698537163) (lf 2056383) (lf 1135009369000722472)) (node (node (lf 828750302433935496) (lf 7969795161945964691476) (lf 828750302433935496) (lf 828750302433935496)) (lf 1794139) (lf 3473719) (lf 8855401031261475225664)) (node (node (lf 88859811120682653817520134) (lf 134148203708458) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 16175145191) (lf 3228021) (lf 1004421475300212774)) (node (node (lf 16711622839) (lf 115455969345596) (lf 16711622839) (lf 16711622839)) (lf 7986667575) (lf 9150512881256066826256) (lf 666607515668217864))) (node (node (node (lf 1140973577) (lf 97863783038988) (lf 1140973577) (lf 1140973577)) (lf 925775) (lf 1056833) (lf 1117010363385823272)) (node (node (lf 14698111115) (lf 1044916484390223892) (lf 14698111115) (lf 14698111115)) (lf 8389369941) (lf 3547567) (lf 1080983764853276756)) (node (node (lf 11745419407) (lf 990889780730888242) (lf 11745419407) (lf 11745419407)) (lf 7449927727) (lf 3506559) (lf 1099000916571226162)) (node (node (lf 68723839311931) (lf 1044946171472969802) (lf 68723839311931) (lf 68723839311931)) (lf 70926621024313) (lf 837755296490520604) (lf 1098953083654062088)))) (node (node (node (node (lf 1105927) (lf 990866690986704904) (lf 1105927) (lf 1105927)) (lf 614467) (lf 16846315739) (lf 7600923335263932383260)) (node (node (lf 1243039678521843730) (lf 1098989367538040844) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 51132995624981) (lf 3244301) (lf 1080963973643927606)) (node (node (lf 1319055) (lf 91266713206822) (lf 1319055) (lf 1319055)) (lf 106994141370981130044981282) (lf 3391835) (lf 122609640030220)) (node (node (lf 1515699) (lf 990893079265771576) (lf 1515699) (lf 1515699)) (lf 7852679251) (lf 864770297587630096) (lf 1004423677276291154))) (node (node (node (lf 1122439) (lf 801722100888010764) (lf 1122439) (lf 1122439)) (lf 1630345) (lf 140754468946140) (lf 9150666010240467468316)) (node (node (lf 14429905047) (lf 81367887331348) (lf 14429905047) (lf 14429905047)) (lf 9076798002144061472918) (lf 3424553) (lf 9298140900131284402234)) (node (node (lf 270365) (lf 1044926380263669798) (lf 270365) (lf 270365)) (lf 16040911015) (lf 3260777) (lf 1044957719029415956)) (node (node (lf 9076653869361651925142) (lf 972886377069330492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 13724936103172250681444) (lf 9297996761853464100880) (lf 828737101985054728))) (node (node (node (lf 5301739535) (lf 118753161723916) (lf 5301739535) (lf 5301739535)) (lf 14698504331) (lf 1958111) (lf 981890277923356712)) (node (node (lf 972878685320429704) (lf 9002812830075578630164) (lf 972878685320429704) (lf 972878685320429704)) (lf 121510733439131) (lf 3359035) (lf 9298239982621621616704)) (node (node (lf 126455515504774) (lf 990910671452045354) (lf 126455515504774) (lf 126455515504774)) (lf 7315742795) (lf 3424633) (lf 1098983323579875366)) (node (node (lf 1531963) (lf 1098997064119550012) (lf 1531963) (lf 1531963)) (lf 16712130743) (lf 1080943082922999824) (lf 9002677715489687502856))) (node (node (node (lf 1204243) (lf 990893079265738764) (lf 1204243) (lf 1204243)) (lf 184725470298128) (lf 17249018097) (lf 1135039055815114792)) (node (node (lf 18143888187405) (lf 891794097328144404) (lf 18143888187405) (lf 18143888187405)) (lf 16980353243) (lf 3293511) (lf 1135043453861691476)) (node (node (lf 1433745) (lf 8560181060790966075442) (lf 1433745) (lf 1433745)) (lf 16175194319) (lf 1080977167783411747) (lf 122609640030268)) (node (node (lf 1423205656265465884) (lf 9003002015344788996178) (lf 1423205656265465884) (lf 1423205656265465884)) (lf 113643749955258445145505848) (lf 1116978477548240924) (lf 7969795155348894924808))))))
set_option maxRecDepth 524288 in
private def p16282 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x104c071820305f611a409f85270a52137c258855903d607a4084810b086a10cc2ae804306c20e8404083690a8614ec070831f02de06341ea83770a652b2e05981be9593047c09680d8955b00ac0af4a81867a057a531c46b042d297e093807c85bb039417a841105b9295e12d804e9483095c1384a35827a11d410b455389ea154a2bcc0e508222ab22bbc37902e915d620882da8ae704b406f45718ab214a2263c4c7097515b629985268ad70dfc139456986fe0e622b3c22f057d158623482fb061d1576219832d086904561e881148aa30834540452f8036295a292c46f14c50dbe00e836e8a430cb451a44f7865a2902267c20114bd08b61b184ce8433080410c4171829e05c20b7c14f02dd08a610e8228840b087411641b5840a06d20abc14d02ad05d6103817484a7087c129418f82a2063a10ac2010429084e100821285130884144422b843a08aa25bc4f7096d13d627b84f489b713dc26d44cd89ee133208cc52f023112ce29784b289d714bc290400f89d6003a274c4eb09d1129627584a4893313ac24c44d589d61352251c5250945132e2a884ca8a2f158428b45598ada15aa28fc56d0a3d13862b684e08a6715cc299451d8ae61472289c5730a25137e2b984de8a9f153c2ac44e78a9e139a283c55d0a0d13962ae84e4893f157424f450f8ad2143a18fc567063d120e2b384828a23159c28844458af2111229bc577088914d62ba84448a6715c4222431f8a660c7a25dc537063d12e629a831e823312e408c44b789760462246c4b70231003e246800e8913122400744838906003a0f4c20303d107ae10181ea84a3087c1284255843e095255dc14515751076105841c950b08245424a6f861229ba53ec1d914f9044e23b811294d30d8c5344a55876a2952249c21d09250226105808882f7083c0bd4275861609d2171c30705c509be185826e84db0c2c1364273861609ca0dec20d0379070610681c083df082c0f741ed841607b2160c30905810afe18482be857b0c2415e41bf841a06fa15cc30905710aee18482ba8437082410d42e9860e0ba2172c30705c90b9e18382e6957b075c55e4ab585a22ad2516c20d14592b1e2b6856b086512fe2b084be8a3314bc28c4a2394460632562c0ed02192b0e257855a958300b4036815e957f00c41a2823880db01b40348016957b08341ef80b3037d2aee23b830e942b03d450a4ab995560e6255bc1f505f22a6a55ac0b5153d2ace09e81f51563038c084411588de2abc141851d0a3e15cc2b685270a2a298c08a82b6896b11bc16582f90fb604fc298810909ee12d254dc14515352abe0738415155b0a0c16d441d883a07ba555c37d06f60c9a0ddc20d016606ea553c52b0abf15842af47db827e0be418747d990421f2c08087da8f732a9c3ec8105020e1ee23ecc7d902021f22554c33d06b92a9e3eb87c10206207a552c44908a210ea54ec3b515392a8e075810c954311ec21e4a9f86120f9411a82be953b025c1494a9b88ee0c3c5238216916f039414182d890a322dc4288101126107c610581f09533046c09280d6898f13ac2634a97824604c406b4a95811a0a52549c19d002e2a4607a81f2951f00ac0b04a8d860e0c241474a8b86860cfc231418d82a20632544c08d052527464e889d3048e0a6c4ec49d1854a0a7c082824713a12a1e1b0814f146d2a1623e821a9507150424bc525092d2a0605981c094ff0cf40ae4a7d8412052c10d41f3841607ca53dc20b083a07ca53cca7314ed0e1e1c38383064d0b3615682cc94ef053c021817094eb0d840a7804314ba05c4539c53b093529c62288447081529be05a82bc94db046c09280d894d7082c1d383ab03dd29a60a7804902e1299e08d812501bd12be29284ae94cb0e5c1ca846294330d1450c4a6385960c3a530c47d087d297e235821494bb010c51f4a5b865a10b41b644a781c2129a52cc30b061208e252bc2a70141133e024816e81c3159c26740678292019c03e40dd81ba04740704a55812e0a5a0d9c2050365044e100811294a704fc0a2861e899315cc2644133824204cc03e4a518a5212c62b684b0949f052c526c0b501bd292e20c8417064d29261ba815502e909c6185807104e1291e279852d8a5e14b2089c14504310446088811b022528de18f8a3706d9124e19a8027045910362b48492881310342248408948b10ac521c38f06252906215836c947f006403c8054947b0d845154a3b871e0cc41b48a39863e28de2a185670a6528d621582a9078928ce1af836894630d841b445478aba151a517c42d078928b61f480bf037d28ae1c78368945303240608136944f0a8404180a2895b153c25645038a06159c24d436f8206016a0dbc33d036e0dae017816086270dbc189836a944b23ec0d488e0811310940f740878112021c09b4a23899e159c2aa4271871209c2221c30b071209d2220c441088e110a284c30b04e113fe29284fe8983142426044f98ace140a242c48509f114ee2b384c089bb13ec282448f891e1372003c00700020cc41154487890e14ea27dc48709f5288624584c4943f0db428185098ace150a245c48b0a11134623683fa897b159c25e44c389a215742614a1d817202f400b40b7817602dc00b4a1b816202bc00b4a198062058250bc30704ae09c210bc201042d176e2f082c90bb52856227844703e5) (q (ReplayFast.packedGroup 6 0x12e60f084c28933177c2f582830bc912363c98abf0eb912260d58455089a0c1c200c43d01560c12143c14508ee08645238aba850b1cdc143821f008e100422f844d06120c1c18582690e820e64194835f071e2c242bf86ef0dd6141427c848b090e150c25c86e7069a0d9c1cd828507760fac2148a8d079e242a143c737008e1cd4244874106160c2455f872d047e1c240118167003201ec39c814d008a087c200832906be0a1c29c8b0c850f120c143831e89131cd411f8709008e117c09a844d02460c1c03e8741073201e41c785ea88030c24185833306621cb455f873487fb0c241858757157e1e3218dc30906161d8455f879485670c24185833306621d6455f878e8563078453442638abe14d2113c027066a08aa03dc309060e0a4454680130646296203bc5071611011e22f844d073201dc3d085d1008e0a0c1318799026a048c03d826904ee09e43c885df047e01f203dc13502460c2c373827d1672173a023c0770f42011c3da82630f32117c09a844d02460c1c185807b05420a6439f87a7019e08ec3c8839904d21bbc13e807d0ba501ee18583070dca117c22683990f0901de131879906120c1c1488a8d00260c8c52c8791169a0c1c184829100262a341918a590f22011c3da8b350e7e29543b98081074205443d9832d04c61e641af821f0ba2122c28384b9044e1c94022801d0911011e59f83b904c61e6410f85d10e0e117c226830b16961e9c123870f03561cfc54b80830036070c200823b07321e4415982b104d200945a7850b0a0a126427d8037045601cc03d80770636175c00783fd008e157c2464b4f96961e9c131879904761e445a6c2690f662c243924b4b8ba204c409182c3055a1e4411f81ab01b11e1613b86f684c70c2418387850f420c2c5a58263002a0a425a5c7850f420c9454647858f0a1c923d6c3070c760bc437c4785824604ac132810f0f6609943d68b4b0ba20c1c3c28431020e18ec141863c969709945a4c455089a10fa5a3c42b0c752d16184830714a92d0e56183c49677048c095810e8ba3117c226839906120c2c2e886eb167609e42f24b4188be11341cc4b3f96661e8259ec49f09292cee09a81231671174609a830902460c2c13b827d0ba22ce6020807c959f2b3c2194b37811a0a5a59ac309060e2cc2599c3a915192cc604682908e2f1c6c55f8716965f18ec31ac2ef0c690abe21382ae894f0bdc1de8525154e0fea050c08107420284253818e94bf046c52f44c3831e130c53b4b2d82020164595c0a3095a1282594c2a1010612b40504b278a920c4a592c4590731289e0808a269647106c1714b2180f2016a028c00900a12c7e0228054963b0d7c5154b09808a0d7c1294a2f86622c222adca2f0202156c2578a26963702d415d4af387d22bca50fc04506be287c1294b1981ea07b258bc00d031d1afe257809c8acb13d42b2461d8d7e0bc430e4b158a9e1522271c0e109c52c4e19283ce8d5707e43554a2f85420e7c5174b11841e08240c444f786c213da584c02516112c3e1988b0d871e0d3a585c03915060d3a584c2690455115e0f08456960f0cc41a744dd89ba094a57fc20f041204cc1cc8188841b2c0c26284a3160904a61068461089e0e640948aff041e0824099818889ff13fc25c475f86c6131c534475b810a120a350c1c50d411d3e02180548e970d8418f420d841a04a23a3c36304a51d1630a8ac30a5d185619583a10c290836106820f14fd1cae1ad840282132b84084471580920d8c12a46bb808a28fa358c1f503f61aea30ac3f1054e0f0a304c3a9079d133604b83b50339115e001800502e2130c0c74445899a1112105c0a115860f0a094c6b10e561c5422b820b089e0484094875b0e9e04343a281010c2a18243a581a9033e1d7c21e8747085a078430e46158e9e1d6c22b820b089e082430a81e10e8e068c3af843d085a18a2304c74f08ae082c2278609038a17dc0f081f70e8e2c1c30046098e9e115c105844f041a18240f081f70e8e184c583c1a308791ac622b820b089e083410481ab034e06843af874b0e8e1d3c3ad843d0e8a10b40f086910cae07143584b0580860162581c1e114ef0d8453b4b0187420f0a57fc20d041e2bf6015815a95f7080c209853295f313d422243b3851a0b021d7c3b3075d10d6209843480bf11a402f4af780c6019400b41e981c6104c0f441b587ae02b40da44db85f619ca0c9c4db0a6102de05b8017032606fa57acaf513720fd45094af587e20fe44de4847820a041c4234af3817e0b02578c3d107f503a6074810c95df0254048813695db076406b45ef8dd209e42f045d78bae17bc13c86f08baf09f413b85d695d70e24038827294af01ac52b41b3815a06ca270c4e109dd1a2605f82be8ae302d415f405f861e15c4219405d80be017434441b387ae06ca574c25f01ee0b9a573c257088e112c17381270a112b9605a856695ab082c56a42af81f207ca08cc4eb01ca104408c82af05b52b8e05980da8a53147c2944ae1896613ca0f5c0e303d529ee07480eb002d07ae0fc81ea81db03b453d4adf8892114421f4add86da2b6e252854c95b304440d5844095af0f842314ad5884207c41d7c3af08c52b4e24584b895a310940f94a6383f6298a1bbc1f906ed07ae20981ea959f15642774acd890e1512258c12d01ad0f5621382e886ef) (ReplayFast.packedGroup 6 0x11bc18747b3897e13c23d5c22f0bc9183601587868c0b18340aa86048f4f12942a683128c97071c325433f867e05721c9c3930edd1e863f981650fc11e763e581650f751e663cc883702ca1fa23ccc16902c624fa3c9ca5d14e61a222a9c92702ce26821c9c55307251e460a2813f0bf11d1e02487468f170a6c15289fe8f130a9c151829912111e1e19f815e81f70bfc07d4785801600da3bfc72f0cf91df650d80de8ef3009401189368ebb0ed43ae477586c2010c56e80548ee72bbc148476f88ea08621c9c47507251b161e684048c870474096807c856b0f4415a42db8822039417a82da8c37190c0fb81fb0c35190e32181f50d891db62c585cc8ed70494096804f14351da61de82cb05ee017a3b2c02702ad162e2c5858d03f216e23b1ca9f064d162e0fb81fb0b1515962b28af08c470bbc311476188a61d54555475f85a22b923aec09705291d460c8875103e11d6611980328eaf064458c46b783ea1ada356c6df0c4a07e435646db8c520bc436d475587962a823a9c2d10ae11c0e17c87028e9b286c3a680168ea304940df474d8152035a3a4c1d10e91138e27181fc817706fc0de80bb02bd0cde19b835c8ba70e142e943fb88ce0ef41fd474b876a0c9a3a4c1951595105620a80e705b51d0650e82be8e7f04fc2c642e785fe0b9a15bc191145902b605682b68e7711bc33e473988d20bdc187473785f607ec38142e385ce0b8c079829280b7009402d8b06838310c421689b6817f02fc0e044cf827a07ec26744b58a3e13ba071c0e309691cd60e486968e5f19840e3864c8b4316a413b85a08e5b0bfc21d47258062057a365c2790d95129e1e984a68e072aec523870280b72a0c01c405787e6282a001c05b0006015a131c26307fd063e1d08081031d1c66040855a8e2f087c3af466d87c219b2159c0430565129e23384a68e2700645904711865228aa08ac2c902291c3e1948b0e8e1b0ca458e457982962bb2179c2f30af11c2e17988b68e13081c52443b387c20eca0f4c1f903d11c1e09e8a62845b053c116470388ee084a372c47d14f91a26021836102dd19b650e8017046e0afa2f5c25b00d609ba2f2c3e90d11175619b833908c5129e16584a683a7074c0ae45d387020c9a2bfc3ab079d156e1d0818c8aab0e3c13482ad0dd514d60ea80da89870b2433643c38cce09dc33743bb8dce09e42ef40a181020e84511861480f70284123809b00f60c6e09881230352036a03dc45f014211341a4824706360e64132807b043a14d422d830b08060f0c19582a70f2e1c843d48269071e0d7c58486f1077615fc56943c38f361ca426187b686370c6c59983c30f620a9c3d243c385520a943d5431b86360a9414f879c86371e7c14d87a48143155403d809b06360f0c150855b0f3e02843ac455b81361154226812302560c1c086848d887a0c121e1c45f026a1134091830b06921c443d882650e5201f43cd87b7073201e4134838f0ba90c6e04d82a9053e1d843d180a1951a0c8c3868a9680f701ec194848c80f70d241e1807b014217443a9809b152e06a418d82a10e062a34191870c814301ec1a485d1078617ac00d809b152e1df40d4819f06361b9438380a080f70d242e8807b06360f0c2aac09b03522a5a03dc07b0e060f0c2f583490ba2006c24685d30ab61552246c309061612322aac30906161c221e1c23f0efa08fc1e183490ba60a1400e810103461b943c9820d0ec50f0e11f83c287fb0c2c02085ee87870c6c1e185e5069217440cf86e501020e843be80d507fa18542aa80e1031e1c1e0f0876287870d242e8809b06360cac0e183f3035a2d143818221073e0a841e185550a6a1d8c24c87928ddf0a841e146e586120c2c383453586620ccc1a486ef0dca0ff406a85eb0ba2006c19883330e160c6c19786e507fa08ec3a986ef0efa1c3438185350a9612bc51385d28e1b0c241838291002607440b045358e160cc4199831b0dca0ff418b823b0efa296c29a46e586921744198833305861bbc197809b0262048c06c81d1047e1b92385c1a90ddd1c263be8abf0ea11bbe198833306921bbc14285d28e0f1db455f87488ddf04c409186ef0136036a381c30906161d5455f878a8ddf0d242e8824701362a5a372ca8f0ea5187604d85d08bd70c24185870d157e1c2a2f2c30906161de455f874c8ba70c2418587168ba30a1438981a70e321c9c023844d08b606ac202838f03561ca402383f308be11341cc8b350e3e0c2418387030e020a0c37d4499829e0ca43a542b3820e0162142c28504ca0acc2e9873b0e5e174439e84990e8613dc2a58247094629743844499808e174415985d30e76117c09a844d02462ccc39c824707321c2403e838f00f212622e9c28504ca0acc186873c8567174414281ab166a011c22f8455089a048c095830704ca10ec1cc81a103e6043c2f585e5029e0d84159877f0f3e1dbc21681e10c390ace1948221073e174c52d842d0a9228dc2a782b3053a0f122e9c5d30f0117ae3b587a30f121ddc1d184b9810a12e22f2c7650ece174e215829d071e1bf22e8c2850e8209943d7876908aa1134091812b060e06ac3db843b034207cc3c3810f0eea0784217861c8a6b0c2418583330662123224cc309060e1262113c269044d141e252805489870ca418d8b1d091309a42a184f916110a1613384890509))) (q (q (ReplayFast.packedGroup 6 0x1ec3c687a90e421e5c1348b0909f2150c1af81230e220924023407b8246092403d808305320a140958123089a116c023840307e20ff2041c07b0522043c1328123047e04ac22f844d06120c2c3ca87b70f360ab41348249008e0e641c786ea80f70a440878265024608fc09583070f2a1edc394879b0f4608741348045166a2d1458481310e861ddc12480830a1600740a88047001e009c03d4307850a04ac091844d08b6092402385d108060fc415383fc850b091c091424b866a0c7a098c2c302461134184845b06161b8c164842307f901de113826900ee13f2095c1230522043c1248b33048e08fc1328047168204ac142809b063504ae184830b0e421c9c38e871f0aaa1c6a091c1230522043c22a844d060e10040958123891a011c3a881230356092a091c7510262048c06f461d8396186a246c7510692187454b412b824604ac086848c8ea3048c0d3812b021a06a4246c291021e1154226830709191a861908aac8c6b0ab424945ed83961a82148c29105d62d22148c5ed0c6a0a443d6463585da0c1c17c82f70c790a462f6830705f618d2125c1310246092c06b408386120c1c03f808305221e8a2f6c2eb16750e162ee82f70bd90e0616587da839f1164225838507022b8c203411d839e29ec3a881bf088e0472571c3c9064d1cb620d872c896b0bd425a40d994360362570c359064d2b3e0a38a99021915d654d865c80df01bc00b44b581ca15d425a84ce89ff13fc11543558066005a1a9c45908961012053c0a7159d0c461aa831106a5145628a80ac95bb297456d836895b32b341a64aaf88d62aba173c41b05cd28d60ea8a348e4b11dc3924717829e1c5a3c5c2a70f151d66037875895af05cc0c4411d823a086a01dc0b5007515de23f85768edf11ec1cc414182821dba557c1f70889145628a8aae95a70e0c0bd4acf82922ae657b807c94f711442248a7b03e12ac623f835b1571130e16584c2842711ac56782128ce717ec32d87370ce51cae52f810c87af11fc39540ad87ae02b254fc1f303391b1623c86c4951b2cf401b4749882605143a440ad850602b2288c1f915610e8e0a382cd821a0a2609280da810b0b341568085074614441444a85828e02ac56244e188f20f3421e41098212111208cc201023213cc3834433882211ac21941e989c207a2541c8e5034225b253ec451088e101a3b2c3350ec914a6228843c85e70bec09f8469058a0bcc294830e94f7046c10d4a07816a0b4415d443583f210d23b4c37f04d9110e038844283af075c571474983ee1da2361c6630caa07dc34046ad8c6e1b4439b86fc8cef111c1db46198d5a19dc30c81fb0d8519de0fa87488cd309e4334440b8a8e0c4a146c4590896102a02bc057140d01a61078069009a04da11ac2cb058a19da05cc23501720af4146832694e7167c0e3859a94df277c0d588f494d3078458b817094c702d41ee82d305790dae059836a80170e840054a358296242a3d8c3b105291ebe1f481d1157a0f3c0d647a588a207ba1ffc2c707fd1e7e0c88abc8f1f07d451a448186da130453441dd890207723c0c30915ad082e1cf808304151dee090812f01b11dc60e581128ecf0f34204473d8eba2bca391c3bd0d3518ae190835c8bd317941a280be8a1f29ec0864351803a040402c418d879a143a0abc36106d9002e19981b102ca0d4429c84bd01c2055c005818c821f043c2e880470f5e1e043b38723044b04041b0801d0e2204d656d8b04821f09143d2810f089a115421f87810e461ebc3b383610086053c11e878f026a0c2409182250bd210b43d88b3303561e7c39e829b003a1dc22f4c24904f201f42f44225843a0894156879f16661ec4531832d085a28da087c1230256043c3c0872306120c2c3bd873d020218b41228a6f0c551dee11e878f089a0c2422d830b0356091459a81a70f621e943cf877b080e0ab41fa86ec94df0b143d24483829e010c24147718ee22cb43c04771810602043b84a6387420e7c3b8c771168a1e7a079c0f30131017e17d813f00bd147e1ee82b88a2b147c28a4a5585a229ba07bc0f714a9109e0d181f081f303e41ea8a9d084d15be07c84268acf15bc27a8216884f109c0f842cf87ba0b3c2b3428b85160af252cc22f0ebe11641364a5581e6005a287c4790847076c203421595c20852118c231070a09ca1eac0f907a9107e20f8423064d0ce619c83e1064d14162878504949311fc1cc451b80f200e2288c5110a35291e046801694570fe41aa430386061102513c2df052a0a441f0857094470d7c12a4039803200e201dc2d3007527fe1f282be87630ec41d6846285830f8423183b10581159619e8160874b0e9c1d28462843305042388565043115de1ad839887b701842bb43d987b60f64193493f88f207760a581dd0435140e58f8503161124de1ac8a4a924f08bc575403d86262b6c001403b87ba0afa000c03d000200ea222c141042d05d61038379088a05d2485c0b301ad24261d4828e916f114c22383988fc3106c3f086e50b8d1fa60a58a848fc31f2c10881888f97114c2238399014b0d5c525409f814a001404f45f783ee17da354c61f0d5207e436747558bf219940fc86508e9307dc320472588e611a436f411585da045220bc4170ea90fa61f18748817f0fa405f4345868a1c921d9c0b907651eee1818ad88f6b) (ReplayFast.packedGroup 6 0xbec2ff46138d221a6c0fa86128c070fc41df437386e60dd4354860303f61a2a2e0c27704fa1702037c06b00dd28761f883148d4f026455c458f84ee163a308c6110d4e07e43474213809e28720fbc1f7042528f608088a68f4b128c3d24a2b85a60622514c3091511110e221818887cb05ec0c443a588920f920cec42103da0e1c0ce4197832e0e921f2c45108b20f923d2cb0500b201144a7445d88a2116422e83e4888701c450c84428847108c266479183221e943c847e782ca05a43f345f5883e0ba22f6c5fb0be9048e2f681228bf717ec0e581c50c211926324866a944f0d841af894e8067286c019491d83e607bc0d08a9887cf0f9c2a847238baa185c31381cb03921c8a3cec0ab159d197e17c82868cbb18744264137826e1e72328c65f0cc6197408a865084170fcc195820a907307044de842f13691b3e2e682790d9d1fae41c81650fd504c60988a48873311ec1cc47a18f4205a40b1891c92c7085418381ac8e372a4438d81ee91e3292c55048818c2e0b2c313484d84f21aa22f3c6e30bcd1bb62ed86e384f21b8c16582c50dd9176e2ed85e785960b142f346e38bde09e416486e286ab013c3b583548fb70d8456e46278c36189a097c0b50bca27fc0b04121824204bc06f4573823e15ca3dbca730b5508de11b803286ef0ddc1c04071871201c40bd479d95a20c9a1e0c3c10f3a05a40b18852878f02ec53f43c191021efc0b3884c833b049c0bd408f811e067218ac3c7062a0f023d8c5e902b60d140ae80bd13fd1d5e2e9826c8dc309f42d546d58baa18643d8834b0c4d18f617c82f70c79189e31386af03f21b82358c75701e207b2355c01d0419100e1e6840309c1185e35886170d561b523d9c6970cc2055434247b18baa18641a5861a8ec327741c789da8c43188430c46b18d62185a1ccc76107311eb630c827d0b15024e04985d984ee09f42ec47a984be005a31cc6390d5a0d2c33947a386422a3c5694621850e18823aac8bf116a23bc26e88f08d6f07ec35b460386ea0dcc3014741811e2a4a313c61b0c4d1bce07282d88adf15bc18246d381ee0ba22f8c41f05c9142622c8508812717c413c86f2811f023c049437d86fa0d1a364c66f04fa168a34cc3610aa91a564508101121900f621881070079100e228844708050ede22c8453076e174a317c32306b9188613b86a88c2f185c31d81f70c41164e31782790b2516862d0866904fa1682343c5d304e5196e0e585d68caf277c47a82a913b1182e1948a3c84170a84105456180c601f2210c4210c150e0609f856085eb11bc1c0412982a604a2084c13b0211046617a81188cab05a45154095812a289a2f6c5ed0d2a0724369464b83a2154226cc3ab09b1191654482e8824719c4325865a8127024c091460b833207ba23fcb1f15b628ca202c47f080917ee31381c90c1517de05480da8bab17dc2ea45f98ca219140e386548bef1d540fd81f50cad175630085f70bf114660cb81ec87672aac1d944db8d0e055434c43ff87a20ffa1f2c3e5025510fe23d843e89b30ea404c44d789ae20840b1893289af05a40b287e4899711443a0437b8152005a1a9c4d50a9904c61bd837d15c60d4a094c12902610f6e19585d482eb136c2fd406180c205d20dac1b509b2135c28c84cb015a0f6c364479183221cba332c2f905ee1802323c7910c8e199425386628cb30c1c1e746398c721b4a324c649038e19622fac5ff0bea071c2fc479b889e11841cc4797919225a415489628c7b0bb431e479588922c922eac1670ba91e3619183ce8417006c105450584d209fc282874689bb0d8c024826909ba089a043ca1b002e021c06d478184d22c24282827e8eef24d4411816713cd193e3278665038e1a023b9c1490e99016e00c805a8ebb0f9c0df466d87ce2b2a1d9c365064d02e633680b907651096212842115c11d4622c844b080d1d0e22e812f057d1d061b283388a131144284462385f6188a284c36507cd130e12d8508821f130c0874737805e056a171c2e3051d1cd605880328e5f074456543e58f020f9419346ff8b22170c39b85e2870b0e1417682ef0bc518e631c87370dfd173e13b85ce80af2bd402b43e787ce0f8c193471f8e3e1cbc4f483f513b51cbe1f983f913bd1ca60a3810c8e4f2d0c051472181860334091471f934a26841f8899c80170fcc195800a8d8b138422886c4814b11ec052843c8ba31744447471d88f210f238dc197002d1bae06980c5024517560118333161517461f988928aab29e43a744fd824e04b404c44b188f210ee525843a891b139c25042bb943a0aea025c04d00960a42241c74f0906126a240c01d1656000a231c4310625117e1b0848088b709a4281445581ee097c02740f581ea03c60788016889b047c2584423855e1d72200c07910490ff63d9811287630ce43a0411d832204721d7c72f03961cd21d2c38705a701b40bd402f805e00b409140bf817e2a72034c3dd05a6101a02fc41303f2017a023c04700d10c6e02387b08617011c3b942c1808e0b02184c04707610c1e02383a48523011c5144285808e175211ac04714c9085602383ae826f011c56a4131808e2a2a043c047010d04ae02384628247011c09b410f846a19c2041c13d03ea0854559400d83960b2c1434005801a001402a407b862e094a023c285024608fc148810f04ca)) (q (ReplayFast.packedGroup 6 0x8c0b3803881fb0c8c1f4816080430a0408180ff020203f400c895513ce1e0c4f0804304ca272c03c8a3f14ea140c24d849d04d613e42068a23082a148c25b8021006d014600c809d095612a424f840d00a200da05cc32501710886110838284ef00ac13b4145828a003c2df420f841e1d02214c4290f59123e03986e288ab004422a445b8656180a22bca590ebe096422e4453864e09741d9436584b20d92211c58f07c621fc08088e688331164228826506c910162c5827d0c31100e215810a86e71e2c150422586e609243ef823d12020094425822511990f6e1c782690e1a100c2a2437386e60f6c3ef43739232245c425837311da233420c89010476101220cc169004a00e21b9c1c306e6289446681e114e9101601a80dc88070cc427d848704520b241a643db8492245c48c838f0492245c48c832911f623344258247047e2444480860b0662150c2a2853b090e2c0c1a6837307f223b2115c07907b501ee27c8485004a09a403d822a84eb0edc13a438382a21d6a0decabf037906d61c181b4878714245654209841e08241d2c00f03110e4e41c89a5133e10ac4d143738352067c0604371813e2b0c580434f828e0b5455180e9828e1ca4074873f14d90b360a382d5059908062d885a0832b003c1f2416f86c228e4518415f832a02ea004c009003e05bc0b9815e80ff1144224812900fd071e1cf86ee81bf0f3406f86c4828311d410081c707a62be40a04117822e100a15cc37114b5074e1d282b8825b047c09680da833b0cf40e98aa8818321e40608805033a2514112c07900320736546874e807301e452e8b3d00710676060880510f2265c0128023130624941a281730f262512060c00f049226541128973069e033c4c683f908120304055897d039a265c43c8945033a05f43508afd124a05942d7827d0cf90676194818902e61a2429d854302ae10a436a819d005603c21a7c2250359073611281ad049208940c2838b132e21e44ca83290302251451885430a9a14ec2478a77039a07d63ca8404839b25f411289730156033c06086a10bda263457e81f507f2249426d81cc844b089440281a711be25f443c8101051f006c03c871309421274256840d0f0a0272112c997049226544be81a711be21e4112894484ef07440ad41e986520d3c5668a30837300bc2b241b588320d920bfc4490a51045e49b84e082172c1456d815680eb045c03a810a82e30e840408726829311cc39d4133839e09ca06fc9370e3903661b08170818f07a4383409185262a2404880da817f02fc21140a7824e1b6a03fc1b902b901f6143866080cf112433b40418082211c34a404191ea222c08189d8801f010400740658896114c21e400f801e029c00781490e55018e05785f6801f0104007814900c6190c06f4063801e05242b081a701b1003e0208133001e01040a4807d00c601943b9400f830601040a48ab900fe0b440338a5f02fe08ec12280c701a2070c16a82c3030e06a435381d1033e146439b800f088206d430c86d506e609dc3548a53050e1adc1c984310c6506d62208647109e24c43bb81b5126623dc4f48691055218120dac639071e0be417b8640801f061c03982eb04ca0f0c328862105d601cc21482ff051e0e6c0da800f08ae232443187f312b6256400d845a88af115c44d889709ba214a22bc36108ae1dd42aa832d13f1115e00e845711b515561b085550a060784134897e836b061c0398665071e0a1c41886850dae1a5c3d981b48ccb1fd433986651132137442a46739052059c49c466586c6199400e801908ae1f4a332c363043e120c2aa877903c2200a328c84f0eee1d5400e8a270ca21c442a584a314f519464e589c304d229e21e1c2eb0786191c17f82870ca1191e33986650ce60a1c323473d8e7a28b220ec031002d003e41b89ef004a259c4f7899313ee20dc48a814f043a02041b1804904d2006c007850b04a503ee220841d01f520c636382770da104ae17484530255130626086888fcf1f9c4188163127924c64f0881f02ce24c253dc74f163e253a53cc84f0a06272a48fc5090e5d1a860dd86a10eb91a9e52f819f0d4d1b6e096809900dd16be2da891f0b5d188e31186da923f05542d547f592ce247c0b387f4909f213c44746cb8d6e18b22e0c5c104fa1b2a427c7c102ce213a2cbc63304f2165a119c013046529ce04983bd077505665338573009d02de0ac80b694cb182404c46b58f1a18242fa40f183da2c64078434794da1ca2095c12b068e107a346c6b5060913f60bd84fd05a5191637485e104f61bea27fc41f0c89132e10e84fe827b11642654119827a046202bc1c300ad173e31e8b2e83371d5c137819b00dd0eee1dd827d0b9d0e261c485b1898608ce1198a488b271a3413e85b08427049409682128333164c13e81988b1f0f8c0838105108106662c78592832f06640cb4a4b8896086a1f1c8e1133e040c43d4297857e0a5a05dc32307c602ea3b6c03f0a1d1cfe01f801688bb112422e45bf82861cfa2d9c1cb039216ca2c5c76d0b1616fc0fa859693f7223403c881e88031004449490d86c61552150c90d140a0a844fd42bb811a0aea524c06f04e51ad607b85f48987005c03784c28b8317042e44339867215c20f8c42503e100ce01980168d3709f413c86b48d23040c08388f682eb19940ba468b8d02) (ReplayFast.packedGroup 6 0x67c0d480c1010202940d382eb08621104088863b04960e3c457820d0f2d092e00d83130d7e152a113c1a9001a20ec412819f018200f43e7801d020208343fb4221841a25a206cc38f0f4e1c4a024c1e1009203620f2c9c1043a0094241895283bf077c08281011151077e448810313c506de21683a1078a102c2ab419d82a228da0bfc97b020221da0bbc9e1141e10b4506416f82de0414081888e82df28f44f0416b84260afc4ff84510765029611e824502fe0e5c1ca8177001a06a40d3816b014a0d5c0b782670ef606740db416f86ae06a4052835b033e07b40c28397072a003401e81a704ca05bc20f845305ca1dec184416f822205bc440830d13f506de3948304833b17d420f830908a505ae0bb81a70e5205fc1ab81a9014a0d6c0cf817703da06141cb8395030e0e2c01e81a70386162c0b585db033905ae0e187430ae22c6c05a8281058211440c383270832114c0b585910b86178c25a85dc833b1bfc4a889bf02d6141413289c882ff07640bf81db155105fe0068245034e076c19b800f15920f920b7c11102de010400d85cf13b2280c4508989041a257a0bbc00d034e0914536416f903a1ffc417882d00461fc206ac8a9085a22aa006c1d90019034e1b9878b05520a7c4fe40c5820a0404455400d834e034c3b6824903b6035401e819f035200fc0628265088203c40b786270baa185c4408041001a03044b088a50d56282a006c2a9077a0034314416f888205ac0b789d90082277c5a389dc82df05bc18689e313c225dc4a9860b162a18520b7c30d13c905ae32b82a7054a27920b0c32907b5031613382eb007e069c069876d047e09240ed800f01aa067c07880c503021da41cc879504ee15c40b086ed02d5058630b86270baa162c006884c818b099c11f80d5018a025401f819f01e2069c069876d0492076c00781d1006a00f40d481c303122c4422186eb02ee099c0078161060a05fc2b886ed03320eec32f85c082c30bfc202816b0776175c0b082a702de273c26e895682d724bc4e4895109ba26fa062c267007e069c069876d0492003c0e8816b088603120b5c399116e03ce3698304818b031401f819f04ce069c069876d001e00d40d481c303122c440b580f701e601b4375416f93860fc44e3416b860a019427e815302c316840abc5c107fa05aa07fc3a102dd00f60ed81a7007a00243ee8849003223e40cf88dd0352089446581e101fe244c132890500f2243207fc42f020e0acc24681fc807b069c004823f11fe00f448a81a9044a067c46e83a10656232c19888f903c21c5c48280d301aa03fc48783f1007e03c4287861b04ca110207fc8f911ba232c0f081d901aa243c1f886af007e03c201ec1a7001200f411e88fe807b03fc00481a7048a09243ee838b121e00f41328849120a01e4022826900f6143413f40ff83b6069c00480ff04921f7207fc009034e2aa41ae833b11fe00240d388b9048a03fc1328849120a006403c8227008a141c28040ff921e00f618689128013069c01e81a9044a00240cf883f004620f201ec0ff02ae099400481a9034e0894123824503ca06740118079001206a40d38225033e077c01e88c682af06dc0ab81a9034e0894004819f049210b40ef83130a92153c0b088c508b623220b0c5490a9e152c251842d0086008c0b088da83bf077c011838f11b5077e1c788c8836f06a40d382250012067c0db81de83cb069c0d482250012067c0efc7d300461f420dbc19d0352069c1128009004603fc0d38265118a0c34463419d803206a40d38225001210b4196819f00f21dd445d415781fe06a40d38225001210b4196819f063a0e8441f836d0a96152424b84a30a9e055c18a819d11ae0fc446d8249047a1f4c4698019004a01e401b419d848e09943e988d9020e1c4a0abc31d0352069c112832d001210b40cf83a1107e0db42a584a301fe099446c82a3020e235c38982470fa503fe0d481a7044a0024216832d02ae03fc011819d06be1f4441e836d0a96128c35d419d8352069c112800902ae008c46140ff8352069c112815707420544004832d033e08fc12480ff108a240c46188fd06c22c0c10e8331098d03fe1d08151085a0cb410f835f004628dc07f83311181058622d88d7048e05820abc1a7033e002441f88d503520894196842d06be0db42a584a3033a01142a184f904aa14ec50f821f1176117c344817306f203fc0ab88b304ee05820abc00903ca077c0d3819f107e06a4112832d085a0db42a1853b0d121514243854d09d2055c0db81110882236408381ff0c0208440aa81d10c2506de1cf839d06321cc419682eb082a13ac1c7853707de0d320cec0450492058651f87d282af053c216832d150e01fc19988d3047a236a011c42d065a0d840ab85430a76038401140ff91b6240c464803983c2117a011c3a114d1002600481a7035208940cf88d107420544196824911ee08fc477821d06620e3c0b788be8013069c42187d700f2069c42188bf00860d843eb8019035208940cf88d107420544196802311ee00e429d868902e6002445a807f047a23ba03fc21d0495002629d81a70e66067c468833d036e0024110819d068a01fc54088f3072e0e5411a8013048a0c2420f82968073126c52e402380320e8401188b50072126c3a740398a761a240b9834511de087419884988047)))) (q (q (ReplayFast.packedGroup 6 0x1bc025419d80de074a0c7c06f037104ae037812a82ff01bc514417980de258a0b8c06f0cb1021e037808682df01bc390414180de1cda017c06f005d04a6037831a824301bc185410380de0c22070c06f060d0366037829081ab01bc14240c580de08d205bc06f042902960bc860c8147173c17882f905f61be2050c0ab0745027e1a180b68103091c2044009800606b2000c00111ee092411e87d7108623bc45f8079003200940e6400191f2002447080810fae05a4000823b11de00943878541092e146c421400191f20e3c00488e101021f5c0b4832911ea19542a08497000201e4421408191f20ca400488e1047e091c47788f5071e22fc19883f915b228c2037c461089e01bc040824515fd02060378003024101be124879b04110166139819880a710dc21c812880a30cf41e3403d80de09ba01cc1730f25008616487b4801b01943b740038352000c1758441018a00f415481a7001a10bc010400d807a00e40068823033e25ec04080c500060aa417581df112201e424040398352000c1758441018a00f415480a5033e069c2158039022218ec081816f10d60e8429085570a8e291201cc0c5085606a41758441007a0aa40d38021820a044431d4003818a0294006803d034e000c02887d902de006c01c888f04ca272c35d802109422ca44ea4039807a02940b780c5033e040443a80391159014600180c5001a00f40cf81a7065601440298101085a0164132809f0f7a21bc1c7835f06ce150c2a484850a9e28bc436823b10e20a9c50e409f807a0404062832b013e08ec011885f054e0e3c0db409f807a03141d0842d02020cac011885b043a0cc40ce835f10b901662168101065621cc1c783a1036e0a9c020823b112a08741988a8710c1014e0018051018a0cac006803d033e014c43587c1111a0204132838f111209545194053818a0294006803d033e069c0298059103e0276132881880b30e3c00e8079045601641328a27129e1c4456d8a5c80b300744bb88510102016411d81e480b309340208a19035e0282029c01d0656016411d805300aa1fec30a8b150e1901661af821f065601643fd881702a20e8451d4059803a0cac02ac38f0441014e113881c80a30314006803d033e077c0bf80511122208c132801d139a01e402280550936128403d854f138a185411d89dc80a303140cf803d02fe0e84040815103be0cac006810104ca1f3444e827f113208ec3a288a28007092c06280a5033e000c0288875115a229c01cc32d085a099444d803910c50146052800d007a067c028883701aa264a028c03d003a0294062819f038610b40fe805300b2126c25084a501c2153c2a6805105720c4a02cc0c5085a0cb401e801d0216029400687130fe50146196842d07420efc02c820302e20a9c0f1871900a20f4c0ff826309ce0e445934053931e09944c24051874205c402c81e3054e080c38c83bf07a611c4131400384960314006803d033e09ac028842d01b207f4029842d00060166271818e80070cac21683a1003a01641df808103c6000c2ad86bf09a501662ab85471485000e216801d013a12ac24f84e50a8e000c0ff8313071a0502029c80104ca1ff2028c03d003a0314052800d033e0144401883301020994414804500a6126c250848501c213e42a784ad031e1c6405180590c2a08ec4164059849a209c161833104d208a428a825080a700f400e805880a300f400e80c5033e01e4028899104ca261c02280530936128403d84ad130208ec04f898a80a301e4028803c84d70314195800d007a067c13588770f9a22a40a883a104ca227413f88990476228c15383f106e109fe012833104d2132c1b1886484d700340cf827f04ca21cc13587c884ff0314125842d0656003401e819f04fe1f143de838f043e0d7c0a883a106ce150c2a4831f0a9e0cc430a87c304761f1a13fc0c5049610b4195803d033e0e3c135886f06be0d9c2a1854b090a12bc517886d047621c404fc2a7013d09ae01e824b018a070c00d842d065605c4153838f06261534274828703fd092e06280a5001a00f40cf824b10d61f04448888f111a020413288890e1a09562a1854b090a12bc517852f110e08ec445424b818a003401e819f0496278c4bd882304ca02044e680790902000c02282a7093601ec4ee823b1389092e06280a5001a00f40cf832d0496099440f897713c227ec06c80810e2612041c783bd093a1294243854d069a0c5c388424b807a0294006819f049625e406a882080a30204028424b818a0cb401e801d071e289c1b487a50a95089e3b0822180f211fa0fec35f008a296c56d8350818b06a406288b1007a06a406289eb0202089c0cf80c101ab020403c8050818b00f40d480a501aa07f408080c5115e09940d4889f033e030438685430a76012443341fd814a06a44f4832901aa00f4113801b001a224c08189e504ca10044e7838f08fd03560d480d5112600f4113819f01820204006840100a10356125803d044e006c0cf81a90182035413288ab041a259206ac1fd0442092c01e82270036067c0d480c1014a035403c820d12d22574194847e81ab22bc43380d5065228c41328543113e14ec02441fd8442089c0cf81a901820c4c2a5854d094613a438981fd03c2219a110c03d044e006c0cf81a9018202941c78221115d092e01e82270036) (q (ReplayFast.packedGroup 6 0xab45004081844a003c0018247047e092404089bd025a05dc0848a1302ca016c4a180a513d60e8c458827302021654318827b0c7d05de0848171881201da05cc0b90ec505ae047861682c30b4454e414f882607da081c1b303260082034c479079a01a205bc3bb0bae024c1de817713ca281450883f903b20702048ca55140e08f43ca4089802a0aea02dc089000607d41c58185116e1e541cc8091048e02dc44989e9104a269420089c713d60ca40b4805a816f0b0c00181870ea61e7405b891d0c4e162c2ea82790d52072c10c86ca816f15ac1bf8a4901521132048c08900060e2c126800b0122229410a89ed1412282c4b08331036e182c02181e913ea152c0b284a312760d44015804b04490246044824d00160e6445b8003030a07d4050803f0e362202044c2490112000c442835b030a09141ab88a5030223c40488395072e224c05b8325044e22943e78885091e17a43d8812310ae0b2c0b18076816f0c9c210817901562202044c24906ae022441d8397104a1fdc0a78395064e02dc1cd8103018212e4415414f800609240448325044e06141ad8245102a20bc048835711e2060424785e902d6048c132825d033e18f441a4091830e07942f285da81130d5c478824506b6000c0c28249030e01e40a781e507d217940cf80dd0122068404485db0b16277a0a7c07906ae23c40c3824500060d6c1c58209134e26f43c089a904ca26dc1c285db04be09741d8414d85922bc45538020826f076409940e9815603a2099c0ab028e1db4567410995ea015c10a40ff86fe130a07dc0ab069d02f605e823680ff053403f40b987c202e2079c63f04fa1652070c30301f503560c886b080eb04ec03a407781c2035434586810bfe042433180f300ee03fc33d4109830616ac13e81850cf9035606a80f281eb04dc07a8a6681c31eec340800f0dc219f40c2866301c219c417b810881c30354340821103f61b0c54285fe81ab11ec0c385ab04f219ac3e5837f0ad22a8406a836501c1042654d81870b5609e43358457021d01de0728477030e16ac0a181fb00ee2a6c08482a70ce103fe0c385ab01fe1a040fd8a9b04f219ac1bf825704da08bc08740ff85fe106c21f40f38cfa09f400785aa81230d5c193404b80960dea045c3a905c5021616a83d680ef11ac2b3843280a70d1419f8272808f09b401e808b076d002e0798053000608fc12382490016270c44781a112f206ac38f89e9008e00ac09780fd151202144ea404793ce270c49980771396099418689e0801703cc0298003047e091c0078249008e268c4e283f90016024449a8165062214e424284bd092618d43b282ab13ae06c454e897a81232714015812f035603240d080fd13d602444bd89d7010b0a64042400b93460fe41c581ab034210244f5897b001624d4015812f01fa0dec54485eb13ae0a643224047847e014c023838f01fd011e1978331066624b40158aad151e0dac064837b0342011c48f40ff8652014c0018247049206ac38f834d0a7a151c5198a310626255c4a7842b04ca254a079c053013608fc1238249137e276c3b089dd043a0cc41948a6f034225444ba814f01fd014e11f82470492014c4df89db13ba222c0798265036e2722079c001111600744ed89dd06521d84020813512a1014e001823f048e003c124805301e610240ef81a3051a04440968abd007607740998161084601620b0c00107760a944f189e10b4217041c781c5045903ce001823f048e003c12480f30f2a04b42b8856b0dd903ce0018053047e091c01f80f3140e15c409780bf0892116456f8171035903ce09681b902220004007810f01e6062457585d70b8206640e583e281e700fc0a5821b010e111c52b8ae9024208aa029c003033606b413282470492014c0ef88b70732182401f80a101e5014e001826503360f0c11f81ad014e003c2d0823f04ca000c0cd81ad014e0ee41758247001e09241dd8161007e06e409680a10ed603c4027819901b6005c0a584d9031217043d18387038a0c9c3b183e50b2608b4029878f08ea17642778413158d05864d189a1133205844cd422d858a1a8a0cdc2650002000c11f8247001e09240cd81a30e3e10242f782a713d2271c4f58161139d029e3ab826f07520eac05341b5940e1d4c1328609036a1172115c00f033227441dd422784b21d5a110c409043f092406e40f5807e03d210ac215135a26bc43e8947133a0ca41c780431462150c2a5853b09462c0c1a88a82842b0824124880c841321f44a3899d135e0d8452e8a7503c212944b6854d0346296c4d8420384ae29620ffc81f13c205a44cf41fd803a006c3e041e58f6e16cc2d585cb038a16d209ac1351461074e42081d30faa23ac0f288e9071e0ca411f88bd11c2238c30583310a86151429d848716060d3446781a3044a0fc412388e483cb074c12487d483a723ac03c8019117a074c47083610d3212940f0854d119e296c0d1822483c71d2c3ae41df86b604c20e9c84114ba22f20deca2d04720d040de41cd83722a7c0d641b982360a220dbc4890e1906be0a580b30a6906a61168a210e8d00265328008833b13fc59b40e181c20c9a075c19d0a3e2c4a03dc04500f501c603883a481d31ca407580e8833f02ac1a340d38096291a047c08f01a61e24112408f81a60a84112829d120d01be037808e8097) (ReplayFast.packedGroup 6 0x9ec35486b30c5a072c041405787322202020c009001a0684001803f00960f0c054823f007a03c412380a100160924204800f042a010402783990e46016a027c5c10cb61682020c2150812003c0c280630fd2010421680928083015c2eb400d8006003c123812d001206b401f8041017e00340c2814b01b6021c3b5825b009d003604c8003001206b402080bf048e06e4050803f0016003c11f82490312003445b879506fa07cc02c82650d1902660018009035a010405f824703720284096800b047e09240be819702f6016422c844b00ca099409583048083000c12380a1007e003c0968009035a002c1248409047e02940978273153a01040be81810b4217041dd85d7039603ba02cc44102d5013e132808f0775010601f800f025a2ab40ad809f035e035422a80ed0c2e0c14047400981f2000c12380a1001606ac09681a3007e08fc07880fd001201042f6821501320402020c0a1001e06140a58a4b00b1002607c8003048e06ac096803f047e00243f4814b018e036c043876b04b6099404080408013000c12381ab034603f407c81b9001e04b401f823f0492040c1328099014e1dac0278215002e0794004827d04f20e641d786f08207000c12381ab034600fc07880f90142002c096823f0082040644083cb15be1a1c2b88080813300fc0d180f101f2000c12380a1001606ac0dc800f025a08fc12482650ed6013c00b888101320e641738189036a242207ec72f123e1ebc1328ade81f3000c12380a1001606ac0dc800f04920a34538876703ba15dc213840481df08540e9829b054e26aa075c395066d03a600182450356087a073c69d038a1b32072c2eb079e18241d382e50145031e30480ea817303f413c81010d8d02d611e8245042a02d4186880e816b2024409826510161efc02282691612142c25288070f7e0d440d581d281170f7c53f4075884a29c2035c0b50dea01ac37d8069018e072404586fd08ce003c2ef80750c6e04ec2c0858305f60b240a681030d5a0ddc1dc818b03b21ae42b78392816b0b4405a81d90296293410d8449047e1d4a05ac0750c6e022c37e806b0df61b4438384f3017202d437b40c78d3e031c08e86b90296074404586fd00d61bec03a86370b02160c0be821b08920ddc2a882c305921ec437a40c781161bf407280750c6e1b44034806b0df6072c34f8467001e177c09d80c70f221ae2063c70709de156427684df09e612cc0fd8413018e053c0f58511086a157438c83531461039603a82fb0c6d022e045806b80d60774368406b80ea18dc03583cd022e0b54552818c816b003c2ef80750c6e04ec17880e502260eea03ac00f077604dc36887bb0dfa051c05580f906022b1407486f70d720b5417786fb001e177c0a180e7022613cc557406b8dfa11a400785df03f601ac279844480d70bec2968abb0586003c2ef83bb00a6076c37a81cf00ea08cc37b80ef00d60dec096407583f614b42598abb00ea0462045c7bb0c6e02d4178808a816b1bec00783bb0f7618dc37286d10bbe04ec08684f30a5a2aec01080b514b21bd2086c6fb0dca043436841178f7618dc37286d1001e177c09d82eb05fe1bdc07283bb02221bec08984f30219044e29684eb1576008416186f5045e296458d824f05020b62088c2d5022d04363b880688117022c37b40b9801e080c1dd40b584b2096c16182c90dea02d405c40f981560442045c00f0116095c1dd408b85fe2c8c20d800f0bbe09e4373820315ce022c39640ef801e285c1dd40ed83122a043c3876e80fb161417d85ac80a70f743af402d82b600b402940698cde01a42fe8147015603e4330807d0cfe03b403b8749158a194a076c06901f617f203ec0690bfa01f403b83cd060501f603485fd01f203b432980ab0cde03bc33c82ed07d60b2c08a807d0cea070c3bf873d159e09041d140f980d204dc2fe40ef80d217f4055814701de0432034c66f0afa15ec034867502ee01dc16380f90226194a07cc0690cea19bc00785a902f219fc1798679030603e20bcc6e50cde01a433a817700ee0b1c17c87910efe01f20bbc0690cea19bc17c82c502ee07743cf86610c9a2aec2958517015a05e20c1c2570cd105de329866f00d219d4162857d0af6044e1bb867f0dca2adc330406982ee19fc3378113059601dc0ed8068822705dc33f86e50cc219bc17c8abb0a6213d40c18069030e1dfc089418782ee19fc37286610cde1e4455b865283071b94330866f05f22aec29884f50386044a0bbc177070214c427a81830386076426786608307003c2d481770af604ec2be83770ca619bc15b864d03060a045318077094e1dfc0a5821b089229520c1c3810a4e147416d8179855e19e20bbc66f016a003c1658077059e1682084c0ab0599040633381cb0dd103f62f085c30396168a05bcab314a22aea040c00f0dd9018e0be806304ee2ab457e83210cda068412381ae80c7091c001814b043600fc225844703061fa409b808100c61c6c05b804b01fa08fc0058a49071e066404981f90d3616ea07ec23f049227c44a0896909ba27e205bc1dd0296018c10d84490aa2111c0e6862f025a00fc00b81b9009e112c0c187e9026e08fc524826508aa028c05b40818102091c11f82490006282c4f98a13137a0424204817712d627ac0d081650182250c0f0802b01fa04bc0788a890d7a))) (q (q (ReplayFast.packedGroup 6 0x91410a80dd047a0d6c07f8033006a02060488080806b2cc454a83e10ea500ce132824503020924533857301ba08f41ab85f104be0974046874b006a00ca04fc09f022a007a036c35b01fe03e413c806c80ab000c099404b80ee048c2f680e30bf1003e0078703020501260de8a188083010456083210cd900060028025133e2794000820b13a50116004801d800a01144078813003a074c3df804910220e3c23185430a76012c40a81a50ff22c0c3f6404b902606843fc80230fd90126022880f048a0c3410a401d8092204405a8005102a204c1968045101e041421887bf003a042c3f64049800a0114407810510260ca41c787bf003a04d43f64045800a012405a88110f7e01144094049902a0994002880b0f7e204c1968045085a204450f823d0095011600482651016011438685430a9614ec251835103a606843fc80490fd9006643d801904ca266a00cc3290016001400c8054823301cc13c827d0c3e03fc31240bd817a007a08bc46f0299010608f8040816b000c05a40d781560372069c9a50546267a05ec28300a102263b580d6807f1bcc00f402d943200b201bc21305160eca00bc2d103021ec401b803f0ae602f411e80910ea60ce4044844908b2005c094825d02b100fe01f8243140e1d4c069813c806f0b440c085e901ba06e41218a070ea60ce401b8ad1099a06b207fc00901fe045c11d856b0006113208bc0ff0006037207fc37f046602a407f40c5875a0312089c0ed0cba1752007c00f0d9d018e00780628173003c05c404f801e013a03ec00f00f903ce00780f2821b003c5154109801e29ca081c00f0b2d0406007859281fb003c2e040f9801e0792077c00f0bcd03b6007858a8127003c04940e7801e1b2206fc00f0331036e00783ba81b3003c2d040d5801e1f82065c00f0bad032600785a4818f003c2cc40bf801e166a053c00f0b090296007859e8143003c2de409f801e16e204ec00f0b3902660078586812f003c2d14095801e178a045c00f0b85021e00785c88107003c2d6407f801e16da03dc00f0be501ce007858c80c3003c2c44051801e1712021c00f0b9500e600785cc804f003c2d3401f801e171a003c02502d200164118003100e001c074801f0f820014412832d0fde28c42a4854f0a8613e402183610ff6091403d881d10320fd41328b010546207a003c025000a007c3fd88230652000c40387c10fde182c2a185450a7612142438a770d12079c0b9802700e6135c0b28345102e06dc1a6881907e60fdc1f6882500c206ac13280070f7204d2013c02510461fbc3058545090e000c403800500d21c3c098881700ee0fe411d881c800b021c01c838b003e021c0d3882301d220943e087ef06c2010c00287e51552009c0b98689098a14ec245854309ee020c40f402781160142002c08710461fbc1b087c1003e1fec074882507420cb40d3880702a206c411e8817043a0cd4013807f0976132c24d84d504f600142ad4087804a0e3c411401f834200e441181a3104a000c403802507e60e3c1948001010e0d3429c853f090a153c0e3881b076a025c06e823b102e0a4c14a82ab04520814134801f0f522062043c025071e01ce01283330fca0cc440b831706520d140b983690f8213043f740398072208c00080e90fde1f040fe8087071608f440b8265103209a428181a900e605cc26e81890fca0774554408780860d84412832d1462150c27c8083813a01ee1298269047a205a01cc823103e000407488250fde1f043dc81fd065a100a01bc0e90f29009600780031342002c41089e7004a0e2c3ca818502622554447836114ba01e425281e50a9a1cbc1b481a3065a27a2012c00b111e000c01c800101ba002c4108079003208ec4e18025006e124424a807b093e272c1b7826513c100e60018039001620844478079001e020c4ed81ab13d20ee42048a4f0bb5020e11d89c3035627a404189550016208444780790032279c52e8775093610ac03d89e104ca272a01cc88f13ce002c410800f031200e44aa4083865a279a03ac71f02e101b6324806781ce07240e586928097012c40440638cce09e42d1405b86720202025c269101500a60d580290192033406581470296047c08d803b001e10243a88359047a12c413981a103e22b5c007819901260eec21482fd111a278c40f879312a500a600182d500960b5402d806305aa00a41ac82490ae629343be825f04c204841ec8ae115c6019c20340638076099a02dc1ab081100a60d082d503b6016c1d581d7001e036c06e812d005201bc0ee8075041e062202dc1db044100b6575802c80b30054169403b8006016411e82d5049215cc06e826504de026c533800f06b600ec084834905d606840d580a901be2af43a88a7d060a07740f882e902fe11941f28153031e04e410081990b82024c0fd821709e213cc25f84b302da2acc0e2859280b30b5420481ab00af0b54025c00901b900ae015803104990106093806d028100d653f87b101760a4a006c71514420ac2004c00900060924123823f001e1024005800d034200fc02580a901e200f41e18041006a061403187e914e6175a01ac03f0096099c17580a9007a028404d8409001e00d402b818900da036404a8b1b00b201942ed810f07ca054c0ab812305960b1413e870080b3102430c86270baa185c2c582c708da) (ReplayFast.packedGroup 6 0x76400580090026003c3f4813700220f0400f8579089a286c22a8025060a1ee421187e702d21a42012c03b04fa026200fc1ab0342007407687a1000e0d84344853b0a86296c00ac7eb02d2058c4a04013801e052c10d844b088e11940ee80150fd204dc0088afd02b605740a0801314ce2a64002878d003316c40d081ef002f024c05d8393002e07fa00ac00f029602cc10d8449037e00240d08a348023031c006c27d00d1002e1248003001a00a4005400d80da000c122823d049200442b9873506f60924122800300da03ac0338573046202141f38a6701ae023c074823d002a00343f4814b04362854037835504ca097c051805b131227645028a030046257a008c003048a087a006c059001d001612280cf058602ac06880050356068405482d500220074020816f003e0c1416b80f705be0b840188275001a268c00c8024801b003403c894c801b01e4060800d1351007e17586e5050e007a008c2d50152033406181a10356001406880ab048a033c0038033002206ec3ac803505d60c14157861d006d004600882d505d61074020802f01c20c1415782df05c218741e18275006f00040be821b08ca005e00b80d9039200dc13e8060802f0b0c01c81f90036072400b827d00f5006e00d827d00fd00e609f830f0a4e132401c81c9017100e630886830142018c02e870880670b5405480cd0342001406880ab019e0bac161809b0e9a03c4019804108aa05bc182804d0dca0f0c00f85fb0396071405b868e806702a40d58033006b1b9403280ca8067001406880cf048a1e841e080cd0e9a001c16a81ab01560c1407b8a570f32024c03c809100661faa00ec01d0aa600d40b389bb137225c4011894a806b24a4490891b004624aa002c1ab047609940028086806707e453a402d81aa2982000c01f000200cc03582c5005a00d2019c27d003e00cc02882c5011500ce000802d80a602d200fc0010222020401f8145005a188c18785270a3a02d408c803304fa00e406f801e806702d401f8119010205140168623061e149c28e803301be00f201fc0fb000100b606d80b48003000401f8055008e02d403582cb05ea14ac28b80db007a010c02580ad0059010e07183e9006a0bd429385d3017900fe0008047016a00fc0e18132807f01ac02f814305961eec01987390a56157c073802d81de00d2000c0b5007e00b4000403f813e029413e8043069611cc05a80e303a20144004808b0f3a0ffc0398563001e13ac01f409f84fa010c05a80f901c60144045800f14821e4404f40ef924e003a06fc2dd049e037a05ec283058e144c28e82b50e16088c127826c814b01a413e80a4807f0be405a8271124e290412780bd007d03b6004879881cf0f4416383fa81c70b443d540df84e2003a05dc0df011901e605d807881bf024417e809281b72904007407180d209f40534001800201c2014c0010051013e000804e80d700040354069800201a206cc00101e5034e00081948197000408640c58002052205dc001021102e60008100816b000407e40938002024a04ac00101cd024600080de811f0004317408d8002036a043c00101b10216000862a8103000439240798002032a036c0011551019e000835c80c70004360405f8002021a02ac0010c49012e0008696808f000436e403d80021b6201dc0010c0d00de000860e806b000436b403380021b7a00dc0010d49005e0008704801f00041d2400b85aa0372002c03d011a011a000c001002e0e62000c18500aa051400b879501fe00041758265060a006c00283b90c121ad42bf83d5024a002c03180770baa003c048872f0aea00cc08b400f802e1e5416182bd021d002e00d805500020c1413280050c120f540054005803601540008305055e0014005c00b110200da005c0170016001c01d40058002099402a8305006a0abc00d80ff00c61754087800f0016001403c80a7013a2adc052403585a200d201dc017004a000c00c89a2801f00dc449801b002e015407f806300ee1744007403780360004175805501fe044c0768287109900d600b88b70f2a2ad401b400f877a003a00dc03b0003000400d83c9156100ce03b80550bda193c2fc82cb00bd006e0c080010afe0f3c304805501fe29ac0018009035602ec01980a3003603e408989fa803701140e9842310fe26d44a4896f133e006c1064033802e22dc54c82e4800300040d0801700060004019809b116e1e5456581ef009600d4022806700da220c442887b10b2008c434406d80aa03fc1c9810300f2041c04a80d3001d019e00b838b136621fc4da89b712920cac3ed404b80aa05d42ea804b133d00d607f80f904f2019a019c0170f2a0212000c0170f2a021400b879501fe00cc0e180b90002091c11f808f0ae22a740d6400181fe00cc0e18017116e015454c80dd035a07cc0b0811305ca028c000403380aa03fc00184230726040a00bc003030a060400b806d02be2aac01a803300aa02040518265002e0614122835b06ae03fc1cb80f50226276411e8245030a005c03685e506b603fc07780b8810300d4132835708f603a421d4035847a09140c2801700da1794059824914ce03741ab805504ce00d418287cb082e0eca01ac5f509fe0c940f14017848a092453380dd047a0d5c05a8081006a107c00b80c503390206122821506b603fc04040b58492)) (q (ReplayFast.packedGroup 4 0x248c0b487e2800b000400880030296086c225844708921194006801301521b940d0872f001e299c00280168027000409b80090002004400181dd02962a64372890b001a003c044801301ca0f0413287e7008a074c211828e80270004001814b0436111c485857901621c6c044844b08ca02bc06e86e503ba0004008800d04ca16c4009400180020b540018409035600040018056801b05cc006401782e60062009c173002d003e0b981408003004c007800104762bac02740138006002406e8001001e02a41c4804e80030004009823b0006003c0028aeb03560e4c22080928027000c0048a670ae60004054879d001e06ac0d0838903da093400980d3003a01942ea8074802700ac02440018006002406e823b00121e74000800f15d6002406e82c3011a197c048401182fa0042006c13700e2007c006801103ba01dc09b813f00d209f4034847306ea081c041807d017e0f4c009852715f614cc04e8411055e009a006c06908e600441ba81370296081c0ea81dd023a086c03b84490c960d143a98071027e0034041807d013a0324010841307a215b200fc7e903aa070c49f80c500ee11f4008806906ea04dc103800d014e02fc09f83d3003e004c29585270abe14cc207843d012e0ee416584d0803f0bac178802c8027149404a4011801e) (ReplayFast.packedGroup 1 0x16004c05580090002077400981ab0002000c009814b0dca0044006821b089200142a881a1003a001c00a80ed0f4210b4011801b02aa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16282 : (runProg 6 (evenMask 217) (s16282,get4 s16282 0) p16282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h76 h82 h84 h86 h88 h98 h104 h106
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u94 := (R u88 (R u86 (R u82 Z1113 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u113 (R u98 (R u82 Z2577 82) 98) 113)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u90 := (R (R (R u82 (R (R Z914 u66 66) u81 81) 82) u84 84) u114 114)
  have u26 := (R u90 Z1288 90)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u100 := (R (R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106) u114 114)
  have u102 := (R (R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106) u114 114)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s16282 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6814,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7842 u118 118),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z3113,(R Z5072 u84 84)⟩,⟨⟨(R u1 Z414 1),(R Z6979 u70 70),(R u1 Z414 1),(R u1 Z414 1)⟩,Z2083,(R u127 Z3297 127),(R Z5312 u84 84)⟩,⟨⟨Z688,Z7144,Z688,Z688⟩,(R u102 Z2383 102),Z3651,Z5860⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z7603 u118 118),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,(R u127 Z2846 127),(R Z4661 u106 106),(R Z6520 u94 94)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6836 u94 94),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u49 (R u1 Z1679 1) 49),(R u127 Z3163 127),(R Z5141 u106 106)⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z7027 u70 70),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,Z2146,Z3376,(R Z5636 u106 106)⟩,⟨⟨(R u79 Z745 79),Z7320,(R u79 Z745 79),(R u79 Z745 79)⟩,(R u113 Z2530 113),Z3739,(R Z6084 u70 70)⟩,⟨⟨(R u90 (R u82 Z1322 82) 90),(R Z7640 u94 94),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,(R u49 Z2921 49),(R Z4776 u84 84),Z6664⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z6889 u70 70),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u100 Z1853 100),(R (R Z3228 u94 94) u118 118),Z5191⟩,⟨⟨(R u76 Z593 76),(R Z7073 u85 85),(R u76 Z593 76),(R u76 Z593 76)⟩,Z2241,Z3517,Z5705⟩,⟨⟨(R u15 Z766 15),Z7396,(R u15 Z766 15),(R u15 Z766 15)⟩,(R u113 Z2634 113),Z3799,(R Z6164 u118 118)⟩,⟨⟨Z1392,(R Z7701 u94 94),Z1392,Z1392⟩,(R Z2988 u26 26),Z4851,(R (R Z6720 u70 70) u94 94)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z6942 u70 70) u85 85),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u102 Z1907 102),(R u127 Z3261 127),(R Z5265 u84 84)⟩,⟨⟨(R u76 Z617 76),(R Z7107 u94 94),(R u76 Z617 76),(R u76 Z617 76)⟩,Z2330,Z3591,Z5752⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z7482 u85 85),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,(R u49 Z2707 49),Z3861,Z6292⟩,⟨⟨Z1452,(R Z7727 u94 94),Z1452,Z1452⟩,(R u127 Z3056 127),(R Z4887 u106 106),(R Z6764 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z6820,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7847,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z3121,Z5115⟩,⟨⟨(R u65 Z437 65),(R (R Z6984 u70 70) u94 94),(R u65 Z437 65),(R u65 Z437 65)⟩,Z2107,Z3321,Z5486⟩,⟨⟨Z694,Z7159,Z694,Z694⟩,(R u127 (R u79 Z2446 79) 127),Z3668,Z5960⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),Z7623,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,(R u127 Z2852 127),Z4755,(R Z6532 u94 94)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6861 u118 118),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1786 u36 36),Z3177,Z5147⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R (R Z7032 u70 70) u118 118),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,Z2155,Z3413,Z5655⟩,⟨⟨(R u79 Z749 79),(R Z7341 u118 118),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u49 Z2542 49),Z3759,(R Z6100 u70 70)⟩,⟨⟨(R u90 (R u82 Z1329 82) 90),Z7666,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,(R u113 Z2946 113),(R Z4781 u84 84),(R Z6684 u118 118)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z6899 u70 70) u118 118),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u100 (R u98 Z1860 98) 100),(R u127 Z3249 127),(R Z5239 u84 84)⟩,⟨⟨(R u76 Z602 76),(R Z7079 u85 85),(R u76 Z602 76),(R u76 Z602 76)⟩,(R u48 Z2248 48),Z3536,Z5727⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z7430 u85 85),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,Z2647,Z3814,Z6244⟩,⟨⟨Z1403,(R Z7707 u94 94),Z1403,Z1403⟩,(R u90 Z2995 90),Z4856,(R Z6727 u70 70)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z6959 u70 70),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u40 Z1978 40),(R u63 (R u48 Z3267 48) 63),(R Z5289 u84 84)⟩,⟨⟨(R u79 Z645 79),Z7115,(R u79 Z645 79),(R u79 Z645 79)⟩,Z2347,Z3604,(R Z5821 u106 106)⟩,⟨⟨Z990,(R Z7487 u85 85),Z990,Z990⟩,(R (R Z2776 u22 22) u38 38),Z3868,(R (R Z6344 u85 85) u118 118)⟩,⟨⟨Z1470,(R Z7731 u94 94),Z1470,Z1470⟩,(R u127 Z3063 127),Z4893,(R Z6777 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6826,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1606,(R Z7851 u118 118),Z1606,Z1606⟩,(R u63 Z3127 63),Z5125⟩,⟨⟨(R u65 Z447 65),(R (R (R Z6990 u70 70) u94 94) u118 118),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z2131 u97 97) u106 106),Z3351,Z5597⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z7166,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,(R u49 Z2509 49),Z3697,Z6028⟩,⟨⟨(R u90 Z1262 90),(R Z7628 u118 118),(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u40 Z2873 40),(R Z4761 u106 106),Z6592⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6878,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u100 Z1797 100),Z3197,Z5170⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z7036 u70 70) u118 118),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z2203,Z3452,Z5662⟩,⟨⟨(R u79 Z753 79),(R Z7349 u94 94),(R u79 Z753 79),(R u79 Z753 79)⟩,(R u49 Z2597 49),Z3764,Z6117⟩,⟨⟨Z1343,Z7681,Z1343,Z1343⟩,(R u113 Z2955 113),Z4826,Z6700⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z6928 u70 70),(R Z268 u22 22),(R Z268 u22 22)⟩,(R Z1893 u38 38),(R u127 Z3253 127),(R Z5247 u84 84)⟩,⟨⟨(R u76 Z607 76),(R Z7096 u94 94),(R u76 Z607 76),(R u76 Z607 76)⟩,(R u100 (R u76 Z2277 76) 100),Z3557,(R Z5735 u106 106)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z7439 u85 85) u94 94),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R Z2671 u36 36),Z3830,(R Z6252 u94 94)⟩,⟨⟨(R u90 (R u76 Z1423 76) 90),(R Z7718 u94 94),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,(R u63 Z3024 63),Z4877,(R Z6733 u85 85)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z6966 u70 70),(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z2027 u104 104),(R u63 Z3271 63),(R (R Z5296 u84 84) u106 106)⟩,⟨⟨(R u79 Z656 79),(R Z7120 u94 94),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u48 Z2352 48),Z3616,Z5835⟩,⟨⟨(R Z1048 u22 22),Z7575,(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u63 Z2808 63),Z3880,Z6436⟩,⟨⟨(R Z1496 u94 94),Z7795,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z3085,Z4902,(R Z6788 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6831 u94 94),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1631 u24 24),(R u127 Z3152 127),Z5135⟩,⟨⟨Z455,(R (R Z7007 u70 70) u118 118),Z455,Z455⟩,Z2139,Z3359,Z5606⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z7172 u118 118),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,(R u49 Z2515 49),Z3722,(R Z6056 u70 70)⟩,⟨⟨(R u90 Z1268 90),(R Z7634 u94 94),(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R (R Z2906 u104 104) u118 118),(R Z4769 u84 84),Z6620⟩⟩,⟨⟨⟨(R Z164 u36 36),Z6882,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1817 u97 97),Z3215,(R Z5176 u106 106)⟩,⟨⟨(R u79 Z551 79),(R Z7066 u118 118),(R u79 Z551 79),(R u79 Z551 79)⟩,Z2236,Z3465,(R Z5690 u106 106)⟩,⟨⟨Z758,(R Z7375 u118 118),Z758,Z758⟩,(R u113 Z2622 113),Z3793,Z6148⟩,⟨⟨Z1376,(R Z7685 u118 118),Z1376,Z1376⟩,Z2965,Z4838,(R Z6713 u70 70)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z6934 u70 70) u85 85),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,(R u102 Z1900 102),(R u127 Z3257 127),(R Z5260 u84 84)⟩,⟨⟨(R u76 Z613 76),Z7103,(R u76 Z613 76),(R u76 Z613 76)⟩,(R Z2317 u47 47),Z3578,Z5744⟩,⟨⟨Z963,(R Z7458 u85 85),Z963,Z963⟩,(R u100 Z2681 100),Z3847,Z6280⟩,⟨⟨(R u90 (R u76 Z1432 76) 90),(R Z7723 u94 94),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,(R u127 Z3045 127),Z4882,Z6744⟩⟩,⟨⟨⟨(R u40 Z366 40),(R Z6970 u70 70),(R u40 Z366 40),(R u40 Z366 40)⟩,(R u48 (R u40 Z2039 40) 48),(R u127 Z3291 127),(R Z5304 u84 84)⟩,⟨⟨(R u79 Z660 79),(R (R Z7126 u94 94) u118 118),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u48 Z2361 48),Z3642,(R Z5846 u106 106)⟩,⟨⟨(R u88 Z1162 88),(R Z7585 u94 94),(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u63 Z2826 63),Z3886,Z6460⟩,⟨⟨Z1510,Z7816,Z1510,Z1510⟩,Z3091,(R Z5062 u84 84),Z6806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6816 u118 118),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7844 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z3118,Z5094⟩,⟨⟨(R u1 Z415 1),(R (R Z6980 u70 70) u118 118),(R u1 Z415 1),(R u1 Z415 1)⟩,Z2084,Z3317,Z5452⟩,⟨⟨Z689,Z7149,Z689,Z689⟩,(R u102 Z2394 102),Z3661,Z5866⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),Z7604,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,(R u127 Z2847 127),(R Z4663 u106 106),(R Z6521 u94 94)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6837 u94 94) u118 118),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1765,(R u127 Z3164 127),Z5143⟩,⟨⟨(R Z484 u26 26),(R (R Z7029 u70 70) u118 118),(R Z484 u26 26),(R Z484 u26 26)⟩,Z2148,Z3378,Z5640⟩,⟨⟨(R u79 Z746 79),Z7329,(R u79 Z746 79),(R u79 Z746 79)⟩,(R u113 Z2531 113),Z3741,(R Z6088 u70 70)⟩,⟨⟨(R u90 (R u82 Z1323 82) 90),(R (R Z7641 u94 94) u118 118),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,(R u49 Z2932 49),(R (R Z4777 u84 84) u106 106),Z6672⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z6890 u70 70) u94 94),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u100 Z1854 100),(R (R Z3229 u94 94) u118 118),Z5192⟩,⟨⟨(R u76 Z595 76),(R Z7074 u85 85),(R u76 Z595 76),(R u76 Z595 76)⟩,Z2242,Z3521,Z5706⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z7397 u118 118),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,(R u113 Z2635 113),Z3810,Z6168⟩,⟨⟨Z1394,(R Z7702 u94 94),Z1394,Z1394⟩,(R Z2989 u26 26),(R Z4852 u106 106),(R Z6722 u70 70)⟩⟩,⟨⟨⟨(R u79 Z328 79),(R (R Z6943 u70 70) u85 85),(R u79 Z328 79),(R u79 Z328 79)⟩,(R Z1923 u97 97),(R u127 Z3263 127),(R Z5266 u84 84)⟩,⟨⟨(R u15 Z621 15),Z7109,(R u15 Z621 15),(R u15 Z621 15)⟩,Z2342,Z3598,(R Z5817 u106 106)⟩,⟨⟨Z978,(R Z7483 u85 85),Z978,Z978⟩,(R u49 Z2719 49),Z3863,(R Z6316 u85 85)⟩,⟨⟨Z1454,(R (R Z7728 u94 94) u118 118),Z1454,Z1454⟩,(R u127 Z3057 127),(R Z4888 u106 106),Z6766⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6821,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7848 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z3122,Z5116⟩,⟨⟨(R u65 Z440 65),(R (R Z6987 u70 70) u94 94),(R u65 Z440 65),(R u65 Z440 65)⟩,Z2121,Z3326,Z5487⟩,⟨⟨Z695,Z7162,Z695,Z695⟩,(R u127 (R u79 Z2447 79) 127),Z3670,Z5968⟩,⟨⟨Z1235,(R Z7625 u118 118),Z1235,Z1235⟩,Z2859,Z4756,Z6580⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6873,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1788 u36 36),Z3194,(R Z5165 u106 106)⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z7033 u70 70),(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,Z2189,Z3415,(R Z5656 u106 106)⟩,⟨⟨(R u79 Z750 79),Z7342,(R u79 Z750 79),(R u79 Z750 79)⟩,(R u49 Z2543 49),Z3760,Z6106⟩,⟨⟨(R u90 (R u82 Z1334 82) 90),Z7677,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,(R u113 Z2947 113),(R Z4782 u84 84),Z6688⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6900 u70 70),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u100 Z1864 100),(R u127 Z3250 127),(R (R Z5240 u84 84) u106 106)⟩,⟨⟨(R u76 Z603 76),(R (R Z7080 u85 85) u118 118),(R u76 Z603 76),(R u76 Z603 76)⟩,(R u48 Z2254 48),Z3540,Z5729⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z7431 u85 85),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,Z2665,Z3816,Z6246⟩,⟨⟨Z1412,(R Z7709 u94 94),Z1412,Z1412⟩,(R u90 Z2998 90),Z4857,(R Z6728 u70 70)⟩⟩,⟨⟨⟨(R u79 Z341 79),(R (R Z6960 u70 70) u94 94),(R u79 Z341 79),(R u79 Z341 79)⟩,(R u40 Z1981 40),(R u63 Z3268 63),(R Z5290 u84 84)⟩,⟨⟨(R u79 Z646 79),(R Z7116 u118 118),(R u79 Z646 79),(R u79 Z646 79)⟩,Z2348,Z3613,Z5825⟩,⟨⟨(R (R Z991 u18 18) u24 24),(R (R Z7488 u85 85) u118 118),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,(R (R Z2777 u22 22) u38 38),Z3874,(R Z6348 u85 85)⟩,⟨⟨Z1471,(R (R Z7732 u94 94) u118 118),Z1471,Z1471⟩,Z3071,Z4895,Z6778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6827 u118 118),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1628 u24 24),(R Z7852 u118 118),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u63 Z3128 63),Z5126⟩,⟨⟨(R u65 Z449 65),(R (R Z6991 u70 70) u94 94),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z2133 u97 97) u106 106),Z3352,Z5600⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z7168 u118 118),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,(R u49 Z2510 49),Z3716,(R Z6032 u70 70)⟩,⟨⟨(R u90 Z1264 90),(R Z7630 u118 118),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R Z2881 u24 24),Z4765,(R Z6596 u118 118)⟩⟩,⟨⟨⟨Z139,(R Z6879 u118 118),Z139,Z139⟩,(R u100 Z1798 100),Z3200,Z5171⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z7055,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z2204,Z3456,Z5681⟩,⟨⟨(R u79 Z754 79),(R Z7350 u94 94),(R u79 Z754 79),(R u79 Z754 79)⟩,(R u49 Z2598 49),Z3765,(R Z6126 u94 94)⟩,⟨⟨Z1364,Z7682,Z1364,Z1364⟩,(R u113 Z2956 113),Z4827,(R Z6704 u118 118)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z6929 u70 70),(R Z269 u38 38),(R Z269 u38 38)⟩,(R Z1894 u38 38),(R u127 Z3254 127),(R Z5255 u84 84)⟩,⟨⟨(R u76 Z608 76),Z7098,(R u76 Z608 76),(R u76 Z608 76)⟩,(R u76 Z2278 76),Z3560,(R Z5736 u106 106)⟩,⟨⟨Z917,(R (R Z7440 u85 85) u94 94),Z917,Z917⟩,(R Z2672 u36 36),Z3832,Z6260⟩,⟨⟨(R u90 Z1424 90),(R Z7719 u94 94),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u63 Z3025 63),Z4878,Z6735⟩⟩,⟨⟨⟨Z353,(R Z6967 u70 70),Z353,Z353⟩,(R Z2028 u104 104),(R u63 (R u48 Z3272 48) 63),(R (R Z5297 u84 84) u106 106)⟩,⟨⟨(R u79 Z657 79),(R Z7122 u94 94),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2355,Z3618,Z5836⟩,⟨⟨Z1129,Z7577,Z1129,Z1129⟩,(R u63 Z2814 63),Z3881,Z6440⟩,⟨⟨(R (R Z1497 u85 85) u94 94),(R Z7796 u118 118),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,Z3086,Z4903,(R Z6790 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6833 u94 94),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1655 u94 94),(R u127 Z3153 127),Z5136⟩,⟨⟨Z459,(R Z7013 u70 70),Z459,Z459⟩,Z2140,Z3372,Z5607⟩,⟨⟨(R u79 Z742 79),(R Z7295 u85 85),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u49 Z2517 49),Z3725,(R Z6068 u70 70)⟩,⟨⟨(R u90 Z1271 90),(R Z7635 u94 94),(R u90 Z1271 90),(R u90 Z1271 90)⟩,Z2912,(R Z4771 u84 84),Z6628⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z6883 u118 118),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,(R u100 (R u98 Z1846 98) 100),(R Z3224 u118 118),(R Z5177 u106 106)⟩,⟨⟨(R u79 Z555 79),(R Z7069 u85 85),(R u79 Z555 79),(R u79 Z555 79)⟩,Z2237,Z3467,(R Z5692 u106 106)⟩,⟨⟨(R u15 Z760 15),Z7391,(R u15 Z760 15),(R u15 Z760 15)⟩,(R u113 Z2623 113),Z3794,Z6152⟩,⟨⟨Z1388,Z7686,Z1388,Z1388⟩,Z2968,Z4846,(R Z6715 u70 70)⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z6937 u70 70) u85 85),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,(R u102 Z1901 102),(R u127 Z3258 127),(R (R Z5261 u84 84) u106 106)⟩,⟨⟨(R u76 Z614 76),Z7104,(R u76 Z614 76),(R u76 Z614 76)⟩,(R Z2318 u47 47),Z3579,Z5746⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z7465 u85 85),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,(R u100 Z2690 100),Z3848,(R Z6286 u118 118)⟩,⟨⟨(R u90 (R u76 Z1436 76) 90),(R Z7724 u94 94),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,(R u127 Z3049 127),(R Z4883 u106 106),Z6745⟩⟩,⟨⟨⟨(R u40 Z371 40),(R (R Z6971 u70 70) u94 94),(R u40 Z371 40),(R u40 Z371 40)⟩,(R u40 Z2040 40),(R u127 Z3292 127),(R Z5305 u84 84)⟩,⟨⟨Z669,(R Z7127 u94 94),Z669,Z669⟩,(R u48 Z2364 48),Z3644,(R Z5850 u106 106)⟩,⟨⟨(R Z1181 u85 85),(R (R Z7586 u94 94) u118 118),(R Z1181 u85 85),(R Z1181 u85 85)⟩,(R u127 Z2834 127),(R Z4241 u84 84),Z6480⟩,⟨⟨Z1516,Z7833,Z1516,Z1516⟩,Z3094,(R (R Z5066 u84 84) u106 106),(R Z6807 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6817,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7845,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z3119,(R Z5095 u106 106)⟩,⟨⟨(R u1 Z426 1),(R Z6981 u70 70),(R u1 Z426 1),(R u1 Z426 1)⟩,Z2095,Z3318,Z5461⟩,⟨⟨Z690,(R Z7150 u118 118),Z690,Z690⟩,(R (R Z2397 u106 106) u112 112),Z3663,Z5872⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),Z7609,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,(R u127 Z2849 127),(R Z4751 u84 84),(R Z6524 u94 94)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6838 u94 94),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1782,(R u127 Z3165 127),Z5145⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z7030 u70 70),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,Z2149,Z3380,Z5651⟩,⟨⟨(R u79 Z747 79),Z7331,(R u79 Z747 79),(R u79 Z747 79)⟩,(R u113 Z2534 113),Z3756,(R Z6092 u70 70)⟩,⟨⟨(R u90 Z1324 90),(R Z7642 u94 94),(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u113 Z2940 113),(R Z4778 u84 84),Z6676⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6893 u70 70),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u100 (R u98 Z1858 98) 100),(R u63 (R Z3247 u47 47) 63),(R Z5235 u84 84)⟩,⟨⟨(R u76 Z599 76),(R Z7077 u85 85),(R u76 Z599 76),(R u76 Z599 76)⟩,(R u48 Z2243 48),Z3524,Z5707⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z7422 u85 85),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,(R u113 Z2636 113),Z3811,(R Z6234 u85 85)⟩,⟨⟨Z1399,(R (R Z7703 u94 94) u118 118),Z1399,Z1399⟩,(R Z2990 u26 26),Z4853,(R Z6723 u70 70)⟩⟩,⟨⟨⟨(R u79 Z331 79),(R (R (R Z6944 u70 70) u85 85) u118 118),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u102 (R u98 Z1955 98) 102),Z3264,(R Z5267 u84 84)⟩,⟨⟨(R u15 Z622 15),Z7113,(R u15 Z622 15),(R u15 Z622 15)⟩,Z2344,Z3601,(R Z5818 u106 106)⟩,⟨⟨Z979,(R Z7485 u85 85),Z979,Z979⟩,(R (R Z2750 u85 85) u118 118),Z3864,(R Z6328 u85 85)⟩,⟨⟨Z1456,(R Z7729 u94 94),Z1456,Z1456⟩,(R u127 Z3061 127),Z4891,(R Z6768 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6824,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7849 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z3123,(R Z5120 u106 106)⟩,⟨⟨(R u65 Z441 65),(R (R Z6988 u70 70) u94 94),(R u65 Z441 65),(R u65 Z441 65)⟩,Z2125,Z3327,Z5595⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z7163,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,(R u48 (R u40 Z2465 40) 48),Z3689,Z5996⟩,⟨⟨(R Z1259 u26 26),Z7626,(R Z1259 u26 26),(R Z1259 u26 26)⟩,Z2860,Z4757,Z6584⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6876 u118 118),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1789 u36 36),Z3195,Z5166⟩,⟨⟨(R u15 Z531 15),(R (R Z7034 u70 70) u118 118),(R u15 Z531 15),(R u15 Z531 15)⟩,Z2191,Z3417,Z5660⟩,⟨⟨(R u79 Z751 79),(R Z7344 u94 94),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u49 Z2546 49),Z3762,Z6108⟩,⟨⟨(R (R u90 Z1337 90) u94 94),Z7679,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,(R u113 Z2952 113),(R Z4783 u84 84),Z6692⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6920 u70 70),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R u100 Z1869 100) u104 104),(R u127 Z3251 127),(R Z5244 u84 84)⟩,⟨⟨(R u76 Z604 76),(R Z7081 u85 85),(R u76 Z604 76),(R u76 Z604 76)⟩,(R (R Z2266 u12 12) u36 36),Z3543,Z5730⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7433 u85 85),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R Z2668 u36 36),Z3817,Z6248⟩,⟨⟨(R (R Z1420 u12 12) u26 26),(R (R Z7710 u94 94) u118 118),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,(R u90 Z3004 90),Z4858,(R (R Z6729 u70 70) u118 118)⟩⟩,⟨⟨⟨(R u79 Z343 79),(R Z6962 u70 70),(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z2024 u104 104),(R u63 Z3269 63),(R (R Z5292 u84 84) u106 106)⟩,⟨⟨(R u79 Z647 79),Z7117,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u48 Z2349 48),Z3614,Z5826⟩,⟨⟨(R (R Z992 u18 18) u24 24),Z7573,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,(R (R Z2778 u22 22) u38 38),Z3875,Z6416⟩,⟨⟨(R (R Z1494 u85 85) u94 94),Z7790,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,Z3080,Z4897,(R Z6781 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6828,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1629,(R u63 Z3140 63),Z5127⟩,⟨⟨(R u65 Z450 65),(R Z7005 u70 70),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z2134 u97 97) u106 106),Z3353,(R Z5601 u106 106)⟩,⟨⟨(R u15 Z727 15),(R Z7170 u118 118),(R u15 Z727 15),(R u15 Z727 15)⟩,(R u49 Z2511 49),Z3718,(R Z6038 u70 70)⟩,⟨⟨(R u90 Z1265 90),Z7631,(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u88 Z2892 88),Z4766,Z6600⟩⟩,⟨⟨⟨Z141,Z6880,Z141,Z141⟩,(R u100 Z1799 100),Z3201,(R Z5173 u106 106)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z7057 u94 94),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R Z2210 u47 47),Z3458,Z5684⟩,⟨⟨(R u79 Z755 79),(R (R Z7351 u94 94) u118 118),(R u79 Z755 79),(R u79 Z755 79)⟩,(R u49 Z2610 49),Z3773,Z6136⟩,⟨⟨Z1366,(R Z7683 u118 118),Z1366,Z1366⟩,(R u113 Z2958 113),Z4836,Z6708⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z6930 u70 70) u118 118),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,(R Z1896 u38 38),(R u127 Z3255 127),(R Z5256 u84 84)⟩,⟨⟨(R u76 Z611 76),Z7099,(R u76 Z611 76),(R u76 Z611 76)⟩,(R u100 (R u76 Z2288 76) 100),Z3561,(R Z5737 u106 106)⟩,⟨⟨Z922,(R (R Z7441 u85 85) u94 94),Z922,Z922⟩,(R Z2673 u36 36),Z3842,Z6272⟩,⟨⟨(R u76 Z1426 76),(R Z7720 u94 94),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u63 Z3036 63),Z4880,Z6736⟩⟩,⟨⟨⟨(R u40 Z357 40),(R Z6968 u70 70),(R u40 Z357 40),(R u40 Z357 40)⟩,Z2029,(R u63 Z3273 63),(R Z5300 u84 84)⟩,⟨⟨(R u79 Z658 79),(R Z7123 u94 94),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2358,Z3619,(R Z5840 u106 106)⟩,⟨⟨(R Z1154 u24 24),(R Z7583 u94 94),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u63 Z2815 63),Z3883,(R Z6444 u118 118)⟩,⟨⟨Z1503,Z7811,Z1503,Z1503⟩,Z3087,(R Z5060 u84 84),(R (R Z6791 u85 85) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6834 u94 94),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u49 (R u1 Z1675 1) 49),(R u127 Z3154 127),Z5137⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z7014 u70 70) u118 118),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,Z2142,Z3373,Z5630⟩,⟨⟨(R u79 Z743 79),(R Z7304 u85 85),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u49 Z2518 49),Z3733,(R Z6072 u70 70)⟩,⟨⟨(R Z1287 u81 81),(R Z7638 u94 94),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u49 Z2914 49),(R Z4772 u84 84),Z6656⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R Z6886 u70 70) u85 85),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,(R u100 (R u98 Z1847 98) 100),(R (R Z3225 u94 94) u118 118),Z5186⟩,⟨⟨(R u79 Z556 79),(R Z7070 u85 85),(R u79 Z556 79),(R u79 Z556 79)⟩,Z2238,Z3498,Z5696⟩,⟨⟨(R u15 Z761 15),Z7392,(R u15 Z761 15),(R u15 Z761 15)⟩,(R u113 Z2624 113),Z3795,Z6156⟩,⟨⟨Z1389,(R Z7687 u118 118),Z1389,Z1389⟩,Z2977,Z4847,(R Z6718 u70 70)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z6938 u70 70) u85 85),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u102 Z1905 102),(R u127 Z3259 127),(R Z5262 u84 84)⟩,⟨⟨(R u76 Z615 76),(R Z7105 u118 118),(R u76 Z615 76),(R u76 Z615 76)⟩,(R Z2319 u47 47),Z3587,Z5750⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z7467 u85 85),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,(R (R Z2695 u84 84) u114 114),Z3854,(R Z6288 u118 118)⟩,⟨⟨(R u76 Z1439 76),(R (R Z7725 u94 94) u118 118),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u127 Z3050 127),(R Z4884 u106 106),(R Z6746 u118 118)⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u104 104),(R Z6977 u70 70),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,(R u48 (R u40 Z2050 40) 48),(R u127 Z3294 127),(R Z5310 u84 84)⟩,⟨⟨Z676,Z7137,Z676,Z676⟩,Z2367,Z3645,(R Z5851 u106 106)⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R Z7587 u94 94),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,(R u127 Z2837 127),(R Z4243 u84 84),(R Z6500 u94 94)⟩,⟨⟨(R (R Z1525 u22 22) u26 26),Z7836,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,Z3095,(R Z5070 u84 84),Z6810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6818 u94 94),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7846 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z3120,Z5099⟩,⟨⟨(R u65 Z434 65),(R (R Z6983 u70 70) u94 94),(R u65 Z434 65),(R u65 Z434 65)⟩,Z2102,Z3320,Z5462⟩,⟨⟨Z691,Z7158,Z691,Z691⟩,(R u127 (R u79 Z2443 79) 127),Z3665,Z5942⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R Z7610 u118 118),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,(R u127 Z2850 127),Z4753,(R (R Z6528 u94 94) u118 118)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6854 u118 118),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1785,(R u127 Z3166 127),Z5146⟩,⟨⟨(R u76 Z486 76),(R Z7031 u70 70),(R u76 Z486 76),(R u76 Z486 76)⟩,Z2152,Z3412,Z5652⟩,⟨⟨(R u79 Z748 79),(R Z7332 u94 94),(R u79 Z748 79),(R u79 Z748 79)⟩,(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z3758,(R (R Z6096 u70 70) u118 118)⟩,⟨⟨(R u90 (R u82 Z1328 82) 90),Z7659,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,(R u113 Z2943 113),(R Z4779 u84 84),Z6680⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z6896 u70 70),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u100 (R u98 Z1859 98) 100),(R u127 Z3248 127),(R Z5236 u84 84)⟩,⟨⟨(R u76 Z601 76),(R Z7078 u85 85),(R u76 Z601 76),(R u76 Z601 76)⟩,Z2245,Z3525,(R Z5725 u106 106)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z7429 u85 85),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,Z2645,Z3813,Z6242⟩,⟨⟨Z1401,(R Z7704 u94 94),Z1401,Z1401⟩,(R Z2991 u26 26),Z4854,(R Z6726 u70 70)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R (R Z6945 u70 70) u85 85),(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u118 118),(R u63 Z3265 63),(R (R Z5285 u84 84) u106 106)⟩,⟨⟨(R u15 Z634 15),Z7114,(R u15 Z634 15),(R u15 Z634 15)⟩,Z2345,Z3602,(R Z5820 u106 106)⟩,⟨⟨Z980,(R (R Z7486 u85 85) u118 118),Z980,Z980⟩,(R Z2774 u38 38),Z3866,(R Z6336 u85 85)⟩,⟨⟨Z1465,(R (R Z7730 u94 94) u118 118),Z1465,Z1465⟩,(R u127 Z3062 127),Z4892,Z6775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6825,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7850,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z3124,Z5124⟩,⟨⟨(R u65 Z446 65),(R (R Z6989 u70 70) u94 94),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z2130 u97 97) u106 106),Z3328,Z5596⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z7165 u118 118),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,(R u48 (R Z2477 u47 47) 48),Z3690,Z6020⟩,⟨⟨(R Z1260 u26 26),Z7627,(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u40 Z2871 40),Z4760,Z6588⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6877,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u100 Z1796 100),Z3196,Z5169⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z7035 u70 70),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z2193,Z3418,Z5661⟩,⟨⟨(R u79 Z752 79),(R Z7348 u94 94),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2594,Z3763,(R Z6112 u85 85)⟩,⟨⟨Z1341,(R Z7680 u118 118),Z1341,Z1341⟩,(R u113 Z2953 113),Z4811,(R Z6696 u118 118)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z6921 u70 70) u94 94),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,Z1871,(R u127 Z3252 127),(R Z5246 u84 84)⟩,⟨⟨(R u76 Z606 76),Z7095,(R u76 Z606 76),(R u76 Z606 76)⟩,(R u100 Z2276 100),Z3553,Z5731⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z7436 u85 85) u94 94),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R Z2670 u36 36),Z3823,(R Z6250 u94 94)⟩,⟨⟨(R u90 Z1421 90),(R Z7711 u94 94),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R (R Z3012 u106 106) u114 114),(R Z4876 u106 106),(R Z6730 u70 70)⟩⟩,⟨⟨⟨(R u79 Z344 79),(R Z6963 u70 70),(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z2025 u104 104),(R u63 (R u48 Z3270 48) 63),(R (R Z5295 u84 84) u106 106)⟩,⟨⟨(R u79 Z648 79),(R Z7119 u94 94),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u48 Z2351 48),Z3615,Z5829⟩,⟨⟨(R Z1046 u22 22),Z7574,(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R (R Z2779 u22 22) u38 38),Z3879,Z6428⟩,⟨⟨(R (R Z1495 u85 85) u94 94),(R Z7794 u118 118),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,Z3082,Z4901,(R (R Z6782 u85 85) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z6830 u94 94),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1630 u24 24),(R u127 Z3151 127),(R Z5131 u106 106)⟩,⟨⟨(R u65 Z452 65),(R Z7006 u70 70),(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z2135 u97 97),Z3357,Z5605⟩,⟨⟨(R u15 Z732 15),Z7171,(R u15 Z732 15),(R u15 Z732 15)⟩,(R u49 Z2514 49),Z3719,(R Z6040 u70 70)⟩,⟨⟨(R u90 Z1267 90),(R Z7632 u118 118),(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u88 Z2903 88),Z4767,Z6612⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z6881 u118 118),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u100 Z1800 100),Z3209,(R Z5175 u106 106)⟩,⟨⟨(R u79 Z550 79),Z7064,(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z2212 u47 47),Z3463,Z5686⟩,⟨⟨(R u79 Z757 79),(R Z7368 u118 118),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u113 Z2621 113),Z3774,Z6140⟩,⟨⟨Z1375,Z7684,Z1375,Z1375⟩,Z2961,Z4837,(R Z6712 u118 118)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R Z6931 u70 70),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,(R u102 Z1899 102),(R u127 Z3256 127),(R Z5257 u84 84)⟩,⟨⟨(R u76 Z612 76),Z7102,(R u76 Z612 76),(R u76 Z612 76)⟩,Z2295,Z3577,Z5740⟩,⟨⟨Z941,(R (R Z7443 u85 85) u94 94),Z941,Z941⟩,(R u100 Z2679 100),Z3845,Z6276⟩,⟨⟨(R u76 Z1430 76),(R (R Z7721 u94 94) u118 118),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u63 Z3037 63),Z4881,(R Z6737 u94 94)⟩⟩,⟨⟨⟨(R u40 Z360 40),(R (R Z6969 u70 70) u118 118),(R u40 Z360 40),(R u40 Z360 40)⟩,(R u48 (R u40 Z2038 40) 48),(R u63 (R u48 Z3274 48) 63),(R Z5301 u84 84)⟩,⟨⟨(R u79 Z659 79),(R Z7125 u94 94),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u48 Z2360 48),Z3620,(R Z5844 u106 106)⟩,⟨⟨(R u88 Z1161 88),(R Z7584 u94 94),(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u63 Z2824 63),Z3885,Z6448⟩,⟨⟨Z1504,(R Z7815 u118 118),Z1504,Z1504⟩,Z3089,(R Z5061 u84 84),(R Z6792 u85 85)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z6835 u94 94),Z88,Z88⟩,(R u49 (R u1 Z1678 1) 49),(R u127 Z3162 127),Z5140⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z7015 u70 70),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,Z2143,Z3375,(R Z5635 u106 106)⟩,⟨⟨(R u79 Z744 79),(R (R Z7305 u85 85) u118 118),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u49 Z2524 49),Z3735,(R Z6080 u70 70)⟩,⟨⟨(R u90 (R u82 Z1316 82) 90),(R Z7639 u94 94),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,(R u49 Z2920 49),(R Z4773 u84 84),Z6660⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z6888 u70 70),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u100 (R u98 Z1848 98) 100),(R (R Z3227 u94 94) u118 118),Z5190⟩,⟨⟨(R u79 Z557 79),(R (R Z7071 u85 85) u94 94),(R u79 Z557 79),(R u79 Z557 79)⟩,Z2240,Z3510,Z5701⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z7395 u118 118),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,(R u113 Z2633 113),Z3797,Z6160⟩,⟨⟨Z1390,(R Z7700 u94 94),Z1390,Z1390⟩,(R Z2987 u26 26),Z4848,(R Z6719 u70 70)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z6941 u70 70) u85 85),(R u15 Z309 15),(R u15 Z309 15)⟩,(R u102 Z1906 102),(R u127 Z3260 127),(R Z5263 u84 84)⟩,⟨⟨(R u76 Z616 76),Z7106,(R u76 Z616 76),(R u76 Z616 76)⟩,Z2328,Z3589,Z5751⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z7479 u85 85),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,(R u49 Z2706 49),Z3860,Z6290⟩,⟨⟨Z1447,(R Z7726 u94 94),Z1447,Z1447⟩,(R u127 Z3051 127),(R Z4886 u106 106),Z6747⟩⟩,⟨⟨⟨Z406,(R Z6978 u70 70),Z406,Z406⟩,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u127 Z3295 127),(R Z5311 u84 84)⟩,⟨⟨Z682,(R Z7143 u118 118),Z682,Z682⟩,(R u102 Z2382 102),Z3649,(R Z5852 u106 106)⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z7602,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,(R u127 Z2840 127),Z4637,(R Z6512 u94 94)⟩,⟨⟨(R (R Z1526 u22 22) u26 26),Z7839,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,Z3096,(R Z5071 u84 84),Z6813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16282 ok16282)
