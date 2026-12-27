import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s35227 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 127552744914956) (lf 57349)) (node (lf 2214830097) (lf 138551552344128) (lf 2214830097) (lf 2214830097)) (node (lf 138001260109995) (lf 100066832859176) (lf 138001260109995) (lf 138001260109995)) (node (lf 7449976939) (lf 1004396184787566604) (lf 7449976939) (lf 7449976939))) (node (node (lf 92918464454791) (lf 3342691) (lf 8707745998485074772004) (lf 92918464454791)) (node (lf 2751766537) (lf 79169132544016) (lf 2751766537) (lf 2751766537)) (node (lf 12175328519691862294538) (lf 1080958476622889004) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 141303419347177) (lf 14966636582) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5435957257) (lf 107212048367632) (lf 9003056040948131495986) (lf 5435957257)) (node (lf 3154485289) (lf 1080956277062172696) (lf 3154485289) (lf 3154485289)) (node (lf 1613973) (lf 1080962874132316212) (lf 1613973) (lf 1613973)) (node (lf 16980599019) (lf 14967079004) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428896601853558792) (lf 837764099630121004) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 99517816152213) (lf 6862963500321660567580) (lf 99517816152213) (lf 99517816152213)) (node (lf 1876163) (lf 786518) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 6051198663690790535176) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335431) (lf 3195205) (lf 7674647256766074994708) (lf 1335431)) (node (lf 1368227) (lf 119859854442586) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 11275272232) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 1004393986301149204) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 3482023) (lf 7231952430489609371686) (lf 9597722763)) (node (lf 128105521160357) (lf 819734301314039824) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028197523471) (lf 102258876825646) (lf 61028197523471) (lf 61028197523471)) (node (lf 7718199347) (lf 1004418177033715754) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422724115) (lf 1597464) (lf 8560226100085774745656) (lf 3422724115)) (node (lf 4362412049) (lf 113254932529176) (lf 4362412049) (lf 4362412049)) (node (lf 67626072694859) (lf 131953610063926) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366109) (lf 945863686705791044) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111115) (lf 4295344163) (lf 14698111115) (lf 14698111115)) (node (lf 93696104730989123407855638) (lf 98966515908636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047258149) (lf 131948912312406) (lf 7047258149) (lf 7047258149)) (node (lf 3260685) (lf 8560036922513145774088) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630683653) (lf 3490127) (lf 9003056024455457079316) (lf 4630683653)) (node (lf 99517413499013) (lf 9663873040) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 810742497369554988) (lf 1630279) (lf 1630279)) (node (lf 139104396091565) (lf 1004417076045676564) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 86321394720907) (lf 3391869) (lf 97867943788586) (lf 86321394720907)) (node (lf 129204227498123) (lf 1134986279256588304) (lf 129204227498123) (lf 129204227498123)) (node (lf 1513271053890756624) (lf 983086) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 13724936101522781798452) (lf 945860937054306354) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1220629) (lf 819744752848519196) (lf 120959567364166) (lf 1220629)) (node (lf 102816619602099) (lf 12482723864) (lf 102816619602099) (lf 102816619602099)) (node (lf 68725718605853) (lf 119859250413626) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 1062972120894373958) (lf 1007735) (lf 1007735))) (node (node (lf 88521223348365) (lf 107214464008244) (lf 88521223348365) (lf 88521223348365)) (node (lf 35737953558581) (lf 1134992876326354972) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892455) (lf 1004384089891045384) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 111059801817096) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764852231) (lf 3490139) (lf 7674674287159932289060) (lf 4764852231)) (node (lf 819747502366670982) (lf 702640714760290320) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1630345) (lf 94566053576748) (lf 1630345) (lf 1630345)) (node (lf 16175194343) (lf 1004410480049553444) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723143) (lf 107212047581200) (lf 114361155321906) (lf 5301723143)) (node (lf 59926403915789) (lf 1080943083460100112) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309182611) (lf 102266661453876) (lf 16309182611) (lf 16309182611)) (node (lf 16577880247) (lf 1062954527768805432) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 878301994170105896) (lf 134156257230956) (lf 1237015)) (node (lf 31339638579237) (lf 119853210615832) (lf 31339638579237) (lf 31339638579237)) (node (lf 12986944728738600452128) (lf 138546787303488) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1827007) (lf 1062963874087403600) (lf 1827007) (lf 1827007))) (node (node (lf 1319067) (lf 981891933633462330) (lf 1319067) (lf 1319067)) (node (lf 35737953443865) (lf 774711501327269928) (lf 35737953443865) (lf 35737953443865)) (node (lf 66528037642343) (lf 909832137216704520) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227943) (lf 8560027917512914272268) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548869) (lf 3391803) (lf 8117504218126684389388) (lf 548869)) (node (lf 4362346521) (lf 14631329882) (lf 4362346521) (lf 4362346521)) (node (lf 1126004372998078618) (lf 102265856147496) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7449960523) (lf 12818939916) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731907717) (lf 3260777) (lf 8117504231320823922724) (lf 9731907717)) (node (lf 57727112224777) (lf 79171280027664) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053962173398212802) (lf 98960341893166) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1153054011731837160) (lf 1004423674323501094) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 88520417976457) (lf 94568939094040) (lf 114361557975096) (lf 88520417976457)) (node (lf 4362461225) (lf 837764092583575576) (lf 4362461225) (lf 4362461225)) (node (lf 16443482261) (lf 9298239976024551850036) (lf 16443482261) (lf 16443482261)) (node (lf 16846315707) (lf 15839256684) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946378259) (lf 11544059948) (lf 1946378259) (lf 1946378259)) (node (lf 134702591025317) (lf 8043555121041219354652) (lf 134702591025317) (lf 134702591025317)) (node (lf 1892547) (lf 14630518874) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 9002677715489687502856) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3342661) (lf 108861583835156) (lf 1597579)) (node (lf 29140078370853) (lf 13087211616) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 810742494416715820) (lf 1614019) (lf 1614019)) (node (lf 68727060930605) (lf 1004400583371014164) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476787339) (lf 3277173) (lf 8560118003799113007142) (lf 11476787339)) (node (lf 1044936279962468516) (lf 819734305072136208) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8781650092566125297862) (lf 524334) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880275) (lf 1098983323848310826) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570256915) (lf 119859854393368) (lf 8707908139066776682552) (lf 5570256915)) (node (lf 11215908652483279650832) (lf 138546786975768) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 104576584825608357357895706) (lf 1080963973643943990) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025498824900700) (lf 1062957277017636932) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 15944730714125) (lf 1597486) (lf 15944730714125) (lf 15944730714125)) (node (lf 135802102669491) (lf 100066027552796) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852564549) (lf 1135039055815114848) (lf 7852564549) (lf 7852564549)) (node (lf 3178773) (lf 7748434226463977652232) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074084997) (lf 3293521) (lf 7674593222366639472676) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 1080943082922508304) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503843527) (lf 100067101294636) (lf 15503843527) (lf 15503843527)) (node (lf 1080994218402152620) (lf 1062972117538930708) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 95117487743109) (lf 3359103) (lf 108863060230186) (lf 95117487743109)) (node (lf 8633913990596238000266) (lf 9664462864) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16174948497) (lf 6443155502) (lf 16174948497) (lf 16174948497)) (node (lf 16443662517) (lf 1062972119552196658) (lf 16443662517) (lf 16443662517))) (node (node (lf 29138736029701) (lf 107212853215260) (lf 127556905664586) (lf 29138736029701)) (node (lf 133603213615283) (lf 119852807749656) (lf 133603213615283) (lf 133603213615283)) (node (lf 14832853149) (lf 13825065024) (lf 14832853149) (lf 14832853149)) (node (lf 2105583) (lf 1004417079669555274) (lf 2105583) (lf 2105583))) (node (node (lf 8117288054694580748428) (lf 1135014320561684532) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35737953558569) (lf 10469769244) (lf 35737953558569) (lf 35737953558569)) (node (lf 6912794663) (lf 860280996443275272) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 129751499767816) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208302727) (lf 3342685) (lf 107763145932836) (lf 11208302727)) (node (lf 1035927981061849222) (lf 6715371526736136437776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027366537) (lf 119858310889516) (lf 14027366537) (lf 14027366537)) (node (lf 1080995317913796814) (lf 1004413778584485924) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 13892722831) (lf 810737552788455440) (lf 129754318340146) (lf 13892722831)) (node (lf 130303739076749) (lf 85764994203672) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728709) (lf 981883680853590068) (lf 1728709) (lf 1728709)) (node (lf 70926621122665) (lf 13153894463) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838675991) (lf 92363473551400) (lf 9003002007648207601732) (lf 5838675991)) (node (lf 64324987412517) (lf 8053850136) (lf 64324987412517) (lf 64324987412517)) (node (lf 843877) (lf 8053850176) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 1098993770618060882) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826977) (lf 548928) (lf 1826977) (lf 1826977)) (node (lf 101717107974313) (lf 92363272077352) (lf 101717107974313) (lf 101717107974313)) (node (lf 108807751488355205487820840) (lf 1004418174752014344) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195179) (lf 97865930522636) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 7305649324896429572116) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 16107462768) (lf 6510092321) (lf 6510092321)) (node (lf 532543) (lf 1080956277062369320) (lf 532543) (lf 532543)) (node (lf 16040960235) (lf 1004413776973873164) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 3195245) (lf 8707854084876131860516) (lf 1138699)) (node (lf 57728185999369) (lf 6715425569931664982032) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634058124478159274122) (lf 1135006070465789998) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1153054011597586640) (lf 860288695306485802) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 7674566190327676371080) (lf 13086605336) (lf 134152767569976) (lf 7674566190327676371080)) (node (lf 7583834159) (lf 1080958476085461016) (lf 7583834159) (lf 7583834159)) (node (lf 47834326425623) (lf 100062001102902) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298289549712696230074) (lf 16376389748) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85232590957988797898440714) (lf 94564442800163) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1098979476296319140) (lf 819740897712652316) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1925283) (lf 16107044960) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 90169080578056) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3293511) (lf 120956211920916) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 702640708586242064) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 927836086473179180) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314407980) (lf 12819005460) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13624500363) (lf 3375481) (lf 114360350015526) (lf 13624500363)) (node (lf 1044936279962452104) (lf 837748701971038224) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8781650092016033906830) (lf 131948912050222) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 12819251250) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 138551552344088) (lf 115461874925636) (lf 12013707411)) (node (lf 32439284441139) (lf 98962489376792) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956933029675210) (lf 9298239977124063477814) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224653533) (lf 1004413780866187334) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10477894764999764770828) (lf 13087211566) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 135801968418983) (lf 102265050841116) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443580645) (lf 122606552866852) (lf 16443580645) (lf 16443580645)) (node (lf 3326229) (lf 7231952413996934955016) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074183301) (lf 3227987) (lf 97867541135396) (lf 11074183301)) (node (lf 56628540203047) (lf 6641530507245635469328) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027382981) (lf 837764092986343468) (lf 14027382981) (lf 14027382981)) (node (lf 1957999) (lf 1004396186398179364) (lf 1957999) (lf 1957999))) (node (node (lf 774698310208405636) (lf 3506559) (lf 127554758180906) (lf 774698310208405636)) (node (lf 3020251149) (lf 927820694518611984) (lf 3020251149) (lf 3020251149)) (node (lf 50033618214931) (lf 138546787385390) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443547829) (lf 882810542673657912) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339626131) (lf 107212853477404) (lf 129756331606096) (lf 99516339626131)) (node (lf 133602945163411) (lf 138546787123224) (lf 133602945163411) (lf 133602945163411)) (node (lf 1826911) (lf 16107044928) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 1062960575552520266) (lf 2056431) (lf 2056431))) (node (node (lf 990879889489035404) (lf 100060054945846) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 66524279136297) (lf 85768350122012) (lf 66524279136297) (lf 66524279136297)) (node (lf 15638257831) (lf 1004403881100640264) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 8117504215927661133832) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 115459727441956) (lf 13356032135)) (node (lf 22542605918217) (lf 774698303832293392) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712265) (lf 138550008840236) (lf 1712265) (lf 1712265)) (node (lf 7584194665) (lf 1004418176631062564) (lf 7584194665) (lf 7584194665))) (node (node (lf 1187857) (lf 107212047908880) (lf 8560172053591711318066) (lf 1187857)) (node (lf 129753983303820) (lf 85768349646872) (lf 129753983303820) (lf 129753983303820)) (node (lf 16443482323) (lf 1135006070465888308) (lf 16443482323) (lf 16443482323)) (node (lf 13872528070710259417144) (lf 13289119814) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12282159239) (lf 92369916264488) (lf 9003002008747719229510) (lf 12282159239)) (node (lf 64325255864341) (lf 756690502392545308) (lf 64325255864341) (lf 64325255864341)) (node (lf 942183) (lf 138546787582016) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 1099008064269221996) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826971) (lf 119859854393408) (lf 1826971) (lf 1826971)) (node (lf 101717040857256) (lf 1080956277062221864) (lf 101717040857256) (lf 101717040857256)) (node (lf 132506789404841) (lf 1062954524547579912) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244337) (lf 8707691942095406694412) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 93468420816916) (lf 1335429)) (node (lf 319523) (lf 981897981551394894) (lf 319523) (lf 319523)) (node (lf 1564859) (lf 11274993704) (lf 1564859) (lf 1564859)) (node (lf 16040943819) (lf 1098983321835044876) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885804043) (lf 3342701) (lf 93469628776486) (lf 2885804043)) (node (lf 101716168335497) (lf 810727103535677456) (lf 101716168335497) (lf 101716168335497)) (node (lf 61028331806791) (lf 100062001020974) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986896979) (lf 882810541734133802) (lf 7986896979) (lf 7986896979))) (node (node (lf 936836693155217544) (lf 4496818200) (lf 9002893914660080746552) (lf 936836693155217544)) (node (lf 7583670313) (lf 100059182383128) (lf 7583670313) (lf 7583670313)) (node (lf 51133398278219) (lf 113261912113206) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732019293) (lf 909834889686761540) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14698127515) (lf 94568939716652) (lf 14698127515) (lf 14698127515)) (node (lf 1098979476296204436) (lf 85768349794332) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1876069) (lf 138554572243056) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 9002749773083725561864) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 9002893894868871446548) (lf 1409392645)) (node (lf 125905692598437) (lf 810727101253746704) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459221259480481796) (lf 94566053429292) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132507057873069) (lf 1004410478975811604) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9887652990688889487364) (lf 3539321) (lf 134151559610406) (lf 9887652990688889487364)) (node (lf 90068884532266470469812234) (lf 79170609086480) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62127843434513) (lf 704558) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867109) (lf 891817741525762098) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12013756563) (lf 878296495806578716) (lf 134153572876356) (lf 12013756563)) (node (lf 63225610002451) (lf 12214255640) (lf 63225610002451) (lf 63225610002451)) (node (lf 9224371956382669815962) (lf 102262634971194) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975708) (lf 990900782491205702) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10478164982626875768844) (lf 107214463828020) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 9076653869361651925142) (lf 981870486714056732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15906676901) (lf 122609640030271) (lf 15906676901) (lf 15906676901)) (node (lf 3522841) (lf 8707691939896383438856) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1006706695) (lf 3359063) (lf 8560090981101837107236) (lf 1006706695)) (node (lf 100616656707719) (lf 85771570872336) (lf 100616656707719) (lf 100616656707719)) (node (lf 1712327) (lf 94563771875372) (lf 1712327) (lf 1712327)) (node (lf 7449927727) (lf 1004403882979688484) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 107214463729699) (lf 101167015591986) (lf 1171471)) (node (lf 59926403964941) (lf 1134986279256768528) (lf 59926403964941) (lf 59926403964941)) (node (lf 12470512451469747699730) (lf 819754092523339828) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147479) (lf 936853738202202168) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312389) (lf 1135014318951071772) (lf 129757136912476) (lf 10537312389)) (node (lf 8929043885775664726162) (lf 786456) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778319) (lf 113257751363648) (lf 778319) (lf 778319)) (node (lf 2023647) (lf 945870283775557712) (lf 2023647) (lf 2023647))) (node (node (lf 188431) (lf 102265520652346) (lf 188431) (lf 188431)) (node (lf 66524816023605) (lf 774711497971826728) (lf 66524816023605) (lf 66524816023605)) (node (lf 16577781927) (lf 882810539452432392) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 81373255860236) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13745036271621) (lf 3539297) (lf 134151425392676) (lf 13745036271621)) (node (lf 7046766631) (lf 8855211853688846254096) (lf 7046766631) (lf 7046766631)) (node (lf 50033081278475) (lf 1135001672419557420) (lf 50033081278475) (lf 50033081278475)) (node (lf 8657969233) (lf 1062972118612672548) (lf 8657969233) (lf 8657969233))) (node (node (lf 18143082815497) (lf 981891930814890000) (lf 9002947954557074407474) (lf 18143082815497)) (node (lf 3154436111) (lf 819747494782369816) (lf 3154436111) (lf 3154436111)) (node (lf 1810629) (lf 12080382004) (lf 1810629) (lf 1810629)) (node (lf 8389615707) (lf 14093639762) (lf 8389615707) (lf 8389615707))) (node (node (lf 31337759285257) (lf 107213926809644) (lf 9003074085033454960744) (lf 31337759285257)) (node (lf 11363716797751741415444) (lf 756690505747988508) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 106994141370981130044981282) (lf 131955220676686) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657838145) (lf 6789032397843495747592) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826959) (lf 13087014976) (lf 1826959) (lf 1826959)) (node (lf 67623924949035) (lf 810740296198815784) (lf 67623924949035) (lf 67623924949035)) (node (lf 15638241449) (lf 1004384090159480844) (lf 15638241449) (lf 15638241449)) (node (lf 3326259) (lf 111060070252556) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 90117) (lf 3506487) (lf 129751768203276) (lf 90117)) (node (lf 4362346525) (lf 13826023502) (lf 4362346525) (lf 4362346525)) (node (lf 138001260044443) (lf 8855256902879259574312) (lf 138001260044443) (lf 138001260044443)) (node (lf 8255283307) (lf 1004400582834143244) (lf 8255283307) (lf 8255283307))) (node (node (lf 9731907719) (lf 3178857) (lf 9002893903664964468772) (lf 9731907719)) (node (lf 7046766629) (lf 9664053264) (lf 7046766629) (lf 7046766629)) (node (lf 129207314800843) (lf 9298239971626505338924) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057856721) (lf 1004410480183771174) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 82209907356971112272592904) (lf 89620666875928) (lf 107764488110136) (lf 82209907356971112272592904)) (node (lf 4362461229) (lf 92367030124568) (lf 4362461229) (lf 4362461229)) (node (lf 2007189) (lf 981883681256456244) (lf 2007189) (lf 2007189)) (node (lf 16980599003) (lf 15570821224) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428900450345598984) (lf 878304193461829676) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 134702322573477) (lf 774704902110019612) (lf 134702322573477) (lf 134702322573477)) (node (lf 1876131) (lf 16107044950) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 6567707497755597504520) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 3227973) (lf 8560090972305744085012) (lf 1597575)) (node (lf 1400995) (lf 119859854639194) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 138549740404776) (lf 581699) (lf 581699)) (node (lf 9224444023324234301610) (lf 860280997248581652) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403029131) (lf 3178869) (lf 7305739406784581795878) (lf 10403029131)) (node (lf 128104447385737) (lf 100065222246416) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929465358) (lf 102261024309294) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 1004423674591936554) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570207763) (lf 113262784528408) (lf 8707800052675719594040) (lf 5570207763)) (node (lf 7583834153) (lf 6442827800) (lf 7583834153) (lf 7583834153)) (node (lf 50033349713947) (lf 12214796342) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102025499227619436) (lf 1004418178778546244) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14698373275) (lf 4496818222) (lf 14698373275) (lf 14698373275)) (node (lf 93696104730989123407757334) (lf 810733701276532764) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852630117) (lf 1080983764853325914) (lf 7852630117) (lf 7852630117)) (node (lf 3293453) (lf 93467615510536) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3178833) (lf 6789149506826970382372) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 927820693310210064) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 47834057990151) (lf 8855247897879028072492) (lf 47834057990151) (lf 47834057990151)) (node (lf 139104127590573) (lf 1004418175557320724) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95117487743115) (lf 3416479) (lf 8560090984400371990570) (lf 95117487743115)) (node (lf 837764100167843978) (lf 113259361976336) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16174948559) (lf 16912449582) (lf 16174948559) (lf 16174948559)) (node (lf 13724936103172250566708) (lf 1004418177570586674) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 15944596496403) (lf 878301993364799516) (lf 127556637229126) (lf 15944596496403)) (node (lf 100617462112403) (lf 524312) (lf 100617462112403) (lf 100617462112403)) (node (lf 68725987057693) (lf 12483035194) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 1098987173548294214) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506840682637) (lf 981891933230809140) (lf 121506840682637) (lf 121506840682637)) (node (lf 31339772813353) (lf 113260167282716) (lf 31339772813353) (lf 31339772813353)) (node (lf 7449944167) (lf 860277697908342792) (lf 7449944167) (lf 7449944167)) (node (lf 3490077) (lf 114358336749576) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764917767) (lf 3539291) (lf 8117396144929766834212) (lf 4764917767)) (node (lf 1035927981128999074) (lf 9297861653864642740240) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15637995657) (lf 1135001672419377196) (lf 15637995657) (lf 15637995657)) (node (lf 16175194319) (lf 891817740586237988) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301985295) (lf 878287698908119056) (lf 115460666966066) (lf 5301985295)) (node (lf 95119232770189) (lf 9298239956233342550032) (lf 95119232770189) (lf 95119232770189)) (node (lf 133605361344659) (lf 12080119860) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781943) (lf 1062972119954849848) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910035) (lf 837761900606865448) (lf 8117459212916736180292) (lf 1677910035)) (node (lf 31339638579221) (lf 119854821228568) (lf 31339638579221) (lf 31339638579221)) (node (lf 12987084341976450695200) (lf 119853210615872) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445859000902036996286) (lf 1099000918584492112) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319063) (lf 102265521111098) (lf 1319063) (lf 1319063)) (node (lf 66524816023593) (lf 8855211866882985787432) (lf 66524816023593) (lf 66524816023593)) (node (lf 62129454243881) (lf 1004413776705437704) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309863) (lf 91268860657676) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 90119) (lf 3440955) (lf 8560280119092047478796) (lf 90119)) (node (lf 6509830169) (lf 786467) (lf 6509830169) (lf 6509830169)) (node (lf 1126004372998013082) (lf 11274813480) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7449960491) (lf 14966423564) (lf 7449960491) (lf 7449960491))) (node (node (lf 11342520453) (lf 3309929) (lf 8560226089090658467876) (lf 11342520453)) (node (lf 3825541129) (lf 1080943082922688528) (lf 3825541129) (lf 3825541129)) (node (lf 981897982089117834) (lf 12080021550) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1085498367919587536) (lf 1062972118746890278) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114908697043081) (lf 107213926793240) (lf 120958627840056) (lf 114908697043081)) (node (lf 3154452497) (lf 94562295316504) (lf 3154452497) (lf 3154452497)) (node (lf 16443285653) (lf 837769590544482358) (lf 16443285653) (lf 16443285653)) (node (lf 16846250203) (lf 15838576735) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 13087637548) (lf 3959660571) (lf 3959660571)) (node (lf 134702591025301) (lf 774704904257503260) (lf 134702591025301) (lf 134702591025301)) (node (lf 1892515) (lf 131956025983066) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 6125057697579801018376) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3162439) (lf 111060607123476) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 138551552344160) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630403) (lf 819749693805674540) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314408036) (lf 860288693830090772) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624270987) (lf 3309941) (lf 8707691956389057855526) (lf 13624270987)) (node (lf 1044928033423917192) (lf 837748699823554576) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8191291231262545068174) (lf 113254932676654) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880243) (lf 1099000916034355242) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570453523) (lf 13087014936) (lf 108864805060676) (lf 5570453523)) (node (lf 11216124825265393434640) (lf 819754091852234776) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 121510733439179) (lf 1080963973644025910) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245805) (lf 1062972120760156228) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 18143888187405) (lf 119859854393390) (lf 18143888187405) (lf 18143888187405)) (node (lf 101717107859607) (lf 819740900531290140) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852564517) (lf 138546787582048) (lf 7852564517) (lf 7852564517)) (node (lf 3195157) (lf 8117369107938839773192) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000375941) (lf 3342673) (lf 8117315080136474017828) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 79172890460176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893165191) (lf 819749696624312364) (lf 13893165191) (lf 13893165191)) (node (lf 1135039063399415980) (lf 1099000914557960212) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 95118293082253) (lf 3383707) (lf 111062083518506) (lf 95118293082253)) (node (lf 1053944578863022218) (lf 131951059927056) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131955422773392) (lf 131948912230446) (lf 131955422773392) (lf 131955422773392)) (node (lf 16980549861) (lf 1099000916571226162) (lf 16980549861) (lf 16980549861))) (node (node (lf 83417800140907063963435012) (lf 927848736091652124) (lf 129755928952906) (lf 83417800140907063963435012)) (node (lf 133602810945683) (lf 6442975256) (lf 133602810945683) (lf 133602810945683)) (node (lf 139103053766813) (lf 704576) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 1004418179181199434) (lf 2105567) (lf 2105567))) (node (node (lf 990879889489084564) (lf 837769597188259894) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35737953558553) (lf 131951865233436) (lf 35737953558553) (lf 35737953558553)) (node (lf 16040927463) (lf 860285394489851912) (lf 16040927463) (lf 16040927463)) (node (lf 3440927) (lf 134149546344456) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 108862657576996) (lf 13355786375)) (node (lf 1384489) (lf 756683906530738192) (lf 1384489) (lf 1384489)) (node (lf 1908933) (lf 11543511084) (lf 1908933) (lf 1908933)) (node (lf 1974385) (lf 936853736860024868) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 878300893047848976) (lf 134152364916786) (lf 13892706443)) (node (lf 95119165653132) (lf 85766202163224) (lf 95119165653132) (lf 95119165653132)) (node (lf 2007251) (lf 98962489475124) (lf 2007251) (lf 2007251)) (node (lf 66528306077753) (lf 13154902084) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838659603) (lf 107213658521640) (lf 9003056050843736145988) (lf 5838659603)) (node (lf 64324987412501) (lf 138546787385368) (lf 64324987412501) (lf 64324987412501)) (node (lf 876645) (lf 138546787385408) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 1099000918718709842) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269911) (lf 1597504) (lf 1269911) (lf 1269911)) (node (lf 101717040857256) (lf 11274666024) (lf 101717040857256) (lf 101717040857256)) (node (lf 13282160193960349040680) (lf 990896930509520904) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326251) (lf 101164465455116) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 7674584206371291693076) (lf 1106053)) (node (lf 10805813393) (lf 1597560) (lf 10805813393) (lf 10805813393)) (node (lf 516155) (lf 92367030321192) (lf 516155) (lf 516155)) (node (lf 16846266603) (lf 1004418175020449804) (lf 16846266603) (lf 16846266603))) (node (node (lf 1006739467) (lf 3244397) (lf 8707908128071660404772) (lf 1006739467)) (node (lf 101716168335525) (lf 6862999522521609830416) (lf 101716168335525) (lf 101716168335525)) (node (lf 1695823) (lf 100059853537326) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 1004403883382341674) (lf 1990771) (lf 1990771))) (node (node (lf 936828446616682632) (lf 107214463729688) (lf 7674728341350577111096) (lf 936828446616682632)) (node (lf 7583686673) (lf 94566053412888) (lf 7583686673) (lf 7583686673)) (node (lf 12618104422856248672278) (lf 1080963973643763766) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072701) (lf 891820491177246788) (lf 2072701) (lf 2072701))) (node (node (lf 10537361555) (lf 94568939520044) (lf 10537361555) (lf 10537361555)) (node (lf 1098979476296319124) (lf 85766202310684) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1990851) (lf 983136) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 7674584199774221926408) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 127553281785876) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 756683904919994384) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 178127595151426) (lf 94563771727916) (lf 178127595151426) (lf 178127595151426)) (node (lf 13429788191944845590572) (lf 9932890132) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 120957419880486) (lf 7453250302387237781643)) (node (lf 1400875) (lf 8855274904083629555728) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 8053588014) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 14966734898) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 756694358065217564) (lf 120959433146436) (lf 14161191059)) (node (lf 63225610018867) (lf 1080962874132037656) (lf 63225610018867) (lf 63225610018867)) (node (lf 8191345281055680184474) (lf 12482773050) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527069) (lf 1004417079401119814) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127537679366701088780) (lf 138551552344110) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 135801968418967) (lf 10469507100) (lf 135801968418967) (lf 135801968418967)) (node (lf 15638241445) (lf 105014367084580) (lf 15638241445) (lf 15638241445)) (node (lf 3375385) (lf 7453313342881852227592) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221798021) (lf 3277139) (lf 7231925407792333471780) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 6715317483540607893520) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630405) (lf 837764095133827116) (lf 1630405) (lf 1630405)) (node (lf 7584211023) (lf 860285396368900132) (lf 7584211023) (lf 7584211023))) (node (node (lf 774704907479523466) (lf 3539327) (lf 129753781469226) (lf 774704907479523466)) (node (lf 7315234859) (lf 8855364976076177129488) (lf 7315234859) (lf 7315234859)) (node (lf 63227757748243) (lf 131949449314350) (lf 63227757748243) (lf 63227757748243)) (node (lf 1135041812513980596) (lf 1004410481391730744) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10537312403) (lf 1080971123422527516) (lf 134154378182736) (lf 10537312403)) (node (lf 133603213598867) (lf 13825064984) (lf 133603213598867) (lf 133603213598867)) (node (lf 794719) (lf 983104) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 1062972121162809418) (lf 2056415) (lf 2056415))) (node (node (lf 270359) (lf 107214598045750) (lf 270359) (lf 270359)) (node (lf 66524279136281) (lf 1080949679992864796) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040911047) (lf 12818907144) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 9003001974662858768392) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 120957285662756) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 774698305040252944) (lf 57727112241189) (lf 57727112241189)) (node (lf 1908873) (lf 927836087681400876) (lf 1908873) (lf 1908873)) (node (lf 7584194641) (lf 1004423674189283364) (lf 7584194641) (lf 7584194641))) (node (node (lf 9346855575561) (lf 13087408144) (lf 9002893911361545863218) (lf 9346855575561)) (node (lf 129753983254668) (lf 1134992876326060056) (lf 129753983254668) (lf 129753983254668)) (node (lf 14832787605) (lf 113261777895476) (lf 14832787605) (lf 14832787605)) (node (lf 2056315) (lf 14966898758) (lf 2056315) (lf 2056315))) (node (node (lf 100065692762246) (lf 107213658980392) (lf 8117513262709334491216) (lf 100065692762246)) (node (lf 64324987297813) (lf 756690503600504860) (lf 64324987297813) (lf 64324987297813)) (node (lf 843843) (lf 13825130574) (lf 843843) (lf 843843)) (node (lf 8658034753) (lf 1099008066416705644) (lf 8658034753) (lf 8658034753))) (node (node (lf 1237135) (lf 6442975267) (lf 1237135) (lf 1237135)) (node (lf 12416630952) (lf 92367030173736) (lf 12416630952) (lf 12416630952)) (node (lf 15638257833) (lf 1062972116733624328) (lf 15638257833) (lf 15638257833)) (node (lf 3326257) (lf 9002839847275296391180) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 97866467393556) (lf 1597573)) (node (lf 352291) (lf 113262784675918) (lf 352291) (lf 352291)) (node (lf 1564855) (lf 119858042454056) (lf 1564855) (lf 1564855)) (node (lf 16040943787) (lf 1099000914021089292) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033287691) (lf 3211631) (lf 97867675353126) (lf 5033287691)) (node (lf 128105521160359) (lf 810727104206766096) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535523106831) (lf 1080963973643681838) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986896947) (lf 1004410480452206634) (lf 7986896947) (lf 7986896947))) (node (node (lf 1204243) (lf 13086752792) (lf 7674737348549831868472) (lf 1204243)) (node (lf 4362444817) (lf 102258474074136) (lf 4362444817) (lf 4362444817)) (node (lf 51133398278171) (lf 12214517814) (lf 51133398278171) (lf 51133398278171)) (node (lf 70926889558125) (lf 1004413780731969604) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12550627475) (lf 1135001675037114412) (lf 12550627475) (lf 12550627475)) (node (lf 1499191) (lf 1080949679992455196) (lf 1499191) (lf 1499191)) (node (lf 7315726437) (lf 16912449656) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 6789149491433807593480) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 9002902902068126203924) (lf 2483134469)) (node (lf 99517145063557) (lf 819734300642705424) (lf 99517145063557) (lf 99517145063557)) (node (lf 1459221259480481796) (lf 1135001672419229740) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104127639725) (lf 1004411578487455764) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887652997286160605194) (lf 3187075) (lf 8560172046994641551398) (lf 9887652997286160605194)) (node (lf 90068884532267569981440010) (lf 79171280175120) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192721) (lf 14630469678) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727597867061) (lf 909832140035276850) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161240211) (lf 107212853067804) (lf 111063962566726) (lf 14161240211)) (node (lf 63225878437907) (lf 1080963973643681816) (lf 63225878437907) (lf 63225878437907)) (node (lf 1810525) (lf 1135009369000771642) (lf 1810525) (lf 1810525)) (node (lf 1153060609606910172) (lf 1004423676470984774) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 86322065875085) (lf 12080930868) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076653869361651826838) (lf 85768349941788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443547813) (lf 122610311200831) (lf 16443547813) (lf 16443547813)) (node (lf 3244315) (lf 9002839845076273135624) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1543577607) (lf 3424599) (lf 101166076067876) (lf 1543577607)) (node (lf 127005875314855) (lf 7600761199080276983824) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638077639) (lf 981879282807078956) (lf 15638077639) (lf 15638077639)) (node (lf 7449731119) (lf 12819136548) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 1597475) (lf 107764085456946) (lf 3154255887)) (node (lf 3020201997) (lf 1080943082923098128) (lf 3020201997) (lf 3020201997)) (node (lf 12470512453668770955282) (lf 8855256909476329340980) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147447) (lf 945860937456959544) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147990677) (lf 774711505823563816) (lf 134155183489116) (lf 12147990677)) (node (lf 8929061900174174208146) (lf 16107044888) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1827035) (lf 1135020364117164096) (lf 1827035) (lf 1827035)) (node (lf 2023615) (lf 1004418179583852624) (lf 2023615) (lf 2023615))) (node (node (lf 516119) (lf 107214866481210) (lf 516119) (lf 516119)) (node (lf 31339638497305) (lf 6862963506918730334248) (lf 31339638497305) (lf 31339638497305)) (node (lf 15503777959) (lf 1004410478170505224) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 6125057699778824273932) (lf 3326245) (lf 3326245)))) (node (node (node (lf 22541666230281) (lf 3162467) (lf 7674728330355460833316) (lf 22541666230281)) (node (lf 57728185999399) (lf 774698308798349328) (lf 57728185999399) (lf 57728185999399)) (node (lf 58829979607051) (lf 1080958476085887020) (lf 58829979607051) (lf 58829979607051)) (node (lf 111225898279995991999184976) (lf 1098983323445657636) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1140957193) (lf 107212048171024) (lf 8560235103986494619698) (lf 1140957193)) (node (lf 7449468943) (lf 92363272028184) (lf 7449468943) (lf 7449468943)) (node (lf 2007261) (lf 131953475846196) (lf 2007261) (lf 2007261)) (node (lf 8389615675) (lf 14966997074) (lf 8389615675) (lf 8389615675))) (node (node (lf 84626873552489231146975240) (lf 810742501865848876) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 101716973740197) (lf 774704900902060060) (lf 101716973740197) (lf 101716973740197)) (node (lf 1892581) (lf 13825409102) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 76974940848136) (lf 17249050865) (lf 17249050865))) (node (node (lf 8191210140627507527822) (lf 131954482479168) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11585104751532957909018) (lf 98967321215016) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16175145129) (lf 860277698176778252) (lf 16175145129) (lf 16175145129)) (node (lf 3424565) (lf 114358605185036) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 134149814779916) (lf 155653)) (node (lf 6509830173) (lf 1597526) (lf 6509830173) (lf 6509830173)) (node (lf 855786745484361882) (lf 819747499211669544) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315742795) (lf 860288693293219852) (lf 7315742795) (lf 7315742795))) (node (node (lf 11342520455) (lf 3211625) (lf 8117459195324550135844) (lf 11342520455)) (node (lf 31338833158153) (lf 927820693310390288) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410416439435) (lf 1135001672419835948) (lf 120410416439435) (lf 120410416439435)) (node (lf 141303419347153) (lf 1004413778718703654) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 79724190736521) (lf 107212852920344) (lf 108863999754296) (lf 79724190736521)) (node (lf 3154485265) (lf 94561087356952) (lf 3154485265) (lf 3154485265)) (node (lf 16443482309) (lf 1080962874132398132) (lf 16443482309) (lf 16443482309)) (node (lf 16980598971) (lf 15571083368) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330428900450345582600) (lf 94568939257900) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 134702322573461) (lf 94568469331996) (lf 134702322573461) (lf 134702322573461)) (node (lf 1925351) (lf 983126) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 6789068426640514777096) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3260741) (lf 101165002326036) (lf 1204363)) (node (lf 1466531) (lf 1135026965952036954) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 1080956277062631464) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 1004396185324437524) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3195253) (lf 7453313359374526644262) (lf 11476770955)) (node (lf 128105521160329) (lf 819734303461523472) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364644900102929432590) (lf 1080966172666970158) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846332147) (lf 1062954526829281322) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422740499) (lf 10939449368) (lf 8560280143281303289912) (lf 3422740499)) (node (lf 7583637521) (lf 131948911902744) (lf 7583637521) (lf 7583637521)) (node (lf 67626072694811) (lf 138550679928886) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020102025499227619420) (lf 1004423676336767044) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 8043618171440365453450) (lf 13086752814) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 101717107957927) (lf 8855247889082935050268) (lf 101717107957927) (lf 101717107957927)) (node (lf 7315693637) (lf 119854821277786) (lf 7315693637) (lf 7315693637)) (node (lf 3326221) (lf 97865662087176) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3211601) (lf 91270471270436) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 981863889643962384) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736546106338197510) (lf 9297969755648862617644) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1135039063399416036) (lf 1004423673115541524) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 95118293049483) (lf 3506557) (lf 101166478721066) (lf 95118293049483)) (node (lf 1053944578930204834) (lf 9664380944) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14027448465) (lf 113256140750894) (lf 14027448465) (lf 14027448465)) (node (lf 16980549875) (lf 1044940128856637490) (lf 16980549875) (lf 16980549875))) (node (node (lf 15944596496389) (lf 878304192388087836) (lf 129755660517446) (lf 15944596496389)) (node (lf 133602945179827) (lf 113254932676632) (lf 133602945179827) (lf 133602945179827)) (node (lf 1567320846287716380) (lf 12483231802) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2105595) (lf 1099000917913403462) (lf 2105595) (lf 2105595))) (node (node (lf 121506572181645) (lf 107214464090164) (lf 121506572181645) (lf 121506572181645)) (node (lf 31339772813337) (lf 10469687324) (lf 31339772813337) (lf 31339772813337)) (node (lf 7047274567) (lf 1004392885984198664) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 120955406614536) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3178845) (lf 8560118002699601379364) (lf 4765048839)) (node (lf 1035920284480454790) (lf 6346436645261274316816) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1712325) (lf 113261241024556) (lf 1712325) (lf 1712325)) (node (lf 16040943823) (lf 1004411579561197604) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956875) (lf 756694357259911184) (lf 120958225186866) (lf 9731956875)) (node (lf 130303739125925) (lf 1134986279257047056) (lf 130303739125925) (lf 130303739125925)) (node (lf 1089990970752647314) (lf 927840484519837748) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 135805928259766) (lf 1098983324787834936) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1677910023) (lf 92363272028195) (lf 8117504248913009967172) (lf 1677910023)) (node (lf 64325255864371) (lf 1135026961187029016) (lf 64325255864371) (lf 64325255864371)) (node (lf 106390194929471084095471648) (lf 1135026961187029056) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105473) (lf 1004423677276291154) (lf 2105473) (lf 2105473))) (node (node (lf 1319055) (lf 524323) (lf 1319055) (lf 1319055)) (node (lf 66524816023577) (lf 9297933724652820332584) (lf 66524816023577) (lf 66524816023577)) (node (lf 66528037642281) (lf 1004417075240370184) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326247) (lf 8560036924712169029644) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155655) (lf 3506491) (lf 90169885884436) (lf 155655)) (node (lf 4362346513) (lf 1335392) (lf 4362346513) (lf 4362346513)) (node (lf 9224227823600260169882) (lf 927833887450071080) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8255266891) (lf 1004410478438940684) (lf 8255266891) (lf 8255266891))) (node (node (lf 11342585993) (lf 3342697) (lf 8707800041680603316260) (lf 11342585993)) (node (lf 7046897705) (lf 79172890640400) (lf 7046897705) (lf 7046897705)) (node (lf 1053955576127045770) (lf 98962489376814) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1153054011731837136) (lf 1099000915765919782) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 114909770817677) (lf 3087294488) (lf 127555697705016) (lf 114909770817677)) (node (lf 7583686697) (lf 11543085080) (lf 7583686697) (lf 7583686697)) (node (lf 1098999269451923604) (lf 102266795671606) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16846250171) (lf 15839518828) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107144219) (lf 107213927137324) (lf 6107144219) (lf 6107144219)) (node (lf 134702322458773) (lf 8855211860285916020764) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990891) (lf 14630715482) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 6567779555349635563528) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 114359142055956) (lf 7158066364012550996100)) (node (lf 88255274414894044227608610) (lf 138549404860536) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1663171) (lf 94562295332908) (lf 1663171) (lf 1663171)) (node (lf 110016824881924623630630956) (lf 1004403881905946644) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476885643) (lf 3342709) (lf 107763280150566) (lf 11476885643)) (node (lf 8560118005452542083208) (lf 102264245534736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8781650092566125297806) (lf 5771886638) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315731) (lf 860288695843356722) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 13087211544) (lf 111063828348996) (lf 10134659219)) (node (lf 11216124835160998084624) (lf 98960341893144) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 138003542139083) (lf 1135007169977778230) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067180253) (lf 1098986074036666436) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51129505521677) (lf 13087014958) (lf 51129505521677) (lf 51129505521677)) (node (lf 135802102669479) (lf 8855256896282189807644) (lf 135802102669479) (lf 135802102669479)) (node (lf 6778560549) (lf 1135039055815180400) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 9002812823478508863496) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3162451) (lf 8560036937906308562980) (lf 11074117765)) (node (lf 1368103) (lf 1134986279256260624) (lf 1368103) (lf 1368103)) (node (lf 15503777927) (lf 819749698234925100) (lf 15503777927) (lf 15503777927)) (node (lf 1135037413930598572) (lf 1004393987374891044) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 95118293049477) (lf 3408255) (lf 114360618450986) (lf 95118293049477)) (node (lf 1417261) (lf 9664659472) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 131948912312366) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 12819300408) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10182836929063844724740) (lf 107212853395484) (lf 120960238452816) (lf 10182836929063844724740)) (node (lf 102816619585683) (lf 131948912050200) (lf 102816619585683) (lf 102816619585683)) (node (lf 16980353181) (lf 14630469696) (lf 16980353181) (lf 16980353181)) (node (lf 2105535) (lf 1004423676739420234) (lf 2105535) (lf 2105535))) (node (node (lf 990879889489084556) (lf 100059853537315) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 66524816023607) (lf 10469965852) (lf 66524816023607) (lf 66524816023607)) (node (lf 16577798375) (lf 1004400582565707784) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 7674728314962298044424) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 111061680865316) (lf 11208351879)) (node (lf 2751782949) (lf 92368640737296) (lf 2751782949) (lf 2751782949)) (node (lf 1613961) (lf 131952938975276) (lf 1613961) (lf 1613961)) (node (lf 62129856946281) (lf 1004417077119418404) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706439) (lf 837759150552727568) (lf 7674728338052042227762) (lf 13892706439)) (node (lf 129753983303844) (lf 10469212184) (lf 129753983303844) (lf 129753983303844)) (node (lf 1728661) (lf 1080962874132135988) (lf 1728661) (lf 1728661)) (node (lf 13872528070710259515496) (lf 13154115652) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5838921751) (lf 11275624488) (lf 9003074065242245660740) (lf 5838921751)) (node (lf 31339638464533) (lf 131949449314328) (lf 31339638464533) (lf 31339638464533)) (node (lf 827459) (lf 131949449314368) (lf 827459) (lf 827459)) (node (lf 8658067521) (lf 1099000919389798492) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269903) (lf 113262784528448) (lf 1269903) (lf 1269903)) (node (lf 101717040857256) (lf 927833887449923624) (lf 101717040857256) (lf 101717040857256)) (node (lf 13282196222757368004648) (lf 1004423672310235144) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359023) (lf 7674674273965792755724) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 8560027921910960783380) (lf 1138821)) (node (lf 10805805200) (lf 16912449571) (lf 10805805200) (lf 10805805200)) (node (lf 516151) (lf 1134999473396121640) (lf 516151) (lf 516151)) (node (lf 15906726091) (lf 1062954524816015372) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 3260781) (lf 9003056033251550101540) (lf 2885787659)) (node (lf 92919941079177) (lf 810727102059282448) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523139655) (lf 12214255662) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 12819185706) (lf 7852679251) (lf 7852679251))) (node (node (lf 936836693155233932) (lf 102265520603160) (lf 8117450199120411656248) (lf 936836693155233932)) (node (lf 4362444841) (lf 1135001672419213336) (lf 4362444841) (lf 4362444841)) (node (lf 12618104422856248573974) (lf 100063611715638) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727732084845) (lf 1004411581708681284) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361547) (lf 94564442988588) (lf 10537361547) (lf 10537361547)) (node (lf 9002839869819446395028) (lf 10469359644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1990819) (lf 16912449632) (lf 1990819) (lf 1990819)) (node (lf 3227913) (lf 8117306057544056471560) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3162443) (lf 129752305074196) (lf 2483101701)) (node (lf 99517413531813) (lf 774698303697911824) (lf 99517413531813) (lf 99517413531813)) (node (lf 178125514752004) (lf 94564442816556) (lf 178125514752004) (lf 178125514752004)) (node (lf 13429788193594314358828) (lf 14966489108) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1155085) (lf 3449251) (lf 127554489745446) (lf 1155085)) (node (lf 32438747504683) (lf 9664200720) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192783) (lf 138546787123246) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007157) (lf 882810542271004722) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 878294296783290396) (lf 127556503011396) (lf 12013723795)) (node (lf 63225878454323) (lf 98964099989528) (lf 63225878454323) (lf 63225878454323)) (node (lf 9224371956933029675162) (lf 927843783054721082) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131228) (lf 945864786217418822) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10478164982626875818004) (lf 98960341893155) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7010591510958326464662) (lf 927827290380304412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443613413) (lf 1826879) (lf 16443613413) (lf 16443613413)) (node (lf 3424537) (lf 7674674271766769500168) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7231862348606289805445) (lf 3293523) (lf 7305712384087305895972) (lf 7231862348606289805445)) (node (lf 88859811084653856798556166) (lf 6862891436130552741904) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15637995717) (lf 11543248940) (lf 15637995717) (lf 15637995717)) (node (lf 7584210991) (lf 1004400584444756004) (lf 7584210991) (lf 7584210991))) (node (node (lf 774704907278172292) (lf 107212047671312) (lf 134151828045866) (lf 774704907278172292)) (node (lf 24741897609229) (lf 79171280355344) (lf 24741897609229) (lf 24741897609229)) (node (lf 12470512453668972421186) (lf 1135039055815114798) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2023543) (lf 891817741928415288) (lf 2023543) (lf 2023543))) (node (node (lf 12147925139) (lf 89620667629596) (lf 127557442535506) (lf 12147925139)) (node (lf 6863008549520194945170) (lf 704536) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 778331) (lf 16912449600) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 1098989372571549770) (lf 2056383) (lf 2056383))) (node (node (lf 221207) (lf 981891933365026870) (lf 221207) (lf 221207)) (node (lf 35737953542185) (lf 85769960816668) (lf 35737953542185) (lf 35737953542185)) (node (lf 16040911015) (lf 9127583752) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 8707908112678497615880) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3490145) (lf 127554355527716) (lf 1122313)) (node (lf 3825541159) (lf 94567664025616) (lf 3825541159) (lf 3825541159)) (node (lf 1044949476048404616) (lf 94564443144236) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 8657969257) (lf 1044940127917113380) (lf 8657969257) (lf 8657969257))) (node (node (lf 1140973581) (lf 927820693310300176) (lf 8117459203021131530290) (lf 1140973581)) (node (lf 3154468903) (lf 92362064068632) (lf 3154468903) (lf 3154468903)) (node (lf 14161584277) (lf 12080300084) (lf 14161584277) (lf 14161584277)) (node (lf 8389615731) (lf 14966931530) (lf 8389615731) (lf 8389615731))) (node (node (lf 13745439023113) (lf 1134999476013858856) (lf 8560280156475442823248) (lf 13745439023113)) (node (lf 11363446580124630417428) (lf 92369446043676) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 942187) (lf 119860592590926) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 5460866824533992112136) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826967) (lf 10939531328) (lf 1826967) (lf 1826967)) (node (lf 12416614568) (lf 1134999473395974184) (lf 12416614568) (lf 12416614568)) (node (lf 16175145189) (lf 1098983321566609416) (lf 16175145189) (lf 16175145189)) (node (lf 3162419) (lf 107761535320076) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 7231925398996240449556) (lf 1138823)) (node (lf 417827) (lf 119859854393430) (lf 417827) (lf 417827)) (node (lf 11806492703664705568800) (lf 11275075624) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846250187) (lf 860277698713649172) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033385995) (lf 3285391) (lf 7231925408891845099558) (lf 5033385995)) (node (lf 128104447402121) (lf 8855247882485865283600) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028197556295) (lf 100063611633710) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255332435) (lf 891817740988891178) (lf 8255332435) (lf 8255332435))) (node (node (lf 1543675923) (lf 286744) (lf 8117459206319666413624) (lf 1543675923)) (node (lf 7583834157) (lf 4295344152) (lf 7583834157) (lf 7583834157)) (node (lf 67626206978123) (lf 119858981978166) (lf 67626206978123) (lf 67626206978123)) (node (lf 70926889558109) (lf 936856487451033668) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14698111123) (lf 1135014320024813612) (lf 14698111123) (lf 14698111123)) (node (lf 31339772796967) (lf 85769960407068) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852597349) (lf 113256140816462) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 91268592222216) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 8117504222524730900500) (lf 4630618117)) (node (lf 125906229469349) (lf 837748699420622864) (lf 125906229469349) (lf 125906229469349)) (node (lf 1876165) (lf 810742495222071340) (lf 1876165) (lf 1876165)) (node (lf 139104396091621) (lf 1004413777510744084) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887652997285959254020) (lf 3219847) (lf 7674737338654227218470) (lf 9887652997285959254020)) (node (lf 102815948431499) (lf 1080943082922835984) (lf 102815948431499) (lf 102815948431499)) (node (lf 1513271053890756686) (lf 786478) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13724936103172250681444) (lf 1004413779524010034) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161436819) (lf 810737553593761820) (lf 114362497499206) (lf 14161436819)) (node (lf 92487031301390908245950482) (lf 100063611633688) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725987057755) (lf 113262180548666) (lf 68725987057755) (lf 68725987057755)) (node (lf 1139548161054703836) (lf 1044943978019749958) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 121506572230805) (lf 13087703092) (lf 121506572230805) (lf 121506572230805)) (node (lf 9076653868811560468630) (lf 1080949679992602652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369543845) (lf 1004379691844468744) (lf 15369543845) (lf 15369543845)) (node (lf 3375389) (lf 107761266884616) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3490135) (lf 7231952429390097743908) (lf 2617319431)) (node (lf 127004935774343) (lf 702640713149677584) (lf 127004935774343) (lf 127004935774343)) (node (lf 14027382921) (lf 94564442964012) (lf 14027382921) (lf 14027382921)) (node (lf 110620845065368920025317422) (lf 14966620196) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5301739535) (lf 119859854393379) (lf 108863597101106) (lf 5301739535)) (node (lf 7315234853) (lf 79172891050000) (lf 7315234853) (lf 7315234853)) (node (lf 16309248211) (lf 819754096281436212) (lf 16309248211) (lf 16309248211)) (node (lf 7986798647) (lf 1004418177973239864) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147925125) (lf 92369915854888) (lf 129757942218856) (lf 12147925125)) (node (lf 8929061901273685835922) (lf 983064) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827023) (lf 6443155520) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 990906280049344592) (lf 1958111) (lf 1958111))) (node (node (lf 516111) (lf 12483584058) (lf 516111) (lf 516111)) (node (lf 66524279119913) (lf 774711499179786280) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076870068535266164902) (lf 891817738707189768) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162407) (lf 90169349013516) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740061023700435124228) (lf 3195235) (lf 8117450188125295378468) (lf 9740061023700435124228)) (node (lf 57727112241161) (lf 810727101253926928) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175256455500754599946) (lf 94566053838892) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507192107241) (lf 1099000915631702052) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44531361882121) (lf 1080953530431176720) (lf 8707809056576439468082) (lf 44531361882121)) (node (lf 61026049777679) (lf 11274616856) (lf 61026049777679) (lf 61026049777679)) (node (lf 1810581) (lf 12080578612) (lf 1810581) (lf 1810581)) (node (lf 8255135803) (lf 14765514844) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330320810210796666888) (lf 819749701120606252) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 101716973740181) (lf 6641602571436743295004) (lf 101716973740181) (lf 101716973740181)) (node (lf 1925349) (lf 138552290541646) (lf 1925349) (lf 1925349)) (node (lf 17249042672) (lf 7231754255613330292744) (lf 17249042672) (lf 17249042672))) (node (node (lf 1318945) (lf 13087211584) (lf 1318945) (lf 1318945)) (node (lf 11585104751532957843482) (lf 810740298346299432) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1080992019110461608) (lf 1004392886252634124) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506485) (lf 115458116829196) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 8117450174931155845132) (lf 286725)) (node (lf 2214797329) (lf 14631067738) (lf 2214797329) (lf 2214797329)) (node (lf 1126004372998078634) (lf 837761893963087912) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315742763) (lf 1004403881369075724) (lf 7315742763) (lf 7315742763))) (node (node (lf 92918464454789) (lf 3228009) (lf 9002902910864219226148) (lf 92918464454789)) (node (lf 57728185999397) (lf 79170608939024) (lf 57728185999397) (lf 57728185999397)) (node (lf 129206509461643) (lf 819754091852234798) (lf 129206509461643) (lf 129206509461643)) (node (lf 9445818464107210014928) (lf 1004418176765280294) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 114908697059469) (lf 107213658325016) (lf 111063023042616) (lf 114908697059469)) (node (lf 7583686701) (lf 810742494416699416) (lf 7583686701) (lf 7583686701)) (node (lf 14832672917) (lf 1135006070466150452) (lf 14832672917) (lf 14832672917)) (node (lf 16846315739) (lf 15838576703) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 107213926957100) (lf 1269787) (lf 1269787)) (node (lf 101716973625493) (lf 774704903586414620) (lf 101716973625493) (lf 101716973625493)) (node (lf 1990887) (lf 16912449622) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 81372987424776) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 3293509) (lf 107762072190996) (lf 1335435)) (node (lf 1351717) (lf 131954482479200) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 1080956277599633448) (lf 680003) (lf 680003)) (node (lf 62129722712109) (lf 860285395295158292) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13624254603) (lf 3228021) (lf 7674674288259443916838) (lf 13624254603)) (node (lf 828755251310133384) (lf 8855256889685120040976) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131405532717255) (lf 102262634922030) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 1062972119015325738) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422773267) (lf 13086933016) (lf 9003002001051137835064) (lf 3422773267)) (node (lf 7583834129) (lf 8053440536) (lf 7583834129) (lf 7583834129)) (node (lf 104576584825608357357961242) (lf 100062001283126) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227553884) (lf 1044942878508122180) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1286173) (lf 1335342) (lf 1286173) (lf 1286173)) (node (lf 101717107957911) (lf 819740898383806492) (lf 101717107957911) (lf 101717107957911)) (node (lf 7315693605) (lf 131949449314400) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 7231925392399170682888) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000343173) (lf 3244369) (lf 7231871364596804927524) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 79171279847440) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027736550504384708614) (lf 819749694476828716) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9298240007368016167084) (lf 1044940126843371540) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 86321394720901) (lf 3539325) (lf 107763548586026) (lf 86321394720901)) (node (lf 1053936882281627786) (lf 119856431841296) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 132505178595473) (lf 1135020364117164078) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104664576181) (lf 1062954527366152242) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 29139004497941) (lf 89620667170844) (lf 134153707094086) (lf 29139004497941)) (node (lf 102816485367955) (lf 5771886616) (lf 102816485367955) (lf 102816485367955)) (node (lf 16980353243) (lf 102262635233338) (lf 16980353243) (lf 16980353243)) (node (lf 2105591) (lf 936859785985917002) (lf 2105591) (lf 2105591))) (node (node (lf 720662262378037388) (lf 1135006073083625524) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 66524279136309) (lf 119857237147676) (lf 66524279136309) (lf 66524279136309)) (node (lf 7047274535) (lf 1004393985495842824) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 127552476479496) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134560903) (lf 3277149) (lf 8707691955289546227748) (lf 10134560903)) (node (lf 8486322021408760414342) (lf 756683905322778640) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638077637) (lf 11543429164) (lf 15638077637) (lf 15638077637)) (node (lf 16040911055) (lf 909832139095752740) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 107212047761424) (lf 127555295051826) (lf 9731956871)) (node (lf 130303739125901) (lf 774704900767711256) (lf 130303739125901) (lf 130303739125901)) (node (lf 1810643) (lf 98961818386484) (lf 1810643) (lf 1810643)) (node (lf 66528440393833) (lf 1099000916973879352) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691192343) (lf 92369916002344) (lf 8560280149878373056580) (lf 3691192343)) (node (lf 29140480991253) (lf 131948912312344) (lf 29140480991253) (lf 29140480991253)) (node (lf 12987084341976450596896) (lf 131948912312384) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067577) (lf 1062972121699680338) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564833) (lf 1335360) (lf 1564833) (lf 1564833)) (node (lf 66524279021593) (lf 819747494782418984) (lf 66524279021593) (lf 66524279021593)) (node (lf 13282196226605860044900) (lf 945860934235734024) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162411) (lf 93467883945996) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3522875) (lf 7231862348601457147924) (lf 155659)) (node (lf 6509830161) (lf 1597536) (lf 6509830161) (lf 6509830161)) (node (lf 1564735) (lf 92365419708456) (lf 1564735) (lf 1564735)) (node (lf 7181262891) (lf 909832137485139980) (lf 7181262891) (lf 7181262891))) (node (node (lf 756683911430455428) (lf 3178861) (lf 9002947946860493013028) (lf 756683911430455428)) (node (lf 7046766601) (lf 1134986279256440848) (lf 7046766601) (lf 7046766601)) (node (lf 1053962173196812426) (lf 1080962874132037678) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1153054011731804368) (lf 860285396771553322) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 720655664502898824) (lf 4496670744) (lf 129754720993336) (lf 720655664502898824)) (node (lf 4362461201) (lf 94564442800152) (lf 4362461201) (lf 4362461201)) (node (lf 65426781003847) (lf 12214337590) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846119099) (lf 16376127604) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 981891932693938220) (lf 6107389979) (lf 6107389979)) (node (lf 828761849185206420) (lf 9297933718055750565916) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1925315) (lf 138553095848026) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 6789140484234552836104) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3260743) (lf 115458653700116) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 138551552344184) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 11543101484) (lf 1728707) (lf 1728707)) (node (lf 13429734148749317144620) (lf 9932627988) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624369291) (lf 3252619) (lf 108862791794726) (lf 13624369291)) (node (lf 1044936279962468488) (lf 837748701299949584) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8781650092566125265038) (lf 6442975278) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315699) (lf 1004403883919212594) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 138549404860440) (lf 114362363281476) (lf 10403094675)) (node (lf 1466419) (lf 12080021528) (lf 1466419) (lf 1466419)) (node (lf 138003407855819) (lf 1080963974181027894) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719085) (lf 1099000917779185732) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51129237020685) (lf 131954482479150) (lf 51129237020685) (lf 51129237020685)) (node (lf 100617327796375) (lf 837755296893321244) (lf 100617327796375) (lf 100617327796375)) (node (lf 15906709733) (lf 122605479125012) (lf 15906709733) (lf 15906709733)) (node (lf 3293461) (lf 101164197019656) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221601413) (lf 3195219) (lf 93469494558756) (lf 13221601413)) (node (lf 30239724216359) (lf 702640709794234384) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035941177349128326) (lf 9297978762848117375020) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1135039063399366828) (lf 860280998322323492) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 702640716170477700) (lf 3441023) (lf 120957688315946) (lf 702640716170477700)) (node (lf 3020251173) (lf 138548129792016) (lf 3020251173) (lf 3020251173)) (node (lf 63228026216531) (lf 8053850158) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549813) (lf 14966784056) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182836931262867980292) (lf 981891931620196380) (lf 127557308317776) (lf 10182836931262867980292)) (node (lf 133603213631667) (lf 8053587992) (lf 133603213631667) (lf 133603213631667)) (node (lf 138553297944732) (lf 786496) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056439) (lf 1044946177043005514) (lf 2056439) (lf 2056439))) (node (node (lf 990878240020267148) (lf 100066497396790) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 31339772715033) (lf 138548935098396) (lf 31339772715033) (lf 31339772715033)) (node (lf 15638257863) (lf 860288693024784392) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 8117450172732132589576) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 114360215797796) (lf 11208417415)) (node (lf 31338833174565) (lf 8855193839290336739344) (lf 31338833174565) (lf 31338833174565)) (node (lf 1908945) (lf 11543707692) (lf 1908945) (lf 1908945)) (node (lf 62129722695761) (lf 945860936114782244) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 927820697673220230) (lf 89619861864464) (lf 8117450195821876772914) (lf 927820697673220230)) (node (lf 1062944631225090188) (lf 981870486713761816) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832787653) (lf 98964100087860) (lf 14832787653) (lf 14832787653)) (node (lf 13872528070710259515448) (lf 14966882372) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282159251) (lf 981877088682983464) (lf 8117504250012521594950) (lf 12282159251)) (node (lf 64325255864357) (lf 6346436651858344083484) (lf 64325255864357) (lf 64325255864357)) (node (lf 876647) (lf 1135039055815114816) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 1062977068226936936) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564827) (lf 13086933056) (lf 1564827) (lf 1564827)) (node (lf 12416630964) (lf 92365419561000) (lf 12416630964) (lf 12416630964)) (node (lf 16175145191) (lf 1044940126038065160) (lf 16175145191) (lf 16175145191)) (node (lf 3178801) (lf 8117396131735627300876) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 91269397528596) (lf 1204357)) (node (lf 303139) (lf 16913031292) (lf 303139) (lf 303139)) (node (lf 516143) (lf 113260972589096) (lf 516143) (lf 516143)) (node (lf 15906726059) (lf 1062972117002059788) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033271307) (lf 3309933) (lf 9003074047650059616292) (lf 5033271307)) (node (lf 128104447402149) (lf 98965710602256) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535523139599) (lf 100061329932334) (lf 44535523139599) (lf 44535523139599)) (node (lf 7852679219) (lf 14966669354) (lf 7852679219) (lf 7852679219))) (node (node (lf 936836693155233928) (lf 4295254040) (lf 8707746009480191049784) (lf 936836693155233928)) (node (lf 3020234769) (lf 98959536537624) (lf 3020234769) (lf 3020234769)) (node (lf 1794139) (lf 1135007169977516086) (lf 1794139) (lf 1794139)) (node (lf 68727732084829) (lf 909834881834975295) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12550643867) (lf 107213927219244) (lf 12550643867) (lf 12550643867)) (node (lf 1098977826827436180) (lf 927827290380156956) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8929278100447367282850) (lf 16107110512) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260681) (lf 8560027915313891016712) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3195211) (lf 134150351650836) (lf 4630585349)) (node (lf 95119098552453) (lf 79167924404240) (lf 95119098552453) (lf 95119098552453)) (node (lf 1459221259480481796) (lf 1080958476085477420) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104396091627) (lf 882810540257738772) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887580933094851559428) (lf 3506553) (lf 129753513033766) (lf 9887580933094851559428)) (node (lf 90068884478223274941366282) (lf 927820693310537744) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412305) (lf 13825065006) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867123) (lf 1004410480989077554) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161207443) (lf 774708756574732316) (lf 129755526299716) (lf 14161207443)) (node (lf 32439284424723) (lf 100059853537304) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956933029609626) (lf 102261024358458) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975724) (lf 1004418178912763974) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10478164982626875817996) (lf 98960543318068) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9076653869361651925158) (lf 85767678853148) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15906676933) (lf 122609505796159) (lf 15906676933) (lf 15906676933)) (node (lf 3490073) (lf 8560117987306438590472) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1105927) (lf 3342675) (lf 7674647265562168016932) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 702640711002193936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13356277897) (lf 927836086473326636) (lf 13356277897) (lf 13356277897)) (node (lf 7449960527) (lf 860288694903832612) (lf 7449960527) (lf 7449960527))) (node (node (lf 774704907479523460) (lf 107212852977692) (lf 8560199070791429079082) (lf 774704907479523460)) (node (lf 59926403964965) (lf 1080943082923016208) (lf 59926403964965) (lf 59926403964965)) (node (lf 12470404365078690807826) (lf 138546787581998) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147507) (lf 909832140437930040) (lf 8121147507) (lf 8121147507))) (node (node (lf 99516339626117) (lf 107212853674012) (lf 127558113624156) (lf 99516339626117)) (node (lf 8929061901273753084066) (lf 14630469656) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 778327) (lf 113256140750912) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 1099000918181838922) (lf 2023663) (lf 2023663))) (node (node (lf 516123) (lf 1135007172595253302) (lf 516123) (lf 516123)) (node (lf 35737953542169) (lf 1080949680529866780) (lf 35737953542169) (lf 35737953542169)) (node (lf 16577781959) (lf 14966390792) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 6051198665889813790732) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13745036271623) (lf 3514795) (lf 129753378816036) (lf 13745036271623)) (node (lf 2751782921) (lf 774698307187736592) (lf 2751782921) (lf 2751782921)) (node (lf 1663051) (lf 1080958476085805100) (lf 1663051) (lf 1663051)) (node (lf 7584161873) (lf 1062954526426628132) (lf 7584161873) (lf 7584161873))) (node (node (lf 1140973577) (lf 107212048089104) (lf 9002902918560800620594) (lf 1140973577)) (node (lf 3154468879) (lf 810740295393411096) (lf 3154468879) (lf 3154468879)) (node (lf 16443400341) (lf 119858847760436) (lf 16443400341) (lf 16443400341)) (node (lf 8389615723) (lf 14094426194) (lf 8389615723) (lf 8389615723))) (node (node (lf 18143619751945) (lf 94568939110444) (lf 9003002014245277368400) (lf 18143619751945)) (node (lf 11363716797751741530132) (lf 7600815248872875294748) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 876579) (lf 13825212494) (lf 876579) (lf 876579)) (node (lf 8657969217) (lf 6051162634893771505672) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564815) (lf 6442999872) (lf 1564815) (lf 1564815)) (node (lf 1531963) (lf 6715425583125804515368) (lf 1531963) (lf 1531963)) (node (lf 132506789388457) (lf 1099000913752653832) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309875) (lf 108861046964236) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 7305712375291212873748) (lf 1204359)) (node (lf 1351843) (lf 138551552344150) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 131952670539816) (lf 1597507) (lf 1597507)) (node (lf 16846250155) (lf 1004392886789505044) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033517067) (lf 3457393) (lf 101166210285606) (lf 5033517067)) (node (lf 101716168319113) (lf 9297969740255699828752) (lf 101716168319113) (lf 101716168319113)) (node (lf 43435743043599) (lf 1135007169977434158) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255332403) (lf 1004413778987139114) (lf 8255332403) (lf 8255332403))) (node (node (lf 1812111379) (lf 1335320) (lf 8707755016679445807160) (lf 1812111379)) (node (lf 7583670289) (lf 376856) (lf 7583670289) (lf 7583670289)) (node (lf 51133398212635) (lf 12214599734) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926889492573) (lf 1004417079266902084) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12550627467) (lf 107214463729710) (lf 12550627467) (lf 12550627467)) (node (lf 93696104730989123407855654) (lf 810733699129049116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7047258181) (lf 981897974907617358) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 8117315064743311228936) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 9002947938064399990804) (lf 2483200005)) (node (lf 125905424130181) (lf 79169132363792) (lf 125905424130181) (lf 125905424130181)) (node (lf 1613957) (lf 98967589650476) (lf 1613957) (lf 1613957)) (node (lf 132507057823917) (lf 936853735786283028) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9887652997286160605188) (lf 3375485) (lf 8560226090190170095654) (lf 9887652997286160605188)) (node (lf 129205167038635) (lf 79172890787856) (lf 129205167038635) (lf 129205167038635)) (node (lf 1513271052884099088) (lf 16107044910) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 13724918087124272316468) (lf 1004417078058942514) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 7748434236364146507923) (lf 878300893853155356) (lf 115462009143366) (lf 7748434236364146507923)) (node (lf 92487031319405306755432466) (lf 102258876825624) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332555816989) (lf 12482953274) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609204256988) (lf 1062958376529264710) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 121506572230797) (lf 927848737702264884) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515577) (lf 85769960554524) (lf 1515577) (lf 1515577)) (node (lf 9003074085041038983332) (lf 860268901815189512) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391773) (lf 108860778528776) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 7453313358275015016484) (lf 4764803079)) (node (lf 127005875298439) (lf 8855139796094808195088) (lf 127005875298439) (lf 127005875298439)) (node (lf 1908935) (lf 1080958476085624876) (lf 1908935) (lf 1908935)) (node (lf 16175194347) (lf 882810541331480612) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301723147) (lf 89619861536784) (lf 111062620389426) (lf 5301723147)) (node (lf 7315234829) (lf 1134986279256850448) (lf 7315234829) (lf 7315234829)) (node (lf 14698569875) (lf 837768491032854580) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 1044940129259290680) (lf 7986667575) (lf 7986667575))) (node (node (lf 810733704834072708) (lf 819747502097350696) (lf 134155988795496) (lf 810733704834072708)) (node (lf 1482805) (lf 16912449560) (lf 1482805) (lf 1482805)) (node (lf 12987084341976450695248) (lf 131948912230464) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1958079) (lf 1004423677142073424) (lf 1958079) (lf 1958079))) (node (node (lf 86441664369572614215221262) (lf 13087752250) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 66524279119897) (lf 94569274638376) (lf 66524279119897) (lf 66524279119897)) (node (lf 1908841) (lf 1004411577682149384) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 8117306059743079727116) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740061028098481635332) (lf 3309923) (lf 8560172045895129923620) (lf 9740061028098481635332)) (node (lf 3825541157) (lf 819734300642885648) (lf 3825541157) (lf 3825541157)) (node (lf 12175328513094792527882) (lf 1135001672419639340) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507192107217) (lf 12819152934) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5435957261) (lf 1080971122617221136) (lf 8707908135768241799218) (lf 5435957261)) (node (lf 91277957943849737030778894) (lf 92365419511832) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 2007237) (lf 138550545711156) (lf 2007237) (lf 2007237)) (node (lf 16980599027) (lf 14764728412) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345598996) (lf 878301994438541356) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 134702591025331) (lf 6715389547731715719196) (lf 134702591025331) (lf 134702591025331)) (node (lf 1990885) (lf 14630469718) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 8117197971152999383048) (lf 3162371) (lf 3162371))) (node (node (lf 2214830105) (lf 138549404860480) (lf 2214830105) (lf 2214830105)) (node (lf 102816351084699) (lf 819747495453573160) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925227) (lf 860280996711710732) (lf 1925227) (lf 1925227)) (node (lf 3359031) (lf 120955675049996) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p35227 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10e294cc12318094a5e401885d90ee2172400c8b510014a561308263002615ec12452938d7e10e4948c82711554a3e0908c048f5f1ebc455528d80da0992945c6370c7a165a944c1a123694a1e03885db089d4a1611287050dfe0d7221cc42108714a0e2c4802304c94a062a987790ac549fe2bd80d6a4fb03940fd47c5903a1f1293dc705080d159e2a98566a4f3198432f8596966f21c4459c8b511652be659b927915f60f3457c527987ca0f4c5ff4b3787ce0f441f18b36920f49e448383e512d549e61f383e3123549de2e885fca4eb3e1c7bd81af1f8948f62de923c980b1084020814d247e10e259ecc05167949ce0ca80c5038d49c63bd86410e6d49be3bd91fd24ca165a936c97313fa0f84496526b885a18842cb4d15809a0ba406b440988321022047c04900d2023a3f5c8110fd5301668a83e10796301268acc13079e345259ecb3d16060f245a75267a4ca499a934c19f0815499e0348266a4cb17642ea8762867b087419e5263862632ca930c705081147f63bd91fca4bf087c2dc80d70c76165a92ec5c500be17b403f925b91161e664358798a4b308842e8826288171064205525788321c1420552558ece1aec39252538426032c08a424b843e16ec1c1824aa4a33f9c16990029ef3167c2f64435884210d215cc21b012a0ae221dc2d9087533be2cf843899bb087c14983b904d12cd607f81011ef12cae8c98b2b166a33641f28cdc966b0f2c1e98cee9657464c59a8b2b079a2cb2927c05102bd49366c58d990a7a364221bc03d086d492e20c86a50d4e101a3f3c21b013e0ae221dc5a50c0e108410d8095007a0ae43f3843a904f21ac41352498b7a014c12452478b761b4a3d7c86b0f5d49160268242a48701341255241884206bc8e891f9247f20a43d8c8110f6148f602980d6a47716142c38710a337176c8cd52398eda107291bc0cb018a0704036802ca2db087c1c6916ca46b108421bc5a5086d48ce07e8ac8a3cb02548f252318fea1ea2917c42b0aba113a916c09f056d1fd645d87f4823331ac3148d94822704640f28112a457087c1c3916d80a20922840d0810b56169c8b65081a102168c8415229827a13921d0c4150741489e3c98820a44b16cc06b5223806e10da910c02d23420d441dc521f8b664876171921b809a035a90cc0a70915485e0cc81950915485625d84b515851fb646587eca427154c2b281b3242321bc907c8c30f7d483638086ff0b2d091e30c866881af087c12340d381a6005406b426584420992905c0a70919466e110919aa41318742468489004e1c1c2cb5207814e123a902c70709ba14d2901c5af0c2a1922900c81910eb21dc43a51ff8dfa063c1fd51fd8cbe1d8a8fdc55b08321c3c3b141d18a3235fa0e7c1cf03c207428f0c57923c218ca8fcc36b0242053a8fbc5a1046147d62e48065088d47ce138822f23e301f48f7c7d30f2722f43c951ed91261f528f5c85911961eca8f4c289045d479e3908632a3cb00c407e80b8a3c70a0c167822ea3c3223c45d887aa3bf1c8436051dd842e00ec1708232a3b7181431751d98c0e0b6431751d7821603428eac4370c66474e4118893915e224a3f3d1d30fcd1e1e3c388a90d8120d641a91d39176207a8e8c5a9008210ea8e7c6810cfa1d8a8e6c6af0e1e0d6a8e5c123029d472610281df0ac61f1c465886ca38f109c34a812309b547160a791c38fae1eb644e87aca38306bc05f51bf82d21b648dec1830de246ee3db8877116d46e630b859700520b228dbc41502ce1b6c1d186f10ffe232c45851b58e0614d28d9c5b3048946c60538615091a157425787490ea219f439c86448c6b10b48d846318c6a15ac31846919072057a345c68b0e921a428d8c621016212323c5d10f052642da3c1c59d0f261e643c1878b114a222c35f85710bd946be3868406a2ff165c33486a50ec520e6097812d03f51f9610f83870526090a3eec7f51176228a39fd1af0fb907060dd81c1018a07ec09687e48e7b1cf43a2873e8fcb0884067802d037607048bf40098012000c41c44ad8aba12b23c7c78f0fc920c63f1882b90d620c23c0c8bb1069001e3c0882a8003001c00085c704a946be45d8882a35b22ec3f351ab905a20da429c78710a546a60048001234f171422248858bda21463c18884905b1e0c41648398c0a11fa3f4c839115e21423efc7df117a1fa28d2c8bb0fb9468e10f824a8f4f171c2f6464f91421e9a325c64f0afa192a8d0c17102de00b28cfc703033214d28cec68d0b5e1a3a8cdc07104cd466640388cb117d465e1be813106b14656040808700590f0e1e183d907820f5460243c3a32a34541e18c12a32b0f1c1ee8bfea327464c8ca83df078e2cda8cad1931a2a0f145a7519387b20f041eb8b3ca32319dc3399128a31f078c0f581cca31b0884011858904d1462e0f281ed039946261d283ee845f085c11751878442161c1a7826891ff23fc8c349afa21243841b0906e91ff23fc83c836121d526963a68745032e102247fc36506de4142473c8e713f623c418989a491cf239c4d7830f11fd461e82d90d906d244428c2c6730cee457287fc6730cee43fa8c1c3d707b224b2473c311064e239a8c0c06d22ff01bc0fd517d86220c9c5464fd785260bca7bbcf7722fa00c401a8fd6a2fb3ddc7c0803b1ee93dde0198039007e3dda8bdc2110839) (ReplayFast.packedGroup 6 0x1a3299cc1a308114cae15e932aa66f16e48d15335889612ba999c7c310314cc69758438a65f0144124532d90b221b42b3532b869a00b2994c193032a4652993c07503054c960c9819500594c8e12682aea643065c92b529f8ace4a7c0c2531f8e8e1d3c39d531d8f4a226298dc65b09454c663848409262f1aac3b1531580a2468a989c8510fa54c4601e80bca61f11c4157530d8c3e0b2a985c70d08154c263bf87d104654c1e1008659260b150c3b58564a607062c37d83fca603185c16252ff84221de42b352fd8e4e4bee44e8814a5f3210443f52f782c205040be52f5802220cc22352f38ace4a7c0c1489190a22242978c075049a0aaa977c075022d4bb60c581b7241e21bc2b052eb8fb620a2974c0870192044a973c41d255a060a972d1a107754b8e07184a4a5c31c3c29c52df8bf61a3a8e4c63f0b2d1b7606480c30059196637d818b0826150c3b582050aa621b44378807241e22741fe83fb036a06dc3938725239202543038697024218bc44791ad0fea1f3c15b833d0dba196443d52dd8096033a96dc0e7022d1f2690787c8a5b31c9c96bc7c5118d4b560468112a5a712cc968c5fb0d154b3e0c786fd07f94b360348264a59703a4257868f08c7118c08b52a7a54e1592964c5d104c94b1e0b48182a58b066429b52c383da0442960c18d0a821be429452bf83461c3c29b47b98f72218a95ec819257721d42b352b98092092295bd211036d4ad69008564a567062c0db52b1814e0352957c7030a6d49060249240a55b1edc40c52ab816a1894177485390a62092293c6f90a4d4aa695292a78e4e49be44e886ea4db209c3e547eb8fd61f32933c051248316cc124523990f621b291bc78d10d948b62278474a4471e243e552218b5e17f2909c1df10fd482633184aea3fb16a494951f98b5e49da8fbc049048547ce3b591e78a864a928f2c4c90d15478e4078878a3bf04f4358835aa3ab227439451c98e4a168c39351b18b5e46c28e0c22124dd46e6025923699bb337413251b7883648828d3c553239145ee21091d499df08849334b3d840a484a57cc03523e5158e3b88562920f00e48e048d3844646e2468c5a323bd233e2d191e6919b0f4c8db48cb806e33ba380c70123f92326483926c91872be459e48c1882248e245ec421244522ee0209240916b183c91648af85b24792454c423234d228610b91f690ef10b4904486b808247e2430c5a123c508ae10b822a8577086c15d42b784360ada2b2c5530ac9111e2118446874710541d142578432095a12ac21904a9094e10c825288ff109423f439f882a0e7a17fc41705fd08c610b8230845b085c1164233842e08ca19fc21d067d2076208917a883b104420e4433884210ca26cc42709b11116211844489ab109c26a44d7884e135a294c5550a51128e2ac84a28f8f20743e3481b903a206a407c81d101d201640e88048f7320743dc41df90ee077a3e1c8770f85210643b8840902321dc43047b790ee1eda008c81100211fce40887f28fb720443ed47a590221e923cdc8110f351fe640887f88f1321ac3c4484990d621223d1c86b0f4521564358854913f228444f483f914220fa3fdc8b50ff5216e45a885a913b230c46048099186202243dc8cb10f51e36465878c90bf232c42f48599196216241ec8cb1079201e46588068fff232c3ff489b913a22a2433c89d10cd06464578190908f22bc42347f1915e1fc23cfc8af0f3d197645e865c908b22f442247cf91761f3a3bfc8bb0efd213645d884c8e87234c3a14881919a1d0a43fc8d10e8521f6467874290f723243a1465d913619722bcc87d0af11f3e43d85788f9b22042bc47cb90fe15e20efc7cd03bd1f1e3e781de8f771f2c0ef478d8f8e077a0c8c7bb032100463c680108f131e2400847858f0a00423bfc77f00211efe10285530aca21bc46187bf031606d446086fb0e4a21b4465880706d60fee20983fa87fb104c1fe45278aaa149a289c5570a2514562ab8514894b1564252447d884a11f2240c4250901136e21384daa54b154c2b1455f8aa6157a2b0c5530ac14a262ad9288a5030844940527b883249ea8dac55b2369023e14a808ea4d7088c935526188324982921c21f2485491610f92448fcf183c3f35217885a485a90cc42d243148a63589228a40f10b490351d1884247428eec5a723b9473611291cca3ff104c8ff51b3843e46ca905c42d241547d621191f4a40b156c90251af883246ba8cfc54b233d1f9602887e48493087c1244243843e090a122c21f048912c62ae84b08587088c16142c784460b1a162c223058914c62ad8530892310b4248448b885a122a244c42d0911465e11291968957157425544a98aba12a2257c55d095d0ede20d83b68777106c1dd43bd88360ef2206c4190819101e20c8406880b106420242678442099a131c22104c509a611082688593088c1644355844a0d521acc22506b1139621784e484c3088413043b588360ed21dcc41b07710d76112835c86af08941ab435b844a0d6a165c2230595113e215844e891b10b4246448f885a123a29cc55b0a7114d62ad85348a67156c29945378ab614da943c42b250d34562dc8d14a2db16ec8b65249843e4922951c465022548c6090833d2462053a946d28d022d4a860bf929f90e21ed645a87b48f931f240ef529d808210e294dc14f247e)) (q (ReplayFast.packedGroup 6 0x1a2433885eb110e224ca1f8e670c0a354465f83030c5d50fea1c8e4f0c0e0b4c317469ba846106420d869b04d60a2413082631cbe398c73b8057003a16142e080370596393c19c8e67091a124c4548007103e22f219cc6070842087420c841b013e10e440f87cf0efe0cec19c8d0c8d37508c778840f287e397c6d98e77252e1a6c7335297806e171402f8423043a181421c881f1052208400387cf0f364a5a34dc0371b66171402f8423043a103ca1c8e4f0c0e510444587cb0bd617b4350869f0d361dbc336887f10ba10e440f8829000e1e6c22393b100fd510e2c28268a88300dca0a543fa87e3baa78ec0f10cd612e42658f1ca87f00d4a1ec5c500be108c465882910421e6c3ed885100fa08bc18f85eaa8771714a125439883250de31080b10595509e11794258fa6507e42892bb8ce217aa94bc8511152111c350869f0d3601fc2f585ed0ca64ec43b78f5d90ba21fa6f5c03506d222826f3c5c50846001c3e788a90c1e181c249848d1ea12d5630387ce85f72d5473f942308da377423281f70ebe12bc27484f9284a379c6f5941f1bc20bec0e84f598c1e11fa7a7c3271e8f0c4c6544f39852648aa79acb5d1a7b50dc6914b559cfe508c3af81f708ca12bca138b5508ca11ac73f9423083613a427c94251e8e0bec79c8f350a322d5c6c68d1d02d24e5c36c929685f739fca1181f70ebe12bc20d82fb1a9a2d5c6c48d8d1aea34743b98209272e125495d880285f739fca1181f70ebe12bc69e82fa9e8f3d1c7a780750ebe07dc3a681e70d1e045c0808677159534f624a8f5885f7155c20c840f083635dc69e8d19196e35ec5a9820b0ee2063c37e86df02da4e5c401880103be0bec43e4f599eba14647ac543787960f4c6a95433892a2b0a69fca831596346e1888ab496ab2d5420d8e7f2846346c0b38d4b0412106469f94251afe063c65c875f03ee103c23284af1b0a35cca199396a86b161c1ae5433900650c62ac80e303bd50be51d83cd147d50b61618e8ea8570b1474751c382420d9c8e154298f121f62a13d41f284b1d540f784e909f214d2a11c41b2843176c0388268a83f106c244848b283b161400e8268a83718549035419803a033aa0bc5ad2827010ca095415904e10e2a09d3310465504604f860f0901503e2e287cea81b200c3db817ea817106c64983d31639502620c841b027b04f4358835ca80f18543225405a7ca02e2a01cd6d07a6344aa00c4c7022d4ffe1e58b1306062c9a9fecabf060a32ca9fdc419167e2c7415a8b0aa7f310649f053f78836313663083cb18994fd620c9300a7e70f341e5814d0f5e1afa9f8c6710c5d4fbe676830f191d4fb63538356a7d716e41749242a7d3025405e53e78b4a45ea9f2c79f0fa94f8e20d83eea7c3029416151c3829a470c45053df8b8a4f7602f8446a7b717147bc53d988362caa9ebc41908360d5c1aa857f002e09229eac6970d7d4a5e94b851487934f541e483cf16594f5657b83cb17f14f4e02493d18b7609229e7c41b279b01a41305209898e48229e5c4130df621ea9e4c7ff10254f1e02193c588664bac11753178d5e4c5a9e1c6fb0e4d4f063a387570d114efe36c81690a294dc610780dd26e2159a8f7c07f23de08c2913c05d006e01fc9138434a77b1b640b48771041605fc3d987b50f6e216443888b70a2a159c37884410966177c23a53bb83461c3c29a536d8ed64db29dcc0e501ce00b29dbc18b0df60fea9dac6e307790e8e36f816d07454ece15a9302836f150c0db53b182d21b6428953af9002202a9d6d07705023f229d5c32f0d6a0e5a9d4c54325b14e9e9378728a74b14f46c64fb79f6e0a3c14090649f6f3edc1418f8ea747159c9cb8805900a21e29d0d1a1005a0d0c1dc539f868e10229cec0a501a94e6e23782b0a73308140c6853f256f4adc952413b87a604ea9cbc3d302ce1b6c1d1411982323642579c53d15e54e561058182a7271b64377413b82ce4e3209bc13b026e07ea9c8c16927194e3e5af854315d94e363b892f384164bca9c5c62918dd4e26009801d01a94cd6104876d07ae10728cec0ed0cc64cd2431c19708151c363a287090e1a46742cb480f8df21de40c7852910c6217c40d880f117e20748ff83650e49356655f84b71ab14d960b69364a70f0e0498a538586be4dbc47f53839012205291bc617058d1ef63de8acc8f83065c93047bd9b2612ec6cb417b8aa605a491b856681eb062c20982010f7a06c407a80fb0f761ed40bd47bd8f821ef43da878d01ee05ea9c0c5b50da54dfe02e8256a6fb1164258537b836a07540bd53798df21c9a9bbc1830f6e200a9aed35d03694dd66c9854317994dce0b783b4a6e3128c41fc83f10e54dbe0988354a6db4a9493787248e8720143a152a78ed64a9a9b5c74f0a694da6217842d0a654d9e0cb81caa6cb1b7c1d05363803e057a9b0d1b70b2d4d7e0ce81faa5af4b5c0db535d8f86203296cc18b0df64b640db535b8f6a1eea3e4c7c903694d662cf84388f7f150c3df481187fa204429453578826201c3c683fb02c20cbc1dc4811902220329aac1ed0a6d4d4e4288578a6a302e49a7c7a510514d364288820a69701d412685df055d4d260468116a68f073c8c581cd0222011c0419324a68b11cc34753438e1a0afc205531988324c629a0d26f25494cfe0f68116a67b12cc089533b8c82) (ReplayFast.packedGroup 6 0xa1617d8285115a16842cf8e5e915b3c9c2d68e74850b0a14781469b97b20c3c5ee45798ebe1d345fb43338b0a1912142ce7f05f636cc199869b050a15e434d8db3285609ac14493cf1ba515e673f82fb0af11b0e1cc8e4f072115e6a118f130b8a15e46ec803500be0a2411887d10fb21f4c003879910a2111403e85eb09263c722bcd4231e26171420d93cf00d215e413582691da215ec2c286eb116a1c4c36188ad114a1f6c428822d0bd20b34735c66b0c9122d6a118f130b8a39ac32287d30cd621442f442859cfe0bec6d9828506661a6c20d88b5008610e441487db046208cc1358289059a098c9e7857b0b0a37d4367864c916b0bec73f8f2d0b6a1b3c45a826b05124f3c6ec48b59cfe508c17d8f130b8a085c20d8e6b0fa21f643e991ad0f3221442f5866b0c8a192c2c286150c2e0b341348f191d32015c03488b51bb200d4189807c9cd7106c118822d006a0b346ec864d00d2510a727c419083604c41ae4e4782d24e4c6f7d1bb02fd36ce14283331cbe36cc73a4deb8cd617aa6eec615241536cea118e63083636cc1358ddd1b8601a42bc82691cae15ec2c28deb1116209c2194deb8b8a4f6c2f586eb0cd639ec36786449bbb171402f84211196207c00384450926208442888290f3600dc03e85eb01e212e433584cb1cd536ce20d88c307e6395a5fbc4710d1d0a161428db287930f245fb4db388362cac1f78e56850b1a6ca1182851b663cf47a19423083633f437583ef1da936ce6ee8db308362cac1f78ede9b674f8c6d94de780be01fa6d9c5c50086108c67e8db31bce37866fa86eb1b9d36ce02193cf04d608c43e988510bd64f6433b84711db10a166ee8de10d360a146d94de7851208c43ec8827119536cea118ef0850b106c1428db3285609ac14393cf07da373a6d9c03f1bde4f149e7428580be36cc14293e31dbd0a1601f8179050a47ba6f0c69b1bc2379c6f58db31e0537c607d807c9bd7010c34d94231e7a0a247b74de79bce140c7234de79bc250ac1358287279e4f8c6e74de18a0638da6eec41b16560fbc7684dcb8b1a1b4a34dce5b06be103c1b093e31d9915e614c93ce881f50fc758433988360fb2199c69b06660d7ca1f8339081e39d41b48ec4881f0d7ca1f9423083615e47318e771ca61a5c1b294351cae370c207826b07d915e61af943f2846106c1b480431d723b1c6e5826104d65124a0943399cbe0da475a43338d36508c1998f131e4e397c79485c5067237641448035284a08c219cd4231e2617149e7829904d63b4416e86710dd608b498985e886671a6ca118de70d2e377419c8e6306660a247b08dea8667508c79f83330af2378430394391d390ce66ee83391cee010c6d98df1279e0a641358ee104621bac3e9885127b536ce021828928790ce66ee85c50d2e0874210841908365054a1a8dc300be00dc207826b04c2098c00e85850596393c30383390f96399c4158f210919103e6d985c5043a108420792971cce50e4727860728821f2aa1ac75f0e9a4f3c14c86891cae19c43758cd31ada02341878ae0a82b1a5c20c841b285609ac144826104c64f3c2bc801d0b0a181c1658dc89bcf1a6c6f38e751d8a010ca1693c584d63dba6f3d4231bce398c75c8f3f008650b413582310fb2209c91a4de7a78a50b41358de7285639da6f3d42d04d650242e284210832106ca158e6f0d2a379c13485850b0e0d7401281310596387472780410436181ca0a4de78842106420d8057003a007c034835d1b86163446582cb103e393c10d8de6a85b106420d826104c6007ca1a542b80863dbe99882308d37508c20c841b0d363c0c7b7835f278a50b400f806906ba161c35382631e5a3d0c6fa8e7b1ee209ac01b942aa85b3dbc1af93c5285a3baaa25c05f02f201faa16c41b04c209ac1af9423289a50b4a258e62a89b39dca25c04328774cc4450542d8832106c134858706ba04c42e0826104d60d7ca168e1d283f010421c941f104150b6021942ba87622829e2d42308363ad475c8e531d8e010c6e5826104d651244504f6fa846106420d8f6f278a50fc7298ec7008650b42c28dcb04c209aca24822f059a0b5ca15544984d650ea6e5d42d0b0a010c20c801d00d20b2c6e58e8f051250ec16b822ea85b010c20c841b04c609a4135801d287608bc16682d7285950fe20c841b284f0d5c1aa858727db007c13453c58832106c79693ed1d693dbe20c841b1d724fb47a1469b8d363c9c6eece751bba3dbc6f751c3814a0b2a7b7ce7500863dbc14082dd045e3d86a2087d89e43124c2224ddd80863dbc9e7826b05ba4f12443c09501711a6e34d8887066a37747968dd91e524f3c14c826b1da20b743388361045a1f443e987f510a217a427585031e4238dc350812b007e470c1e9833c9bbb0cd40218ddd1be24f3c14c826b1dc20d8445087d310a217ac33b84711ec137761998ddc9bc3010c19a8de105ba4f3c13594269bbb010ca1f826b1bba511e0039445903e10e2a1fc043066a0b74a1345798666010c2108335043a15e43e6882d0fb63774135941385ba08ba6eed4230836098413193cf00ae00742c28ddd1bc2123424988a88667010c2108335043a181416e941306665056a0a87ca866b508c20d85c10b8a09a40348ddc8667106420d833506663432443c69b28461d7c3a68dc31cc639dc9e785c504d6))) (q (q (ReplayFast.packedGroup 6 0x38fc3774e7f90f639d645886f09cdf00941654e6382561a8426d4e5fa86221fa729c091059537d66fa82849c7f206c45c4e3791362252715c33f0ff21f3264ec7f506792c663c7882890c3209c8e8426f84de396c7158f0f1bfe327420d841906ae16341aa802505962c6471886930236218474a82851dd60bd402083710836321c9f98c889633106420d8c9d06aa0d5c2c6802505961a4c9eb8b1910c23bac210828504323b3474a829f0542181c6e98f031196171c9364c9d86f63b3471b8b191bfe2184a048eeb1c623bdc7048e271d2a048c34a804106be0a1413a82d305ea38fc9f98c9d185938fe20d8be7046a30aa71bce2b1e1d2c667158b191e1d38ae20c841b0d4e0e0c1ab4b199dd62c647844e2785c64fe258cc8611632382270cd1a504a937fe20c841b07024dba64ec23517d12c666d985b928120ba49f5938706f63a5476693eb06be0ba468a8e311dee010434a81231c620a1420d82f5193a374c0bc93fb27e62c6264ec41b05463c0c3758cb327fe32726f8c1791809218643085a91dd521861378f0f0832106c35383570706396a137c26f0b5a3baa137ceeb04de38c40218df110c237fc70c4e23803a034270cc861008638647b74e1d802e00940674e198832106c1af836d06ae1a9c7724e0f8872474c3174df188360fcc1358043083637c41f74dff86e63dba430c26d050909be430826f1dd537d6136823084df09bc2398f0284df106c20c936f06fa0d7c0218f6f050a09bc1388dce9be30d7c7b74861850a106420d82731dd6010c430936f06be50ea6e1c07d1b8609526ecc6eb0d7d21867758dd90086106420d8df106be0d541ab80250b1a0b2c711843910521f6c4304dd99dd637646f847b98f72060a6f8c043050a09cca1d4dd99dd6010c14285c72812106420d835f06e60d541ab811b004a1a4c2c686a7059638647548f6910c2108414282190fa221343e784db0c0e183c28b8f7128363d526e1c3130bd536fe30388ce996314642404bf78b0e09a2569c5c500be17ac03e84b9088908b611691ed0c5d22d62e287928fcf01f492d85ea8f2719dc2f54009892a00248d591a889a70c1418d8cb0881f37fca1c8e0e86c317142f543358d1e045433b80ff15a50bee189832716390a1673f841b05f60a1492c8297053a0cd42698361008600dc6e143618836496414b8e5b0f260d7c1b0840e8f2716b420d93c524b1134e3c984d30a063cb23cbc58d05951e4e19a841b0ba209a402b925904d60a7414b87971cbe376471b803502f20db403f87930fa608ac16682cf1cea3a623cbc41b24b20a742e8826900ae09ac3cb85ad008622d46df8bf704621f643cc87e697ef0d7c1b0943f1c4d22d602185ad06da3dba3cbc41b24b20a7413582972846398c6e18e1d006e05e46f387970f5a22d40a6835f06c650fc72948b58242048c72994091cdd22b60bc8eb51bcd1f9e03e810108de38fa269c3351dd6106c2e88269003a015c009925904d60a7414b85a909a600dc21c84f7105203c43ed87e7115a0dbc11848ad81f637ea3f3c0d1059a08bc72d44d38b52134c6e144f7806e3b12269c36f28550cee17982eb0c2e0b2a19ac41b24b20a6c768841b24b20a6c14e8dcf052e395c021826b0ba209a402b85ad067608bc19a87d886770b341678e751d210cd63cc807d020211bc76c428585f639fca118285115a22d47818335059a3bc4269826b052608d47688dcf1daa50fc21085c51d5a08746f8833b0bfe1f3c34b86a11dca13ac76d433ba8463b546e7805f043a3b4401b842117ee3b9419d80910efe04ac76d84f7024238aa19dced5000e111424991ad043a10641658eb9091a3a443e78ed7013e1f9c19d877e97ef508c76a8dcf00be001c10e8ed1006e108434b8bf71c561f3c75c821d1b9e508c76a805f1da200dc21080910efe04ac2768eda9be300dc3c888831be20ba476f4bf78d2e087421081210872207c00387cf0efe024475c44d39de222b4110841b252a50b42698dcf17ee3a3c6fa44d39dd6106c131858504c200742e08587003e015ca168221252a3bc445a9423006e134c7478ebb0d423c7476a8ec11db53c7620d82630b0a098400e85c10b0e007c02b942317ee3d0c7b48ec1a88e1d540f784450926123478e4ebb843a108420d82630b0a098400e85c100ae508c21c881f000e1f3c75c8bf71e1d3ae620c82cb1daa3a44222860f0926123476b4e8f9d1e106c1f986b507253a3e1c38ecc905f1e1c41747eb8c1e1fac3f344d3806e508c21084190836098c2c28261003a0b2c2e08587003e015ca1688b50eaa07bc75c8e8f043610e440f8007088a111c249848d1d76183c04f87cf0efe134c7608f1d89ca139c29b4ef18836230c19a823527b1378620d88c2866b3c0c45a8eeb1bc20a4c7669423066a378478e803704d63bc402f8de700fa106c79393f71e530f4c1f28c469e4f0c6c182940b196537c676a8e0500be37c26f0c41b04c2004c6f04f2198520c3c61e4f1d915a374a6f0c41b24fe098a19ac79b111a22b475a802f006e010419a8dbf0fca373c78c8de1051a3de278cc5bb071a468a789c5ff0c913b7e7708ed50b8a4aea763c5850c993b1603e8eb58f363a7641484389cf7181c3174e758832106c162941d058536ce17293f497ef088420d829307124a5245acf030b3e3baa456c295279d) (ReplayFast.packedGroup 6 0x4a1c71081ad08722084428827908c2370402e84f728e203f4720411b823638d20d6c55d0b8e171471092871c7505ae5e6853f1b25046e2808d7328ce3c143a9874b09da3bbc210859f007a046c0b58f4b1eae1a5421c881f035a1f3c10b821b043a39a474f8ebd28d61cd47a98721142906b62ae85c70b8a3a149438f3082d700f4782859f084213b42a8855d012e2d8c6dc8f6b0fca232c0d6881f1052208400391a50f021e6c3d28851090211fc0b5851d051e0fc479b92871d0e171c02e8ec504aa489c2f685eb0db619540b386e90a3d0fc62e2805f093a0fc42234b63807a51a465847e59e0a167c2768de908c210e479b881f0f022d8c23f411b82361f925b1c49510cf11c47ad47e589da3bea1f8c5ed00fe1b9c3748f5d276106b601e859f087220a43d2805901e613dc05c8289052209f41668e711dba1f94743416b807a06b407c80b68237046c77a412989a2110c3bf411b9ae6519c777803d1e0a167c21c881f109a1e042ba856f012e1814307851928ca11f426a84db001a046c7b98eab1d9651ac73e81291bee11842388f45092a3d8a094c82110a220a43ed879b007a167c1448b63114217ac7a6807f0ede0f7c723411b8aea35cc777803d1e0a167c21c881f109a146426d84d502d6046c3c0809708fa20844288825113620a43d2856f02520fc44338dd716c7167c14485ec90cf1bac38ec55b1b124ef45ab43f1812e156c03a804707e21b9c3758d8916ae4e340c084950f66216428a43f18d7e0d7c0af81a705b602f2094c5751ae63bbc01e8f050b3e10e440f884d0a32136c08d8781012e11f4a32882510ce226c05a81e903e204a402383f10d7e0d7c0e6815e87e31bac741846108e2399424a8e6c825335cc7778575007a3c142cf8439103e213428c84d509b605ac3c0809708fa2084428882510ce226c41487a50ade04a494986bd0bce17b438e855b1b4a2d8c2a184b507b64bcc03d80b682533c1437486eb0dce15d428c84db023651947418e551b6239646e2837d025209ac13e83f1074a3932741c55b1d06493c0d385450d7633da741c381070e3aba306c387262918262ae85c70b8a3a0c9438f14825318242a8860d10fe217443a8519012e156c2ae84d509b600340b581290a2a110423a84b31e9a159ca238d9e9e9b06b407c945f016d147e28f851d24253a362ae8e8d250e3d1279dc55b27e536ee098835a9ae735cc2768f649ae7519c7a68f051eda51b42808f250b3a10e44108851103e001c7448dbb0aa2156c2ae946f0dd648cc23884611ebe3cec24a8b531ae635d46bb844502d2082c0bf852300c24d6a919d4671e0a3db4a368501016a3c942ce84391042214474481f903d215746f6828f0bd651cc22c8f5f0222485491954739e0a519c7b6859d1d123c9421c882110a237b479d847500be51c62ae84f70bd603c433584caa8df3c14744859d0bda51bc1478deca8df3d342ae847108c23d7c79d84951af551b601e85011e4951ae2dc82e5270d3a262ae85c70b8a3a249438f3aa8d31e04a224e9d8f4a3a72323c6170c8d08ce2d0803b0465519e2818e34a8cb146473143858d4e04c41c2835aa8c70a7c95c4eb58b5a3ad2a30c55b0aba4862a2fc79500f92b0e03285c9088914a608880fd1585026e10592a510e221b43da885f0f1a060c294809b01e602daa2ec771254a516e59b86f0a8b31b04a24c1a72891515e0b4820b0ed64a84952406b80d648ba3c3c78710493b1e2bd8ec6a8ab33e45d0853f19ed514e2d48c049b7f0b646df54518ab615742458489004a1634272544f8ab61574058862109215136353835aa8931c4c2a754478a22143c24f849d2425510e27d873681c312d45ad40df81be03843bf543f91661bc2a1ec89d0e4550ee97d8722a87316ec92154358ab648a2a12c53f16ad508e1de83eea83b140c39c54158ea61d2ca09c6cf0e7105360a687af8f5e1b025b2c3b907760d1412d859696c314f45af4aef95de504c5b0854316c9504e29f854116d5502e0ad81caa8131d4c3a58738a7ff156c6bf853d1b0d4fee914850c9e33014478c4ac589921a3a3cfcac50aba360425b8d728f2b1e7c3ca53f784221de437c853d11824bec39253f382661392444c89b11114f6e2ad811b024604847098e030d6213929ecc131249d48a62179228a7af16e495c53c590422144414879b0b8a017c2f5831f00f94dbe2ad855d2663185424452c398d614f463447298ed61ca294bc70f0346102a94ac60524ff1694707469f8d3e1bec19f52238442087c15451ef898612ba579cb370ddd2bbe5778af315e146ae9a685eaa3530a3c95d4f8d83c24b0a7c1c06504a93e061d282689963025c6584f719ee20da41b58f809ee33e0c1b98f8c9edf15d426d4f69829e1eb43d04f61a38a477242ac8550fed3d561d284088e071c0c2984f438c2e192279fc61509193cf6232868a9e5b18842474f2781fa02fa78ec0fb1def025c05c4ef1833214e2772c6051dbf19bc3174edb812e181423f4ed78b8a017c2224ed18c0e0b6415c4267874a099a762c5c726fd3b062e285ec9d770e941ac4eb98c0a488a42bc8570f620532366c6cd0e6d3ad602182329d5b00ec01a8f7c8fc30af40cf84048657095419587f10fc13aa601280d49d3309b41174df59cb609bc7758eb11bea0d9c7184df58b5a010c9988df49d1f)) (q (ReplayFast.packedGroup 6 0x2ddc5bc80bf0ca612d49b844d796c617b42f5876f02821ad40f481f100be379c569844702ee4e4c45b84fb10ea07242b38b79028e2ff2240c4eb1df5098638f84eb04c2519c020848109ad219e1b682308903167c21c882110a20a3424088b510ce37a226bc71f04c2519c020859f0872208442884eb1d022d8c76e84811bd236bc2388e710d7e3d6a240c59f0872208442888290f36207c0038b6300be0a3c56994711eb50986a338e491ae6098426b8481050639e2240c0410e3e167c21c881f109a1e040918d731d06120427d8e728903156ca0d8e691b621202741cd731c920a0c26bc0410e3e167c21c88290fb63a0474184d71cba08bc1b693c51d9e38046eb4e49a8ce0d7c6b9859f008210e441487db1c923a0e1188e5c9ae709846b98d151e1935ce38f8e810bbe1824020859f087220a43cd8d73104221445b1826b046a17ac33586cf0c963c326b9c04d1ba216ec6b9824927d609ac6f9944b1dc537462dd83891d05098674082611ba216ec1c4804d1d070a4c1244e4d8ee24e626e8c5031c6a01042cf8439104221446e88e49850639726e8cb632575135e75983671cb9098626b828d04d63a040fa8759051e0a0c6e88e5900d2098226bc59f16c6140ca0f8e34890315442ad855d0a32135c6c484db1aea15d434e848116ae363404e820b0ee2511a658c5191ede32c2700c2991c013916034829504c138f6009826484c337ac1304e258066512a700c3a507d909861dc82609bd70e0c6b9406b80d63bca6dfcdeb099536e614c92cc9b5f0e246b94d9f8b420a0c35f9313046135ce14a93d296c717142e3871f8e3e3bca5aac29324912be61448230942b040427b4889808210e440f87f502420cf49cb8c048e3f15749438e808e3b46943c847198c2e0b9c36bc0a5058d1afe2d082830f251af602184388c674d4c2f54609817a38d22f4c6bf111217a22f0c1f903d2045a05ec4fd01791486700944f1c2106b610d859b16a902f63a9874b017a1cec05e8f050eba1d2c3448f01035a19c4786450b87ae10ee0bf82b9a55a10720d6c55b249904a67a985191ecd02f604d8e35017a0e3409440bd817a04a69f58e0a817b382c3a587530e720ba432580bd0992056c06940bd8ea61d2c1c687391c161d743a582e90d1e192a04dc09b26de026ca278f050252166c05e81ad1c4a086c30382b909ce13ec27c8e431c9638e4213871885733c1409480bd0136513c7128e450c0e0b640d6859b0572392c27584ff1c8638e421384371046224c9f842b98c0e0b6410d8a150e4238e42748e43084e178205ec1290a16026c15c8f05289e394427e8e73017a140473040bd8c0e0b6404a859b084200f450a8e7d09da39c421b843b103e20a441183f7109a1e944498385017a18cc72a85411cc50ae6094809b09fa1404782859b289e0ae42908ea31d3610842768ea1086e2094410889b10a21af434a86088d7b513c7828eab0e3e45b41358f788c131c8435e452185b2086c2808f050b36513c27686090e3e1b5c79184270e3a223c29046d79e0a140427686090e3e166c36b86930a063dac350843b1d960fdc098838106b51c7e78285c70b8a140c74646d78842181c10d86d68c13181c10d859b0c12108450a8e891eca1c6634a86d7a4da10da304c60705b2086c2cd8f230c121b5c79242b98a023c142cd944f09da140c15c8e9b1e4618247928f2f04360b6430386d7884e1c842f0c69523c10ae62cd944f08ee00f421c882910461e9444982b91d463aac3758e93070e0b7c2ad855d119e17fc2488091004a02f40d3924e857300f416c8af90bc2181c16c8095007a166c2a8855b0aba45ec15c84390e3e1c6436b881f1052208c8d687a511263b4415b93e9110e3b7c31784130a82150c06d866d1b3e4be498d45e19eda0e342f04af985b200f42768a151eca1a5415c4a15884236fc8e984368bc3181c2cd917b05721c4c34992468573181c10d859b084210e440f88230f9e224c2f0862e82533c1472481290b3e140479541299e0a026c724850b1cf251447b3944f1d4e04a42ad855d091217fc2be85011e5600f4a22842704360ae43e782cd0d424e1c764491d85ea0caa094c55d0b8e171409448cb804a057a15cc427235a1f3c15c86a10d2a0fdc76483851ee51f9602e8af88e3b181c8d687cf1da21a8434a83f71d6e0e14797452985c20b54753450b81364dbc782849d0fa6214414185a10136142c0d692bb1c91142e782849d0faa224c16d85a10ab61574a28848b091200742ff8585245e4fc43ec88270fb600ec2d082171ece3d0421c84270b8a3cac3e6850b0d2a3dca290cf2b1d36181c9f8451d8262057a24ec03b0b420b6c141822e82371254561409b823613f404d43f18b8e017413e8254866b16848f441299e824a1c745409b823638f41f8809b1c82125472080b51e0a1d740fc874b03d2157419a409b893a38e401e8f050b3e10e44108851104a226c41487a5012e06b429d855b0aba13ec2738e4b1c861a5404d85e70d7a19ac38984cb0a9e03c40d380b6813738e401e859f087220a43d2881f000e025c21281ad1b5e154437586e908e2370402f8ed7088e127c288871d0252148c2908a0b123a469c04d449d88ca390424a8e41093a11b46e0449d816a07e40f4855d00ea14a21f8ce3b07e2114c71c43f19e0a38ec01e859f0aba) (q (ReplayFast.packedGroup 6 0x309c97c830326094c6e1f28b32a60b334c66a9251191d4be66b68ced07be2d32613c2d305be15f47f586d72189090e3388243051a304461383e51601090e1698671218a090c84f8279183d4ab664083e5162129e653c830f186d494635d83d92221478692891e104ce4ab295dc31d060e0c645f452ada2c2443c375929f1ada0c0c669529f863a0c1c65951e184ce41dc2dd91e0a52711c47dc51e1a2c2443c3758c8121ef31841888c3884cf15f487b83f905a6099c8cfd1b90dae413a133c26704d643dc1fc85bd05260a7c11f919f05be16648e991e0a33f0b4c16f857d252616648f082c91f46467c84c5293a18e0b247fa52518b7641da87bd0f704cd490605280d0a4670e94917d3ed06b143de87b9076a413131433451d783c207b408751d38afa1d4436b91a98816218c0cf80d4a1ef0a7c2de83bf0b32474a133c2670ce243da133c26720ed45b601b805d07e21c7403e51018426071a133c2670cee43de60f8c6d062a3542133c2670ce20fe416f82d3183e09e414790f721623e747f19099009202948eb50f7848640fc92891a91f450fe63388c6c84cf0fe402885bb0b7a16642bd9151226e458481a80410872207c41091a50fea214413390f7216e171c8b683070bd543de2de913700a240d402085990b76458421c88251136207c3fa8f0b1e0e1944126910121ee43a434b836b024248225edc0410d2e47f233ac16925e50fe602885bb0b7a16642bd9151226e458481a80410872207c3fa826717c616f489b857b0b76458402890350082166421c881f0fea099c8d2857d0cea0fe485b916d062619a42628a6487f3014481a85bb22c216f489b8f0b1e0e1664328824d0486440486990f717b643a41fc836b0d2e01048fe86e70e862222913c6bb190100062e385eb1106222c8d28827000210e2904d1fd067e0cf436086e90db622248f7c6fb0e8547a634b8121067d44062bf857d0ea2090c880840b074a0dec09c835884cf014481a87510eba1d2413c828f04ce42da8f0cff51fc6467c7bd51d384d644dc3c5919f1f9147168d58438a33f171c8cf51b99fba0b7c83b516d87e238047e4806508ba4512121c57d0af645b2028c051070e090a677c213021d099e7e48069009233bc1338243073643a41af91b7824212028d4c10b011d467e01b919d9d56370e02e881f105220848d2879b10a2370a8bdd34d1f6d45b6132801d058d44063a890f9880e102405682c6a1ef15fc2bd83a504ce410600f835ca07f454416990cca07708848dc422d8b4e08b27b0c03b1ec1408e2cf8df08fd710943f5502184164a7a386c7510e1905ee105817aa03f164c8db4dd98b3a3762793c0311e4d3ede2cd91a89ef312dc9b841b7840a06da677d3cf19dd39ce2e58e72924f08144934af98b422be27b7c59f25393db601e84389dcb166c7724f65882e50c22b1c5530ac53d7e3b888cc8d7b16b435e4e8d85b23a32724c1711c910ce61c38338866b00d419a4ec584fa3b127aec66323dd3ab60218eac9e9b08149824437884210da40ec77910393d161519240817b050405e4f4181d2482279bc4c323393cc62ad919e9e4b07840f681149dbf0b3c8664ed19da20c0c184895a9da3259c18089849d5f006400d92789d57167c45e4ea7809e4ac2751cfb704fe0a347cb4e9b982e12dc60e4e8d812a181c15b4e8b8a56123a744c213268d3a1e2e585cd0ec50e8636d83a0907f159441f84a49d0b066429a4e838eae1d4435992789ce718442d785969c9309641dd4e4585163eda701c21301ce07ea700c5c704a937b66f6836706e643e26f6d03f06d240826f5cdeb06d20d9c81d4deba03e0dcc87b4de79bce44041b990229bcf0da41b390409b7b157407481fa9b5f08240bf49278a7e4a92492c925124e165a6b9c203041a08245184cb18d1e0aac330826897fb491415093eb0d152de63328596859302941644b778ab64d7a569c205036922b610192b290cf1dc49c9450f892a35e226bcf57289e3aaa240c69706790f3e3b8820b265a4ec2143c37306d63952130c55b0a7e35fa122c6a70da500fe01f91c50461026e04d84ff1ddd026e240809b04c20a1c72e82910b3e3a042ef8609008210e440f87f5048a375c6f58eb284c3026c1df8e8103ea1d642ef83cf0c1209847228dd6879f026ca33859f008210e441487db10ce3972130c0370e3e167c456424582461a841b18c05079e0cf204dcecf013609ac1418e5d07120fd204dc2610b3e026c02182451c0e10e441487db0939091604d804304c2167c74085031c6a10e441487db04620d7c1b38245093a380c7008dbc848b026c021859f0e3e10e441487db16c6208442885eb045e017c18f84f68137098438f859f1d02177c04d8dfd1c0e18246d78389052601046de8439103e20a441080070f36214426b409b9d9e1c7c5b1859f0bbe026c01c8439104221442f685eb0ede20a43cd881f109a001c240812304c21ad47408551048a36c45698dc500be3b5c6f3844709ee194c0ba81770a1e4e4c06e88b111721f1c43d85250d3a136a569c14103d207c42ae829908e213ec7368e73039206bc5bb84b516f1091638f8b630b3e177c04d80390872208442885ed0bd61dbc41487a50f36207c4268781000e1204091814104c23a040f481f10aba16ec6d783890526091416684d709f637b40e481af1962) (ReplayFast.packedGroup 6 0x4162a46cc410d7631fa3f1c7e31f0551ee0b3876f02764e5433b8d2f8f6e22dc05f4743882a1b7c3a183a280a3227ca3d8050984f193c0814a7987ca0f2c6974051984e014462f808d14f1320e8f58182971b320c5c6948b8a864802a44c54d0e71521e1f48398984f309c44f5485896a082c3ea5483879a02faa40c3e90551309e613947ba8f6134a613cc2728f70234028544b8682498259ec1d5167950c61a093f1a4c24e8e0f583bca56b059c1d0529f840a4aca87bc53b0e7140563bc92b5103940463b88c8e9bd7204c40e4c8f84164e8a640c7750acd31de0b3817e9867379c80a4b119bd64042028c89f26f615f42bd866901d201442db85b90b5e0ac415583bf1622016c2628475022e112c109826907d230cca258c8f18ee0c0c6698b9b07f2332a63bcd6d1abe0fe45de4c33860e0c7494f8caf28623222588c4c5077e03a408b821318662c4463d8b8d08ea112c1348c7707d232041fc8c4298670efca3d8475089609a41f490f727e252041888b7b18520fe46195481970630f41fc8c58a8e32c2c58283111621016e02d8307063a2c7202dcb4d06062c92028c051113e4dec046805b059e0b742be857b0cd21314a388112a8ef51dc1b0547f80be4d6e8cf83609fab20e40b947f18db60f4c37847d58eea19ec2b3405ba6f6227c046805b00a2089c2fc82b10faa023463d83bf0afa15ec3a887490cd2480407484c50a76045c39d82131906150c5c647d580b6317a194c43d0da216fa02dc05b062230d4028937b113e016c113808d0bf20ac41df85f9230a4d1a02dcb0b26f6227c04685f900b61f541948c5c8fab19cc33b8fd48653227c9bd8051044e02342fc82b106520efc3ba92f302ce311a194c3bf011a17e42be857b07d2317461e86690eea03a4262811704262e0c0a391852041016e028822726f6227c04685f905620efc15580f104d615f42cc857b0ea200d411787d90faa1e643f8807d0652015c02c805b082e19a413480e9098a0fa41d28113022e317461e86d703fa07841098553081a2e0c628814703164d6c0bf42b98412051c15c8180a8fb04e40fd51d5a3aa20528dec6db02ce46f2a3dcc5d062230d2a3cc035066a017c8f85477910646947c15475986e0c3c62f54738afa15ec3344e199c321f42a38c6d721a54f963a887490e754dee2698c2714f2317a7c1c5c91f054b5e197839e9f5b080c4604f898076221c9f2822e9ee3063496b9378913f4aec44f487d844e3dc47c483671f591b3629d873a83a71be443e41858ea21d243664181830a074c0c042018402150c7a6946d10e221bc07d87b5241e4dea0dac1d5036951be40083a0a8db150c7a69211037151ae3b98167210d51a6146827520994b9e3b9908694774b9ca348a39078e28eaa34c3d307be2a42973caa919fa0f1452544d389a60c7418f8307150146468c891230ce24482843c20925cd41566a88303197d4046843901106d64152a2fc0a701a14c1618e830719514aee95d93049f2f01c41324f8b9f1609e47cb53c98c52308a39fc5c707e21cfc2f54f999ee23e62579c77304124f22420cb4d24022d9a3c2c5c70c65064635d8af30acd052635d9392813b1aec3b380dd0ab2081c37788b711621edc42081df279621ec0bf81830946047c04e86f9028e052403b81910f09512e6b383031999323e6768303191d5116105944489a7134c55e83031515511636d81670ee2159c438943f8f6a200445983a102fe0dac377543197260fe4656541f8ece1aec37753f388c212aa8fac6db02ce484a033c06900ce0ef2849c7710416159a415c6f910f51f7e3ef82548fc71f8c41591f4a11b423433993f2a11b424c33b908ca7e719c484553f196160c4458253ed80be13da9e4d397279210729f4c0df11454f3e20e943f102d4f16104925aa717051c9c3d2a10acd4dc60bf81d503614d7e2e385eaa68f084492d52bd82620d62956c1f3021d480694092011039496e3bc92bd1039467e92d807c90c31bf491c43f9828e4ef2133c4c5022d090e0b38dae80a315f4121826700a20b4c8cf82d305be15f42d990010dae4342028c24304ce01441fc886118be4ab482d4c85a8b6159a5f1cc3d07be2c2a430d0750bf221821fcc7490ea216ec39b83f918be320c64085b30b76443492883e3188608f45f143f98b6644349a383f918c6321411e83d918894d1e2dd88612716315411e9251187d014602885b10b7641d2613cc2714e9478662a823f862230ba05fc6db0de102ee05f80030175014602887510e921cdc83a823f0bf24782996c1a30a7147868f093059aa20c5460f5227a4da47428f0c31d0c520c6460a4c27864e31521fccbe50646318a11fcc6d0ce611bc83740518b66014411f8c2705a6434416f83f92001309e3a887490e6e309a8e9cb370acd309e2d9915f00a208f46138c83244e310a613c5bd0b66014414f829304d631541938fc7216a01742cc84f722690fe62be91d3059101462d985bd0afa014444f82df05a640048af91352066434492282c906be0dec1fb90e70d2e04841fc833e97b3065c20442678486099a44fc86117c6317c1848c3690c32184191831117b119ee439889f0cf521865ee830d18590fe643087f684cf45742d99076848715f48f083f905a6090c2dd919e8487478413383f905a615f43a887490e6e467c3388243047a))))) (q (q (q (ReplayFast.packedGroup 6 0x37be5fa8c6314f64d1a6f5c0510ea21d5c6f5948b16f624e449b830924f22dbc1a286c907d21acc36f8b87099a078c0f993489bd71dc410587510eae26144c38b8324f2150c1a286c9254a1acc4388c59099a216c9d84c798ee237ac6228c63171e10ec0b48c789bd71dc41058c5f29162df43f186d9170d317e3b88c3d29ea2e0a5c6cb8d18bd319e2648a7698b74f2c6f54c47832e542a618c19f058d30b63b581472a0530aea3787ba967b07cc08b4b37828e37ba53dc4b314ef19349684a7590e24a9251ac1f30229263e217842d0a62263a4cec20b254221c445986bb10ce319a4bcc99b133a165a252c4a514e91f8e1f293350d763a3a291c20b25422cdc9a544a594f628d44bc8a7704161a6c13591e100a21944a3a86631862037425b92a110e221b4459883d094a148c62687e326960c3c6234523946a29dc10591e128ea198c61884b7254221b43b886511ef211dc06e855300a21d443ab94fb167a0f945838c2d130e105c93c86df02c207ac3c68c59079e13342918c5a967b28d453b91e128ea198c61884b700a22cf4615830f294130ae3ab94fb04164a8443888b30ea2261c61e9279068a31641e78867160b1334a6e4a35960a28d253dca7b18c125e653a8a770ee2082c1df869b04d64784028865128ea198c61880dd096e4a84438886d107a129479087e3061e526a3f1c20b254221c43b8897912ee30ac93c8c8f29c61f8aa4dc985130e311c93c94e318b13c861df869b07d23c8459eca77167a54348f094750cc630c425b934723c251d402887510e9226144c392792a1e526ca6cc54d29b1543e8f094750416198c61884b7254221c445987710d764e4c62c4b3da3c251d43318771167954365c1830f16f54d2e3b8934aaa17197c3a88409081608941a482c7005249e259ecb3d1f3154263b3820529e9541e2c78668aa0b1d4443194f9038d4d269a483ce9a5f082c0b3876f288a051c33b8d2f02fd1fde10585530db6059c20a876f29ea150c952887110da1ed440093cb10f605fc1d093970dea050c019833f00ba01f43cc87f6aa07150ca7b55018096057aa7fc19706821022a76c6cf29d953f604682aea9f7088411283b6a9f3186c36b54ed8ea21d24a7654f783fe4a94438886f0f6a483c0dac1b502fd53d62a186bb187730ec95254f38b9617f20dec75f0eba06f40ab93b903f54d769db818b26b953c604682b0a9df00d48f88334985330f41888c28a9db1cdca75c6110c912de63338b78a69312cc9a454e986921022a73c01b00520352a72c3d7087546ee26e8e849b5f46ec6d7443b841210eaa71c8b302da1ad49c954e180ea46faa6fc3890e6d4e2e0b3820b078a4e2a21dc1470875537635a86b29e531d443a4873698b714e462d4c4d9e523132358c225085e1ac42cb534b991e04ec9a580bea9b711bc155490b9212242c2cb54d79326265c2cb46df868a0ee20b6c6df02da1d443ab885b1002535aa6cc6c50e71416610592a120b221c273ac34f0811145642c8e748887082c950887110b61ed436c81690a2a4e340bf8443006601f2a6bc51326ca133419786b2a9ab14c40d0848c9d471b643784e459c8a3a8aa4cd1d517c129ee53d830f187129dea4c8a76a9a703bc0fd54d1840a295aa67c31b195149563b886bb0abe30ee438886f11662274377874124a92cf659e8a74982b02a41634bf598762fd4181830118292fd665a831517e930ee61d8be50612318aa66ccd119ae3244a228c9e8ac3082c0b38560a99705a484354c9963e531e1818b42a96f044c65894bd2967004c00e821301a942fe85f8301296d42fe657831517dd014685f94b318ae0144a6285f70d1616dc2dc866329695316a5f94c386020c0c60554c187ca2302a5fcca9062a2faa9a0d341278552f608b80e7196152ee459889d291f1aeca4754b9a9720c541808b1ca9732bd41818afaa96f0c0c6074bf397e60c541808cb297e72fcc1818c12a5e70f7c1f28bf8a3ab30d41848c5c9f430a0c1368fa0a1171dac9794be38ece4cd435d91d4960f2f8c1f283d9160d00fe091803ea093412484554b398ae014433184c90bea52ac2dc85b7296652d60468475250e0aaaa59d4af18a952c61848c34a95f2f7ca56c309185d52ae26485f50d1542fe62b84c900a1422e845826d217d4a36966928ca0930a0c13c9048a09b0a3c13b82812099315e62b8a7529532ad41818a82a94f0f5c9a354a5946e0c0c51f54a3a6a60d82a50cc2d293f0f949e24c5798ae527618d83051951315e62a830f185d30c662b830f1861526e61d830f18c52c16582830f1615526662e830f1869525e6f786eea92b1b6c9e55493997a12dc65b546d828e51b2950c7710acd2cf625b8c648ac34a842b04a73828e081ca368a7181f6524a532c14707be1dc459e93868d371a6c5328a71062a0c045404a7194e60c245384a658d362994533830314d51a6e34d831706420c2c616469b8d360c6c1828be8a927051c7a6854310e221bc3da920f02fa075456954918a6e4e9e2738538a5e34b347cb84748e534d0439452118ee21aec2a193a71e9941660b387b51166060c14780bea0af4bc409d501380ea0aaa7ccc20b0ace21bc9078147270e40840ea80fb0361379e90892a49867379c6199059212937b66f6908f20260dac82b487d90fa3e62a47c7230e821bba82cc36b06e6) (ReplayFast.packedGroup 6 0x10ea53ac77114e94d2e1f7829307794d265c992e31769339667292e3191116fe11c85bea67f088c10f82eea6730ba408953338ea21d242a3873a8373260c99981b8a65b172c2ea82aaa5a319cc8874d278db2349a961cd511a9e12d46a4529f855649948f7c6690c360bb25ebcb9d06222f5a8f5d1eb17a535966b58bc11c9a35928f5c311173147866748e4d173d47563bc9201273214ec29b8d8ca37715046c45199a13e0bd4862511b9f6a448c889911b00be169427b50f98406260c99981b0a1ef1d443ab85930d6613840164f898b12541a63ac75f0ea21d743a48c749e43369c9a38d6c8c3318642464edf9b4e35a41888cce9d373414747c311191938ae6b08bb72a12339a6f7c54f0a19379e27d873a99631d7c3ae8c7b814602840fd4c799d3629b263ad26504d131ce6768d6f2a122ef2633c5cb0baa0aba629c1bb01a9313e15883e91961021e04394c90311312e26492d09703078499f4a7783d60ee2043c087031229dc1818b811aa130ee9c48268810f1d443a48c4b189e1534a098a77189e30ec62982130cc60144264808d0bf6021c089811705560ac4a5a80c703da07cc110918908524ee493c815318bf138409f4c53a9860622627cc4b031229dc18183011876314c60584c90e9202342fd8113189e08ec06a801d0d9e198433187510e92113c23a8c5b89f21ce2629cc3b1896062453b83030602014460584c90cc61d443ab808d0bf6021c08982ab056252d4a738221231249e436284e90d65313e15883e9296d313676f906e810f468c92180870225312e61d818914ee0c04181865f00a2319c60549f18db22eda4edc42f085a27c499689da988f1d443a481d294ef2e0453b8cbe97130f94a454a77998229dc5c480510ea21d244d489a7172a536493c4b89995232f43b983e503fe107440c887500a21d4490089270a762e2253bc65f187606240288a7718ce2fca51ac1e3146929de65e865f03120144654949f096629dca5f4c458a864ecc622880d05be1f0c94f431ba94a0c1418d8b1c988b4ecc61ed199278530ee0c48c3b299e2a0c61dc18906060c1455a4a8d98762a3418d8cb298770c141818abe986b1b1435948618aa62184493426781d202341334bd98a7a33da5c7c6bb0ee230ea5c6c53f031a469a5c4cb8d171210bc216853113552e36331865f0ea232ec90284dd29a92e264d39278970f150c6f381b697034c140c44b7f80a253aa5bec6fb0df234dc1bb8d62966f07fc59b4b07a18a0b4c8874b0586922f6253dc54923751fde3fb947a94eb082c950887111661d443ab83cf160a4e4a4cec5470349265e1e9820b0ee2264c40b881c932b0f4c291499382ce1b6ca1f4991a542263e36c945a931b14ec2864987844a0ef24c2c7510eae0d141db86b3052e13b41ca4983840610724c0c221043e0a9a4bfc20f096e159a4bcc2f5185d25de23981129273161c2c68668836b051c0ff841d102e20643da87c303690626586818918dd1bde1eb8cfc831306246354693a3d64ec2252c547240909463a887490e71074e2a6873a83130624252825103a6313462a86cf0ea21d2487b920086ef0d2499c41d380a21d443a4875712ee0ddc36781d3068a1acc39c873709e619fc1c9839707d20de690d80d70092044a1bbc05129d90946583818923c2014462a8c6d0ea21d24900853b0e721b144c481d3931649e20c4c4a501e24784028865103a631ec62e8993132e4754a4c8c7f0cbe198c3b983e5041249e46398559031209446238c53083a204c9e586d918e9094663f8c5d18824cd440b88b3291a0f943b9939318e906262ac869318ba08241f28773082231fc61a8991132a1d443288b8b083a205c40c8813100222cc3f6837706be0de462581670db62bcc1d08f65279621ec12881890dee38ac35c86ee86f3038c3a886510eae0fa41a286df076e05840f5824d1eca0bfc0c582b3081a314a1bbcc5d0ee60f941048c7f1716107440a889d1026201c40c87c3102e1fec620948d028e0ddc1bc832f127243e462949398df6062c98187230362169c7c441d383a624de1f28c5483a712948f0805112f2074c49c8c6d0cbe261c109815b130a31543b885530ca2260449b897f131a260a4c0c7710aa625f44c0898d8db6316a49bd1e118da014449b8c54930b065ca82493983a625e48f0805107de31b432f893917ea313c53d8522927347846368c5500a21d44900853b0a7a263c49b821f044a16544bd86d311fd24de3a892792402267429d91ba83a725e48f08051171a197c4c28def0ee2154c328898d0822522c5bf8939126e059c36d927903a60cbc1a483a123de2e020e9c937127249e436486511d062e1c26e816d03a62e224c6c77104162e0ca4d854314e926163b88985189e31146318b8f02ce10ea4c2c7710416317ca458b7f16fa1b6c3f14979a3c2014463c898502b631b432f8661131a2fd44bc83e9068a1b241c9498d8eae25dc3a894ff0ee2154c3288c55187a260c4c6881d0db24f2c409497792ee53ec1f48ed0987b1d44028875724f20d1436486b309ba26769619200930b12948f0805118da197c4c2898798ce2fd24c2d1e118da197c0288985293e29eca5749858cc2197c3ab8985130e30f493c86bb1d1e29ec4ce4e8f87ea37ac35391109bd70ee41db817104c931e625291e100a22e3432f8c791bd6)) (q (ReplayFast.packedGroup 6 0x21066f68cfd295e36b41e7925b1c551fee08982e901862cf497487570ff60a9c1108c75203e39ca3fdc5f90eae0a6c1f791ef2a0d1e2e0748b81022618443a88d3909561e2c15882ab08ea0fbc11091890b6e13fc12c90f716f11e2ea0d85f90c8a151c8d884eb0a69186621e82470226021c30c844b08be535230cc0e90c2212aca0d86190c8a17e42db84748c331d443a48547282510f61238611010e1d443ab84b3098a24e47c486690b96174c2ea8c6705560efca6c8227046a0b948eb92ad08164d2c19791df1b760d6c01286190a7244042328f210ca24b443b7843d29321fec430443d8ede1944a86925b1082526a123cc4b010e0b343a88247087a1e2c456811325d22cf45c080c31a560ac491182af25f208e4171840b221244347d7910f0b3647ac30c9107131e3b9422988972882440a8f5c75701d247ac724901f07722de49aec02b06b547ae332918d18ea2de42258475095613e490292069a570efc04388ad0226030c0658c4b048e2e0459e878b087a1d443ab83ef23d63c849ae823905264d2c20591ef23be4b0c30c8d970a7234ac3b98da128b74934900535d82262e0406183ef1bcf47ac17648ad887a091c6258087098a119422c89391f1222b463382b10cd2186c6f34f21a6ba520c7904de78ea21d241788107021a54146f39246a6bb35449a38da08f17091c8c282470f164cce8a88671229d4b466a9929f862233028f7c6670cca03a4a8180731a7251ba8f5c2e32a363b7e1d282aa8f17131462588ad18ce19a430d8247055e488c1588f89087a021c3c58b2b05e2041c0868ede8f1722b412382af049a0ac488686710f15446e9a38d529dbf030c11b875f0eba1d5c72491a128fa337274dcd6b062233426d6ce9b19d534c68d28ec49773137c29c48ad989613147c4893908b210f4043875707de22b410f8237052653640b892ad269634c417848619a9e2106a8692a110e221b4459880710822ee46a58c8919be33a436c841710c11fee3bb8c97083a496c40b8e9b293247ac3fd814706e934c699594e729ed34ae3a887491bce1cda456cc4b098a091c043875f0ea21d743a4929e9083352c9de8867028e0dac5dc443d848e312c043875f0ea21d743a4823529aa0aac00e926500e221045c084750e921d7c3ae875124ca021c176843d1159210604384c523dd091e043846f0226030c123829710822eb6a7b82ec908336b4625846f08be34e4123829b04422e0459e8113010e1d443a48757175a31d400f88410e6e4984353835890831d5c043846f02262cf412382210536312c22f8d39175a36b42ef8840975b39241dc834d0db9210612680870226032c5958edf10822f5c6958c731ebe48045d685431a613b7e59592d1221136b6625846f0e92091c14b80870226030c5c085f90ebe1d743a88e87115a0bb269cc42d1f1234a607484aa915b088430d94f72a3619a41a08349231a2de2123c08708de044c5c08b3d08be11ac2fc87490ebe1d743a88e870bbe312c078826b0eae547ca5a821f046a0a8417183bb08162cac45682472236443c339898fa20e143c88248ad9656021c06580b50ea219940748267095607f421692070dba2de42718535266614ec27e813f065e22b45eb8d292906329c4c74bd79b5a35b2456cb2b17ae1dbc456898fa8b638ac4c792a497af3b7c67e94bf17ae54440a38d3926ba35c2a5ac0870e921d7c3ae87511d0e312ca5a91eea9071dc43b98d66a79f16b427b45158db214549d84ca78ee64f3a64bc3110412080c57448ad8622107440b881911661f0c64b8bd7115a329a64bd4830de21b6464b551f81ce01caa5ac2a7010e11bc0898b81167a117c2fc87490ebe1d743a88e870eae199407484ab00e610b4a5a946f077952d604394b507dd54760c58b86986b1d443ab84e11869546e3a8840929ed4a560209294aa3300dc94a55038ba610ac332844b28dd52d606182ed2a26088c36e52f9a96a4be2a6cc235020e0434a8154b5a96a53626d0ce9b293236849cc8bd2a80729e4a5f8b3b079a2d3253cca79280508ae01a91f10455545e0378c74aa2b0f7ca8455138ea20bb49cf94f69a531b6436d8d289b5b3b7c5eb948b1b595446188948b19ad5436108950c9a57359c5798d2a908352649c78840aa1f04843bf550d840a082c575550b9c924e82a83c29b2845541606180c901e209ac3af875d0eae087ca819505165639248d0947d0771541688291111f5e440c886805f0b3a13daa81c21f018603243af875d0eae0fbc149817123420ef4a3ed47d0db953de30d82caa9db47ac5dd54e7804a0d6aa71c77529ed53766b3820b16994ab60f192ac82e3039c0b88072a9b333f41eb94bfa97e2db2010c021003a004c12c91a100e5535611a82ab05620fa463a54cfa22240941b590d8a98733741574bd797ae2efaa5fcb4f06222c9aa4dd49b168552bea578b2ca96f4d1c76f8e9b293247ac3b9814721f152d61f283d9295f2ccc1888b16a3ff1dcc0da4bb9975e47fc5dc54a58ea21d243628736a9432d6ca4dc311163d52665b38b4b06222c8aa46c6c724e151ee724901ea8eb2cac8c193619c924d828c1d475230633f41f28912a8eb26e44fe83df123551be112859706a21b72500c9b913fa1aec5004b3d83c62cf2a2dcb4b177633ac6b58d3703fe051c9ae543f969607fc5dd539982d2) (q (ReplayFast.packedGroup 6 0x190411c89b1a94a49e2480c9b112013d7e7af8bbfa1f2354a5cecbbf061e2e7287cc30f1981335e66b830f1ae13d7e0e88acc94ff1d44a468641030a49e2376c77114a22a4ca8e8a9e8d9b1bb40e885fb16da1b348e18a7f154f0f7c17d49918ee2264253fc5fb0d9a07445538b6c91fb3874a8046cd83a21bb493186cc8eef0c4452746cd8eee1d5c36694fb03a217ec47385f90bbe2b6c47e86111ce6191468d8b6d0ea21d2456b86d90d8a522487c48fd83a217ec17d8b6d0dda2a7496885fb2362177c47e86d9150d23f610587510e921bc43f188b711fa2a3a366c1d10bf60bec3768a9d16da1ddc0438adb0bf646c42ef92d114fe1b347af82e9049a4c9e23982a6a5a3346c55e46cd84161d443a48a7f0db6264c3f188710d9a2a3a93ec3e5061e0f6458b5263a4c649f455f83df147d49f61eb83d91495498e67e8a9507ca28e28bfd17f1a252ef65de8313172529de3a88757068229dc20451ef9ade0c4c65a4a798db60f3465349858f6e4c9a376c087046a1ddc2e585df03a21d5c2fc85fb11ce2db417d8adb130a29e4a7d8aa707ca498c8f783450dda32b2931c4bb1aa11bb636c877104161d443ab92a1079e21c426688b30d661ad43764c85861e524ca4f4a79930a07442fd82fb16da2a9c1f283d322fe29e2553c5fb05f62b6c2ef8c84930b07442fd8b6d010e1ddc553875729f607442fd88e70bf2021c11a85cb130a47be2cb861b1ce60bb24c2c6c913092a9e2fd82fb15b608d42ef8473054e346c1268f5f154d2a865508a7f94fe2a9a8f5d1eb285e0f941e98aa0a3d72afc52583cb155145fe1898c928eef17ec3bb5107841a129a4d8c9fd061e26c2772c029019d244648d830f12211dde0e8877711ce117c2fc846f0b963b943088645220e19a268dcd1b1505441e3a887490eae153439c86cf0d8a13ac7398e85044a506ca8381f309553b96150808705da0744043877711ce17e415085cb0ea2186c8838ee4992f1dd43de938a91fb21d4366c6cd25491dde0e88b6d11fa0efc2ef80b505f645fc2ef8777150e1b640b48b3721f123f62fc82a1077e172c2ef81d104d60fa45b68c970c2219a447e82fb22ff321456d48fda362239c3a887490ca22b6c8bf950d150623f45bc86c70e7214ec9528871116602fc5508311154d325e5b688e7077e172c2ef80870ca2325c8bf51b18ee61dbc55e48fd91fa0c44477517f85f62b6c3fb8c85990a32b264bc75f0ea21d743a4875705da1cdc11186c716f2186c8bf47f785f6325c8d88abd14ae2a843fb8ac0a3ab0c3c64d4a7f862229fa54eca9d14f9470e9f783270626322287cca5f21f22af254eca9d06222a528dfc1ff028e4dc28d8ca8f0622522c52f5107a20e0bb28bec4bb15c732fc1878d50951f2a3c1888ae2a20f088c8e18b050b2d43e61018ca68eef2a045458a4f14fa1ddc21dc1470876075487c4c9795022a2c53f8c970db6329a59bc3110ede295c54a8b370de143de5458a4f14fe34bc53e4ad7995a2a1e56b8a8695b743dc56d4d5f89761f52656ccad06260c3c6af4c858ee2082c8df86d90202321287bd0f719970c9c8d84cad995a0c9c6654adba20e2b6a56bcab906222b5a591cb4b061e2c8a667cccf061e35a2593cb4f061e2c9a87bcd67061e33325b6cb6d21ee35b41878cd2a1ef45f49314b6da1ee2b82524cb6d164e0c4c52542fb94920bec51f8311146d473e55e898314bd46c61898caea2ab0844a684a49969a29241878b24a20f2a241888abaa1ef45f455f4f219c3a34e4067817319613b961f787490ebe1d743a88e870eae088c30d80a529ee165c1a7951b03d6541a74dcd3929a9393622580729b5b1d5ca3d83b926ba49e26d0c3ef0eae53dc8d0834f2695359611087570096057c012802b003e49e480f8c749a73004ca0c41d1811a0742695c1cd09fa071a68ec151038d33d62fb863f0d1531ce3b38d6a98cf08d4a40432b80ca0caa627c543268130d617f82b305d52f5e2da864497ab1b1c1a28390977308d4179498f8ebe1d74a7b867924f9218614c83ef23420ef2420c77708391e2ea868aeb16a21aec2a186ed0e824db233cc0ad29ed14569ab8812894f1dcc20e4247885634e20e8c2470c22189404382cd0ebe1d443ae875703a2198c320863f239e19fc0898b8101961c64174920b08160aac126822105620efc08980b51702198c078826b0ea21d249438475085213fc27c84e90a6e3a0c8c483a5189e52f402b81fd0a2a129c33c8aef1a9e2bcc68f44a79ad236ac6a38bd5094e1db496c45158ea214dc28a867915de1e2c5798d650ff7150c5d9478b9a3a39345d44679a2ae41cca778fc48c332ecc29f8d4c8a2b354c8ea8bcc894f4dd46d5443da6ea366a0e8c2470c22021c21e811305d24cb4334826703fa10f45c08751048e044c04382e90186032c05a8b3d25d2184430c878b0856112c25387fb05620aac1df8221231200b40e88645186a2de20e8c5b70b6a190c5dc854f0cf2210433b8515027e050496881d11b5a3a6c35d915e83a319dca4d9157229245549de81d08a2b133427685149083210409f814125a221846d68e9b0d76454a430c861115b41bc870836922a5218664088710f6a33f4a57817f277a0754a5b8e2a9083133427688408cf32f5ca4186791b42359a33cd45b18e5145633c8677186633f4a57851519e9) (ReplayFast.packedGroup 6 0x7445b68adb05f654345508771191e238433b917d1595172e04380f705d6088c179861103a209ac32885df0b9616bc5b688e715b60beca8687710b2e2a841e986db02ce02fc45b88b1117221d43db87ff10364a849ca817f256a04040a0832f0fee2a0c5a88b37239d2d4636383969543415c5504b2996520c3c5a84cc9861e334438b8cc8996b2eb455d8ad115be2a9455882090ab21b6c9e58813094d23ee47d89ad061e27e2646c36123961ec44464c7385560abc11a83ee98bf33ac1878c8c975b1dcc6394b4981ba036c6624ab99a220c3c64c4a75808a033a52dc0a505d906e60a381b891ef051c7238d5c81ef23dc07b8d4f136b0c3c65e498585620eac15548f781ee074456448e182ce233405f824d116e261415547178d761d9c10683d9118238fc9c9443b87be1dcc21d46ed846a0fa4633825b0b2e1b361a288e0841f08240ff8a5683b322c4a0f41c1a3de0c3c66a417d8c22191207bc08702fa19843668663038226dc07b92230dda02d47af80cd018a083c439864f03b201d4158823505d208e462387570cbe51d4171875110c621c4459886d11e21c5c47b8dac8e2f1dc42a986511aaa26d468786db283d083e10792a08ddb1b34043817d0cc607044db80f72446083c330865f0cd63d7c3b880b503a20b342b388730c9e076403a82b1055e08d411b823905c63b94500820f0ee2159c43888b3042a1d4469c80cf04d200a40518cb10b2e102c1d786ed149e1c5c1ef8aeb0f7e2cfa527cb5107be33c2500d27d11e10766107810303b2037406d8cab07ca2c824dbc4b7196e0c3c6a449b599b2525466f4717973e26dc4da865919bd03de04380f7077e07047af87510e2e0ba411a82e310c6311c10787710ace21b443888b30aa6194447889831aaa1aec9c98d4a930733c466f93cb0db2339a47bd1a113de28044334717816a3d7c0be866303820efc10787710ace21cc32781d900ea021c07b86cd149e02d433183bf041e1dc42b388730c9e076403a82ab044221b432f920b0aa619441f494d5231a545c0368a7f11e21c5c68784150db6323c43d8b510df22d2238bc75f0ea21d740cc8537038607ea07bc1c102fa3d7c0e8808701ee08d41f78239046e08d410f83bf041e1dc42b38879103621c445982150cc2197c0678ee5005232c42cb83a7220e1bb67158a7510ce2cb435d8b5081ef02d47af817d0cc607041df820f0ee2159c439864f03b201d4436883d0d9a021c32882ab049a1bb438b804f01ee19fc320847511e2110447b934919ca4b8ca7a8d5a81ef198c05a820f0ee2159c439864f03b2194407b875124e252943658eae81ef03dc10787710ace21b43f688f11e8e23de3b88b93196a53d464448f1841e496a38bc1d1042a1b3405a8f5f02fa198c0e083bf041e1dc42b388730c9e076403a82ab0dda0fbc1d58cb1019d1bb605a8f5f02fa198c0e083bf041e1dc42b388730c9e076403a8e9a83b3083c08181d901ba036c59041c182fa3d7c36681d1010e1d5c0e092230e2e12cc3458cf505ce0ba432082b105524d0402286ed018a51ec47992788ddb2ad410886610cbe02d43a88215019e32c401480a3075e165c20588e124c63594376902521b20d9c82d48e18d920e42430c59708e233d238bc1d1010e1b347af81c10e2e0334062886124c62eb2430c23526960ac447088f100ea0f9452d47178d9a0704911817d0cc63d7c0e880870ca21c5c9318de70c823b94154824d13051c5e69c82152a1a488c3318771016a08d4a6a934100ea011453b80cf005232c453f81610e2e2a0452b8ab7147e2ae4555841701c6062c0bd47178e2e0f94518938f25da28f238bd38d149a522c51841c183a205f462f86cd010e12cc32f8ab50d161904174862519ea19847af87571e42033406281c1149e021438b88e111be218238bc29900ea0fbc1df92e702c205a41de822511ee21820e0c211077e129c40b88b31002204c900841109661dc42a9865107d22a8c36d81c110f61bbc03a871728d629320e0c0cd05d21d7c3ae94d50556008c038806d049a070423a84ff25ae0e5a790cab504220efc3b880b5042a3c842539201102e206440a938f0f6a22cc3e1889d152e523c8df8a629e4334e41f48f2129a93b9611b8ee521f1379e8aa877124b62b0452b94f51529317e1df81d1175b2eb49a38a3e975b4f1455a486187de218401683510b2d296e9c888f6949f0fbc04380c502fa198c330865f0d9a07441559189075609640778a4f0cfe18fc52d842b085211d252dc221018a03343af875d005a07042cb819318bd293e0628a4f032e2eb2527c0c51bcd260ea868771156a159c43c881b10da1fb44c18a4f14b6038c7a3c2ff05660bb2790c0451e413a6e04386cd03a23a6a547ca8f1581309e3a8874905d21cda0ecc7710ace4e3443981d9184d05f67af86cd03a2021c17d820b25a247540be91c307be45f492d8f4682fb488c17d820b11ce1d7c3ae8757046a0ac4154934100ea0114a8580c5014602848be8215254207ec4388161075e1ed40be8141071d4dc6308935d8c86165a9a5d2230eae08d4a85934185620aa40348c74a5a3074417d820b23aa45f49688f46a65b4e4c6564f479e8e3542968c3bf24b547560e88d3ea2ff051c1058771270e05a4656443b864e0c3c21d8b9aa0af45fc19391d4991f1dc482b8c8ea1f3)))) (q (q (ReplayFast.packedGroup 6 0x2ca421d8b4515d62cb458e8919122e037425b85430d7648443df8f4d107e21c4436886f11661fb441e889d09461c9437a85cb078e1e2c30285c50b361f343f5878f05fe095e03282568b97219c5a3443ba4fa0c3c8838ae91642206425b88751e9908060e881b30cc602fc15c81b90ee2080421d85cb176a2e7c4bf83df0d7621c44599393176d172e0d98663017e074415c81b90402172c376c3df19c5172e0e881b30cc602fc15c81b92a1a080421d877129ea338a28ac3ef0a46336221dc7712a1a293c6788d5b178212dc0a3938702d23582100c9b7140106e6a868cfd164e2e7466b81b91ab229c4a3641b98a861dac0a383d7037203fc10042b9a4c605860b08abb15ba291c5d68a9b14ba4e6456a4161a4c654340b08a5715822afca848a9482c31de420e881910ea2b3456786d114b102fe21d80bf164610ec05f86cd0366198c7af808703a203dc28a87571a9e081c5a4841107ca0c3c5cc8ca3198a062c37d85591182206440981df02ce32641f49356817f021c0e880f703663d7c21d851506be198c33582cd0ee2543405f8b2902c20c3c5a28aeb167e246448b84b7260d0586574890d121e2c6c59085430cb212dc2b240bfaa1a3d7c3b88553010e074407b81b30876145411a835f0cc619ac16686510b961bb415c80bf07a605843f78c67136e09343fb92a1175e21b44f893ca8fef036c368886d0fda30d23f7c5fb036505865d387ef0da102fe04382cd036619ac1af950d057208d433186610cbe03dc3288757017e0fa4a7d85fb18ce26dc158824d00ea4e340b086df0fee252443047f781b61dc4368886d0fda0bfc15982ef0c4a313c69940bf882e1dc42a980bf175e2e9c5da86fb0db648e44bf40bf8ee21b44438886d11661fbc4c980bf1a6a177c25b8c8e8fdf27444e686591a150ae65c989a113460ae465046ed8cc6356c69d8bc101ba12dc209818b02f635822e5c3e5061e1bb4a4585cb172d1bb666385cb896e527a28ac2350cc6198432f87510b960bcc175867d0c7e088c9a083bf0a2a2eb447d8ab90b2e1b6c1bb83490812061c59186cd082a1d44328820702ce26d46578d631aae2df42aa8e5e8d9b35ac1878cd08a2b08d43b8950d136e14549c7856510f2206c8838b428a2b323c28a8d0f061e522c5c845159a2e0c3c64f443b9ebe06cc33181d10ca21d5c376843b1576291c5448adf14ba2ac45688d7307ca32d40c586fb0ab2038c46083e90a2910ee3768f5f010e0d7c0d9866303a21d5c3b8950d0d9a28fc5188a37147a293452180e30df6062c2a185530876522a366c7710cd60b341358acf0d9a295c540832d156e2aac3688543082e1fbc071818b0df621b48d387f526da201c4c9816309024eda366c3e50d991bb67af8087046a06cc07b81d105e619f42e591eb0dda2aec55287f7148d1bb655a8acf0d9b522c52c45cb87d229da21dd2a5077e47ac9ab886c836703dc0d9843b0ea21d242a687390a06073a21dc1d1010e06cc17d91d50b96470c56d8b6d01ee10ec0e092f90d761dc410386cd039e050437646cd83a2021c0d982fb23aa172c8e18adb16da03dc21d81c125f2081c29d8b8e8b97074404381b301ee2db417d91d515b610ec2e5823505d650dc5dc8611059602a400e817d010e03dc5dc94730b5e535423893f28b97021c0d980f7046a0bac1118bb903a20bec5b691d5040e239c3a88197160a53fc2048e731542500c1978167191e4ad4080937688771dc41038327097647bc9508871116610ec8e183df0d764cb221dc20709764a844368313064e1dc42a987510ca208d45dc86251abe177c6478aa129fe32849e586d919590e560ad81ce85ef15fc0be42b98cb21b420d9c2f7010e03dc2e581d111ce0e5436682fb057228ec5b691c3177a0f7c56d948322fa3e620c0c2070a7e0634493887110de1ed4907818101f606ca15cca3b03a20bec5b682f7010e03dc2e588e7072a1b348e183df0ee60c3c5cd82b901f610ea51dc1d105f60bdc04380f70b96239c1ca86cd23860c9c5de8b6d07be2b6c25d917e872b074417d82f716da172c1ca91c3149207045438a3b17792a1e3b383df061e2e6c9cc8cac94930bec5b691c307be081c193876f23de2ef435d81470ddb391c656439583a22db407b80871e9e07041ca8d508da31d9c8f3439587d229dc10388e70eae0f941878b9b194a23044098807276e0e54197814107722b5c0b0855701e90bde0e888e70b9603dc04382f70d9a1b4452f81d116da0bec8d89263153a2af49cc8a868d9b1d5c11a83e905e653ec30886430dda1b3473942f783a20bec5b685cb151e0bdc54e8d1b14be28eea8a8ada85ef07441078b6d23620fa453b86d1157a297c5458ab307ca23049c182f68eef1ddc52b42f783161bec20986510eae4edc981832f05ee0ee456b81610aae1b6490946d183a2346a1cac75707d253ec11a93b726060cbc15983b7072a0bbc12d86d10d9218442cb49938ffe201c9cb82f52605238661e93028fef059c1e992e715e601d41268c728b97021c2e582351656074456d81d105f623843fb80870b9608d40e88aa1238645f4a2248e183a22db23fbc1d115b6074404385cb046a28ec3fb877105f654345508a9d21ee1b6c0b394451326205c8e78677166d1fde04385cb046a074467e8a4915c22b745548c9714c1172e2e59341077e) (ReplayFast.packedGroup 6 0x30444b48965180e303c606841703161dd4071883f234e05ec0b1816525e9263e087898f068e4ee4232805493a7061495681d10eae239a4e8c5a100be08c24e6c37f077926e62d994f292e71d443a494de92d7074444f4961983a12d460b4949842208145b94935813e3d62430d2eb1d6914169448f3e871b044c0c2c757010e25243a89271018613245c0864113422cf40e88185291a21841dd868b0bbe1d2439d85050cc6197c90580cb059a19ac22f89b9043e0e3453f88c9126a25847c28fb91f624a547d9496184ee42ac8509519214924d64b9893512d625841018a7893732cf4a8f80c31702268406482cd06be03c41769513044600b446489b91f363e3c7dc8fb104da16949e349b99372268c82e90672a32417a4dcc05d00be428a4dbc2f5123125263678948936b41347d08f8a9293252479446cd8ea21d2436649838baa19a24a4c6cf16fe260c4a485d50c2248224d9c12328a526c62d490949293252436787510e92316a4d1c281045525265bf864303a22524367898316fd25262ea85fd129126861c4837f2a360bb24c9cafd18420f9460549838fda1d443a48739184e1cdc06180c903a213f41cc839707e608941a191a1068a1b749dc93710ba601ca4bfc399074a0e5a4a4c5d525e1246e2ea8264923309f48b6491789fa1ce200bc0171d51244644d890f8d2a1b02486c83508fd24061818bec91ef359c1868cae91e74804478cc2506222fba473c3bd07e521863af87510eba1d5c94191c0900b19949038d28846300d48f882308fef01048fe47ef8b4a42023dfc05f00ba42f228ac5150f7d1fb67c484c5048d1fae10f823b005906f60e3815103791efea86943e804f08241f286d9194d006600c802701a91e3e0c6853f15a51e2e4f6891b13f652144fc47778b5a4f1a3a0c3cd07ca2ce21cfc6db073d1bd636786cd8e7213f41cc4679a906344ca6e8d67256a201495245cb87d253ec5b24523a4f630c49304515aa1a08241018af0882702d417543fb9e9a478c981432b8b920caa17fc5b5048907565df8acc83231dc40c841c18ee2474c43341b995362a7c528948b152906ce3af875d0c360b2c33c80a903f506061d081d507f503de0e0832723dd03d63bb8a5e817f06e40c082ff1a9e0bfc0dc8087036603d432086250cc626dc05f8bbf1aaa338c1ef8207254221bc44e887111661dc4a4740bf810e06e40d98663017e03d433e89b705fe081c31f86610cbe03dc3ab823505d608047af92a1191e21c43da841329ee007401494d50b2e01d428a83e9068a1b7c97b838e8a2b323c68744138ea22c14a7f89d324f10bfe0dc89b5037206cc3318c85177d06e60e88a4103a22ad40e881b3010e06e407a864124c62b343b982090c4a2b3c54b88c10d761f8c40a8741287906e604381b301ea18fc32080bf0cc6198432f80f703a208d41758201159a2b241f286350ea22b3c4798597160a19e4900853b0a7a14dc56340f5817e311c0e880f5148206065a1830f163d03d60d992d3010e03dc5dc8181177e06e462f86cd036603d43318651136a34dc4f989f71aae104c04e8d5c837306040d98663136e021c07b8bb903022efc3b88553040e03d432892a110da06e417f83df13050bfe0c08bbf0372081c950887111660bfc6aa86bb0877219c6a542ff810e03dc5dc80f503022efc0dc8207254221b43b885530ca2260a0dcc3e511e1060604380f7177206cc0e892d3156a498c9a38ac881eb021c05f80f717724cfc0d986630cc2197c0e88751032e218c20481b90c6a1ac41228ef101ea06045948b271222172c17f9251168506065269263147e29145238a4b14721aec9fb40f583664b4c07a8bbf030214546a783df040e021c07b8bb9267e4a84a2288711166355468786bb0876219c4f7451583020f7c04380f7036602fc0dc8bb9032e1d442048245267e0744187851524a20bfca4f88fa8a2b021c07b8bb9267e53344d9843a8303021c07b80bf05e608dc0d981b90ea2218c15e8bb9267e198432f87570a2903d63f581b2817f021c07b80bf0366074407a8a41122219043df40f58366021c05f86410bf61a2c25980f71772198c3f68181177e148c07a8bb3061e32145cc40f587be051c37a878b1a6e355c2ac80f502d235723c5c14707be081c3a887490ee2408407d873b0a76299237ac30f293e32f2291cc5f0a4649f46714523a68e338a0c0c7ed0366021c05f86410bf61a2c25980f7267e1d443a483f703721cec29d85230dea529493c878b07be051c3c789f913b61dc40c0478f87be47fa37ac08701ee06cc05f864103724cfc330865f03a224043c74523810e03dc0d9864105e20af4179823703722ee499f86610cbe1d5c67e851598be1bd417f843b28ea1454291830f190d1fb60d98087017e19043f5c5fb0d1612cc0e88acd156a527c56447bf83724cfc4d8478fa94a165a3c5c949061e24ea37ac99f061e26e22e5cb17061e2cb221dc1b30cc2197c07b80870eae0bcc17882ff046e08e415e936085ff06cc330865f01ee021c17982f1046e08e415e8da10b2d0ae659a8fed01f63ed2100c223043e0baa0dcc2390c7e0bca04ec3df0db205a404e40bf83a202fc15c81b91646074405f82b90372333c5d68c5f0d9a332435d820707be23dc5dd41b9810e07440d98663017e0ae4166826b0ca254340dc87710402)) (q (ReplayFast.packedGroup 6 0x3aaa59bc70929d12cbe5fe811293d7167c27b492193d6279c016491f9242247c01646a18d421bdc5ae46a187b20f94597412b82561a8259ac7570f160eea594c615091d2c9e1888d20964b3f540fd49178b22160c326430da69e02da0b6c16d181632a41868d5082db05b448b8c1e9647089c35690f306ce40e2590c5a50b3e16a48bc49b18b3e26c258dc5af16021912582ce9d01752c062c2857d0bf92bfe2c885830c892be63b981691b5e3a8a57ac41b15e3312462a83cd18dd2bae104820d148d0e36172838c95d3086c04a877e95c30f145504ad581f6260a569d3511179243648686bc95a33db4948890e8fbf1db41ec88c1102e52ec40a47298ed61ca22b4c69509b50f1e2db940683b302540ec856b0ad21f7c15b41d9845e07643e8856f235a0ada0ecce19045d06061e383310db61bec0ec87ff100e060255fc543040a4db255ec213019607320d0c205256d055e0ab9252833b06840ce4a4f808a293a55cc5570aa63602559c72525f6129a555c7070b2e120c29b4aa983461c3c2044a9d83c6071a533c42d0b6a299a0cec19d00592a2e97e841c951312a4255875126a92a1e0d192e08e0f1c1c38585969503198c2564a7ba53e365a53bc0e9095d13562d484d494e302bc2474a6f8c2618542984a678c2a165a532c5850c91297e1b88dd8906f211441b4a5d859a034a52bc3ab02e515562ac85570aa6367226ac43910a61a542aa855709a9293e053802c9493028405384ac909701f43cd884a948b04cc01642718b5a09c402e8a148d431a8419e4a4385ca48da51ec5ad1d3128ee018807c946f014c2de91a294634ae42bd92cc823f084480a411d823e04740908c2a940318e48e449fd81623cb24fdd18104d11ab6356837306d24072356d00f06d6414a354c6ad0d521d8a4fcc4c1108f211c41149f78d4a1a8c3b149f38c821a2a4f8c235073127be31d935c8a4b08d415845138cb6105c2aa88171032204c42d8f6510f6149428949ed8cc6131c3bd821325950c9e1938bf114de0c3c60845d78bae1d8a4edd1c315390c9e4ed83270622299a4edcbe9062629aa4e9c26d04fe42a20abc1e503da032c8808d1d02ae4ee24e6c54d0e7926863a887450d1126762f785f52419264e3a887450d19263e29d85628bef17c42fb920c8137026c782498380be19c42cd828f26b525ce0589437273e00b23bac7750ed635ba4b5cda31b5215045e94969857a49a230dc61b13051fbe31287ee92cb1dc45d6420f840e083a478c76f290520fe1c093d88dbf1b8436f47ed87a64ad21bbc70f06ed1b3632d92e28cf700d457c46798e0e29ea2eac709160915962ed8f968a3f155428f41d18ab2511a0dec733073105b6191831117d505964c9816512ca354a0b2c3e307ce2d0a0b1c6cf0ea21d2439b86cf010e1b3417281d11a2a087c3a8864102c605b4321808908e23c9451a840b0cf617543f681bd0eae0eec3a887490e7214eca79856516f213f41c9832f0a2a23c441f920102ca35b433c8b4c8acb25a489090a704f215924b4c2412586480441f46cd82da1b324b2c3e116b92586085868a830b01241c6416d83a2058c0c2878b0ea21d5c043864124e225cc17682f302da02940f589a091e711cc345456198ca31ac25a8c6c830b06143a887490ac123c647888f302ca304248dc5af0c91245e1848cbe8f1701a448d42478b5a50aa0c2c6cf0baa058c2388185146a11cc1df81d10ea21d243ab83f3077a08941bd83450e7214ec12380870c862de43c5883f209223de90092c28f1723cc60545d582c6020c0e8891a871b16e406b424192c2307a0c2c1d102c604140848083123634543a8874907e61b3c0c283a7122e0e5a0c2c75707e650c4367875f0ea21d743a481fb19620ef409c8739037e26720b1c163030a05ee264811282c71d443a481630ac105b64e683f282cb1dd46a58d0f254a05b443841638ea21d240b1853b2825058e0e8896b02c6175410f8185022613141c68241255a19ec8eb84b302ca189432887ed037a145441f878b02f6354241fc8f706120c8c66641bd842606f40e6417b861a05ec2f28cb28f170c24191877919a6326c82c8b2482cb074433d86250ca205943c58323268e289a1c6c5d5030a044c26292ad0c2207443ab837b07191e2e4fe878b0bca27ea2eac1d112d6190ca79861102c6061408984c5130626d20b1c7490ea2058c2b0c6cf0e6d05963ab85d482c707444b58163048215840c292ad0cf61b3c0b2467b8eae230c46485d58dbe0eec2ea925e82cb1d443a4896b0e7214ec0b182e5030a475c2058113098a12cc95686110ac2087c0e8875f0eba1d5c3f6866924ca0eec0b285658aca23cc33d8be916e630446038c0f181a10540b387750316038c8d3456182c606140e8897306f6184408992ad098a15822b2caff268e2bea2b0c757071b0fcc4c183bc82c725ac0c282f30d9e058c1c681d1030a1d5c9568611098a260c1dd88c30aca1d443a483990e72050429d867b107e1584478c8f1181d20fe5808afb06222bd233dcbff17ce0c446014565830a4cf20bdc7750cf615920b1c96b030a058c1794165842606f20b1c611030a25ac1758113098a260c2598201255a475c3a8874913a60dfc1be87391eee440429d87ed131e19a42e08983077e0744328875703fa0fcca1882cb012223cc5f48afb16e6) (q (ReplayFast.packedGroup 6 0x14ec2a6928112a1157e8c783bc893310a421787710416525c0bf86b50f6a1434438898e88f312cc25d84b70cae254a0ebc1d708f22724517893107be25642c985810da610a421789210ee6082420e850b1032050443a850d0a764a045154479935211e40eb91830e4a24b44958699283e22dc43a88b10ece105c215842d0aa65424482849912521be429e887b0abe194432d84b312451c96490872503ae11e48c187ad0f1e255a3d6d335102e22cc3b686bb27262812392c1d708f2460c2c985810da624843b687248f1f12645118a290a7a480223cc1d7122624840eb8cfd11b224441f289c529161e3c49f887110ea12643da885b1166270c37c853d1382154c3b3841f0db205a4433945727623a8c43f93950d721adc23c478fa50214f4a4589c3093224fa392c02b0852006c21781a7036a057c4c646998b2616042c785890db224921edc3db07ce33f232bcba71295149e1f1948a8933152462d41d7941e285c0eb85430ed60814952886f113a483c43688070e4a00a42c7842d085e12644d48a09150e277c16592b327864ecc05a862505e2262a251c0db11f112660d38429085e145c24c81411bdd12662a1876b040a4a94437920f0f1d076e01580230052006c48f41d78056008c014801b123e284c1058a170ed61c942a98429085610b421781d70f661ed442c887121264a94259853b0a1a056c65f8c83150e2a244a2894b279612649df894c83af285c392835f085210bc66284a302b6143429d854903ae1b6450241d791b61dac10592a510e222cc37786b90d6e1bc442d841f03ae076c9ca817f08f24ec450244798066170c09191cb0f52001c42687cf09b2195c76b93be83b705a450241d78ed6082c952887111661bc4377886d10be216c43a855303ae1a6423c818303b605a4293469984161dac952886d0aa605fca2b81db0a4f20ac50e41d7a762287437c852703ae21fa23cc0330d6e21c442d8875083e10a4216812323961ea43d68007109a20942b484d91d561be49df887f00be3b5c78b84790efd128e105876b083e10a4215842f11ae32fc4a68169272a05fc03a81410066143429d92a510e221b442d88b3107a4efc9d886990dde1bc42e2805f02461ae48e585df0f5211d4003884d0f9e1dfc25988a90ad211ec06f865709451a6634c86b70ddd25660b48a1e8e4b285c39284fb0d6a10b42178abf0a622564490950d250221bc43c889d103632c4460899f07ca24a255fc6b50de632d49b48959157d33161f28920997f1b644a64cb58ea21bcc3b58553085610b40c381ed096232d42a1890512ae24ec4a6894b0416105c0b486d9195932d637986b5157d32b632d8e5e8e4b1ad427d8c5b195a1c9494089208e4b316c3b5886f10f2227440d872504162484a608cb1933e288a392cc5b12521be43924cad8a7a282255fcabf26da082c48249238952248a513c9ad0622289a4cfc6f90eda1c92488c417133d095e8d28256906b12547b688351db522564888894994b065c2024ca3842e00ec04b930891d723ac4cf49bf8ed62e32475c0db01c623ac51289be83b300ec0ec4b878ed62e1a5a3c341076e0ed43a78b469943169445e4c9f8b5213da64dc5192821095e2e48256991f1d3c39b4a25885610b45124c5f8a8e323a490c02b004600a400d8920974f10ac2168c5e944b13146944959990628944ac4b9f974e2e7a64cc1a70a9d325e1058b8e944b28ac29f8a24991f10b42178702990b12dc1fd4c83990615042a18a209907254429e894e98e7056c2864c6786820e42632c1eb03c6072a62fc6630951316e0cc9368987b40ac8188519205d30c60c98151039530766188c1c986b10e4881485390a6136a5f8c7310e5a1d8a423c847097d29b65f88ca906162ad24aec95d14d930c65ba948b184530ae1a083f497fb131c3454bed8a86081495349d393a651a45f64b23964609b45fe4b239fca0a0c7ed452f8a5e1432356c6ad16452fe630886130ec52f960b383d327292576605830f17d523964b388e5061e25725f0cc7b29a52f761ef8bf8866715ec1994b6fa64a084c0fd8115018246825a6c76b0a862382191cbe117ba2dbca458be486430c8c1908aca864b2ad41928c0a967715f46e543c596762d341e583c519d9121e0758486969b2ccc1e08b4c984f46149994b3b99b62cec1eb8d1295c72b8c565449d8d7e4c4c24e4c2587120a7c9e94ae195c20bea608cdbd089d221e168803d01fe221a601cc03208e09e483f4c03850609b485d4bfd84f23f82192c3251aa12fc61908309150500062cf800097df00f42cf85c723892fb64e9904304f241925dfc68b010e19343bd868e93a70a0c4e94bbd82a2033a52dca5b05e52ede17186d6960b167c07f8b04976b1d1c3ab868e90c319041764487890e12b218cc2470d7a0c64430456b807a025405c879d0f4a46b441482b70ad610e2240c7f509012ebe0b48c83277d2eb60748663098e12b21e8c3d119b12c8e591908295ab00c456a4ba786d20dcc80d4b9fa06e0d9c8754b9d8a823dc25cdc28928f12e6617a8e8c972f0bd41f84b939c4e37d25c8c33121b12dfe05a81b696fb12cc96f4b65a62e0d725a9c57f0c892d2610981ca8e3b017c13b85c900fa1c749bf4a45808e29123e3c41502ce1f1a070cb5901c22d4a5a3c1eb08112d1637083bb077a0d141fa4b3fa69a) (ReplayFast.packedGroup 6 0x269c18189d8836f088c10f8187134e0ad416e904e803306dc1128223080a065c0c382cd003106de3778186836350a433d41a387822e420c3c201030e266c4f381a30b2a160c2c8858b036e242c1f4897d13320efc3b6821f041206c446041b7830e16542c181b712f508060c3890913ce26641f28200830f279c0d18187244617ec3284201934e08841119198830f16542c181870402271c0dbc1b70da6269c11082230615080610082430196069c3b68187077e087c11182ed0c4a0c940db820d0df61c8c463881b04062302106c20d040106de0db89a7043e08841118326864b269c18788e88487061c1df8243137606dc10f822305da269c1108325064f0da482782f520890c967d68815113a1db431283270e45090e0c3893d134e16542c1822104461b4c1928954830f0efc1f48186841b269c34c80cb061e23b20c3c21f030e275c4978a2d04121dcc25381b18b12205a0c3c21f04460bb431282010eda061c10188c1102e2054106889d03621c8a106c225043e088c37986fb080e24544e5858913c506c610081870362080e106820911be032c48141b1844a087c35a8397030e06c40ad89408363230440b87b5044a087c35a83970282056c1218902830f1db410f822305da189410080b5044a080c7d68819102a1f0c44e83270e461ad41cb81410362061c0c5840513b90c9e11282230de61bec20389dc864b1aec185d0b905ea43520dbc9a7044a088411190c105ea426a0d1c9a71da2068c4d381b712ce251c1858201019623ba0dbc1a3134e0c244728201019624ca0d1c1a3134e06dc0c5878e836f068c35b87990826231419289f5064e06da192c9a7043e088c3b6820306120804176896312e202d431293a8836f087c11189d913ea1bec3b581b725560c92209c7c30d6e1e6410f82230f5a27d420981b68f5b1f0c3cc89a7061208045bf89708ca3087c11186508f1f276418489628d6f1adc4d341a3934e068c35bc9ff061225d20d1c9a70f1e1adc12781a312b51e3e3c789a7139e0c244af46b78f321eb40d1c225044610140cb81a312ce25bc499876d04061ada3d6c225044610140cb89a70f5a0c244a347ad8442088c1128405032e068c3d6854f21651eb60d18541140d1e6676889a68f1f08941108223080e10143a793a28e4f1b3c39e4725843e088423894da8ddf087c11186b90da33f74168904e8d730b3c16d8fe68d6f087c11182ed05d6189405a8b9c864f1f14193469da2b641cc1b490e48d3308941118ca48caf1fb49d793b68ca32bfc176461f86d64142193c2050a8621e41d041a383460c9a2f6c225044649ea2c9c2050da1163e00d8f8d018e4c920abc01b02ad162636d81670f6a2004459817f0fda1bbc0a093aa8b03364c6bd84b51b2d156620484050c3e1b5a28dc0e92801134602f85c904ee2472267c2d31239128e33f868513ed12662e385a104e617b2206cffb229a06bc8164327844a088c387840c864b150c3934321864a0c8419344798b5e1912221c08d0a4910be2d48438885b017c4f5442b842634aa214c7811269107e11a82a687431dac95241dd8d721adc91341db8e9e1ce20ebc1630d1905169e1926f2501050e2ac8cac8037006c50940dd8b3a1cfa06cc20b270d00ae2cf8f6f0b8a49b200dc01b140900a62a6850c804708441ec81c0803700ac01180290036247c32881d718be10a421781690cae1b3c20f894f03fe03643d9886d01ba14340a0849881bb317c29d8563144103660eb8c5f0ca2107c4a781ff0cae05a42ab87ff10b203644d584170f1a061c0c589e1289649844ea832f07a60e8206cd3bf2762075c62f841f11ba19444a7816903b61b642ab871308520774510877101b2424c43888750f6a10ac50c84a101ba21fc47c869d198a13449de814102860512215ca25094626aa06cc0d9085610b4259849b0956286220fc41f11f6107c0eb86570d9e05a432886d912421dcc1048951031a289450d84110aae164c2c0858f0b1226b465686f3144e0c0c93894d6883f075c32b86cf02d219440ed86d90e2610a4215842f0ee2082c20f80f1144a11e42688cc5030605fc0a0850d0a76158c438885b11664ec49df86ef0de2133c02f85df0b3a1a6423a86c1096622ac3cc828f0885134603a808d11924e5223cc20b0ee205a42ab87b30f6a216443893b1277e158c84989270a3613444a5849b0f75107e32b865103b6075c105877102d2107c0a08479198a4e1a23cc72508f2238a392c20b0ee205a449388710f6a1266662817e883f082c3b886cf02d2155c214842f0a1a14ec2b1887110b64efc392841f093212cc215842d01b2126c2558a028e4b21c4400886d11c61344392878d01b624ea392c187031e2514930944b065e1fb44a144d1882e24ea20fc20b08521b3c217850d0a76158c438885b27621344267877102d2107c24ccb8d0822248220fc20b08521b3c217850d0a76158c438885b277e1c4c39288d5198a0516030820b02d21b6420f8499038226440a2859d0d324fa436047258416158c438885b277e018438980dd198a07044c886998b3a20bc454465782d219440ed81d718be244449f89c3138a1dc44758b8c8ca3076c0eb89bd0a9a10a421786cf18e5076e0ed816907be1b640eb89210ee64e64104877307be10a4217841d0a16205c40c8141116621d437786b50a1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24a477a451f9cd2146473842878ab6038c1438d888827038c5ac894d1b2a36046c98d4f0db2104a143c51f050e13b429f85191eae0da475e453f9ed60da4761451f9cd21464738943509da0a1a289c6b512a23632071c0e3125a156c11482610a26250c30c816903f207a43bc83d729ca4d1c25984b7210e4bbc52c451381c624fc29d94148453509457640e38ab6038c114862902320f9429f450b87ae0462192c6a11aa61bb45a140e38452156c071853e845314ec3a9874b03d207c439c85030395038e29d81e903e2502c4a982290ee2008c2ad855d064a038c9ff86290232250436c81690416104c40e8d8f1afa144c4a343258eba1d2c62a8b0d16fa527a071c7130ee2069c2ad855d01c635fc6ba8b570a8a353467b86d902d2082c4328869132e4d1c192850b234a1e6c65384b700663b14490807c81c72554a63820b082e1dc42ae89570f3e1b640b483031a922ad4071865b0a3e3de23cfc79f268e352a4abc9570606352a4abc20b0ee213243ae81f90e9607a434781170bbe53824aac77103f207a42ae8cb919522c7c65b9347299612cc25b8075022e2a0a4a9c2290ee2156c2ae8c1b182e306457e86d902d2082c605881d0a262faa4a7cacf0a7a2b1a4a3ccc30a7a32ea114c229062a52b2114c26b0a76156c62a8119282a338c1fa8229128e39624a5c05d0e3d251e0f481f12366491405e81c88a7f4e946cd41199a9a14f46aa4023928e008c2ad853f1295008e01181410ab60c744a7924d02321994314895302b625024a9d3ff02d2156c2ae89531afa355425a94a692a7082c29e850b1a99046632581191e19252e6c5894b18d1253e0118503129b14eca044947928e364206cc16901b118a65b08b56863b2e145e5831d1765008e29d87530e9607a40f8855b0c520724496893f129e24cc4a6873904c224fc35a86cf12862f340118bb292a3082c1ef81c0929b18a44a68e34929f14ec0f881e90c52072471a8bc9129b06bc705493f8ab624ee4978d951b1215045e4492f928a2f3c29e8bc68c5324bc2ad853b0c5224fc926893b128f31ac18e8d4e9277156c29d892f0c5224fc926855b1276156c4a2853b128e14f44a5c31d1a99251e0f481f103962f3a4a2c53f0a86363a4a0c55b120e33fa49fc7530e9613ac39a4629925e156c2ae92190a761d4c3a589411ea61cec2ad855d24320464926893b0c5235f425a893f1e91250649789410a7607a40f8855b0aba14646c58d891aea12d44a28d8f0a86072c5e349458ab636246bf853b0ea61d2c39a86b50d9e33dc6c680231a99250629d87530e963d9c39d89409287156ca2a49418ab6157408c924d127618a46be84b51eb624fe338893d88de3c1249dcc690a7a31c2497c53b0ea61d2c325892f0e710a1e1438e4b1c3e0da47144287850e3b2c1b38e7c926712d45e5853f1b1524c62c6857f0c9124be2ad855d243214ec0f481f10b6a19240e5858d0c2e005c2728ef5125e1d4c0f8840b1252146429f8ea117622e1415a8b94925f1d4c0f8840b0ab631a46a08cbb056a3a5a496c55b0aba35d46bb853f178524ae2378e409253156c6c489278a323bea492c46f1e3d248e02e892180be1c7a482c9051a0d247e0098e228a5f46945cb44638d2a1a5c79194351d6d09861308bc481d303a42628463095d14b6296852e923b08240c38a7902ce09342ef9013064924563bd933a92274a34a59826491331dec32088990d1903462d980d09223048c26c490b8b521c843c3923492134a5c1ae490797b233e2482cba30a82340a481c0b10c420b1a47dc8b10e7523e6262820091df093493285d10135187e30f907891db03b401648eb8506168401a870b80be04048cf88b481a30a84915404fa416486438580a7009e3a9c06892170a922d2427a8e8491d3029c02780d11d4e16dc30a864d13da1922472c12309b5162e2c585d10b9e01cc01648e38e0e100c0d248df87d21a422ebc0a318a5174e2e985d691bb394c3bf483190623e0a00dc01b12e5236e00d8b6e91b3006c4f748d78036291246ac01b149d233e00d8aaa8e0f006c383419d80360672464c01b264917de00d85f6918f006c97248b18036267244ec01b1401172e00d85ca8fd7006c3f54899803629fa43fc01b265521e600d93288043006c01048618036542a42cc01b28dd20d600d8b78905f006c741482b80363a2240dc01b2771205600d93a08e1b006c38646dd80361b72407c01b2515201e00d9278900b006c81d47ff803648323f1c01b23411f1600d9194805b006c01645978036165a3e1c7210c611e8648387210f421e9444d88990d8215d4467430d807a0c3421c47bb8402113a3d6c7510d1d05163b681448ca30814328478f840a2e1a3bac5a510691d0e0218a3c8aaf1dcc2ab4595814a546a253c595094d090e2ca82428e4716b44d846ef84222baa35bc295146119963bc8774890f19942434699882a47d2328c76b189d16461ef8d2e8b07201453b455787ca4e62253c6e128f5104e3b687e2836b0f5c0da43c18ed63112193c5570e850c961f292e6861714f440742438dc2407a106c28913a1080e0768e4c830f0f2c5794019934e006418189e68033061c00c821f044621844c4420181d212b20dbd09307a61624438418793ce269c1888a108033269c0c38019056a0b341118917036e434a00cc019030e) (ReplayFast.packedGroup 6 0x33f459583bb052e3c1430486eb03e337dc7978f6b0246408a015c0231e0213ec0f882a10c120a4c74082871e0a167c0208b630a4237dc14381f105423c142cf82931d0209ac304804116c614841df80231e02139c6f486950246167c0208b630a4201ac21c802b180a1fdc40f8829109a1ec448891cb03fe2eba0f8c1f1050f008c78084f91ddd07c60f88f050c120a1c30780231e02139c2cf804116c610e4410885108fe048c6f48fb71ecd11fe782859f0c1201043a58753009a151439b843910521ec403580231e02156c23f44a1824620a43d8847f9932053a143c1f10c123c14143806b00463c042a8855b0aba18949988d1509f2104c7058eef0842167c27d84e71bae248c755881f10521e0442687b11b6a3bd47888efb012e1a540918ad1239615a448894530fee1dfc3b386f903fe06a49bc81750db215dc10c88c5117e21ec23f871f0942077a2a2c38927a107c61fa837b071216cc143821f0c1e013468a921f24361d2c3a9873700463c043ae81f903ea07a40f887590ab6157490c854f0c4649cc27386b3027e1512307c3f503d20a1c0f881c7071207e4087860e8a1716a4285460f80463c043a9855b0d360c84938854e8a8b162c2cb453f80d6376c8fe8df68a7b19c4267452184f24672248c28f0e1510de2ad8dcd245237a2015c0650432048c5b184230ab615747b7802b103e370c2ff884d0efe2394048847b0922378a1e6c46f1cd90b86170877680d7147c788806b1cba0dcc16bc5191c6908a601184f91e0101ae29084371c1608a474b821b00d508a6026835f05c6468c2be8bb680d7156c1149229079a182421b8e0b1df6048c34a84271e0a16745b182d70f9a01ac6eb80331246004404f8435a8c23bd2035c55b086a08a491483cd0c123bec34a84271e0a0d7c14f924925723bbc2bd802b00d510de2ad8435045248a41e686091df6048c34a84271e0a16745b1835f007214f474b821b012a0b5c3e787cb103e1e244918dd7053e49249eb8eef086e3c3216bc55b0aba181c30782d71e1914f62ad8435045248a41e6860900723bec0918695084e3c142ce8b6306be513c77a80970a7a3bbc51b924916aa0b9414f8e811e1a375c10c805d1d7114f62ad8435045248a41e68609289e3bd404b80391e0a16741af929d1046224c29e8dd7053e47dc9eb82cd1e1a19c48ed453d9246207c2ad8435045248a41e686091df6048c213835f0efe08648c48e80845308a475943cd86be16cc21a82a10492004c1e6804d23660b347a282872492104c29e8efb1bae3bbc7058ef3084e048c2d4805f0872207c41487a515d23a5ca278f1d1de914f621a82871c6910d621a8ece845308a41b5852084530cbc114452980264d8a28cc02309fa3c02114c4351d9e38d4a3382291cba03443044435886a146429485b306be1d843a9874b0a7a23bc14b8e3d049114f60fa83bf0eb214f221ac3bf0eb207d421a824d0a7b0eec8c944358a320d7c2948f1106e238d421a8e808a53146430483710a43147c78845198a3e1462023c0470a39147e01184fb1e01146672e836f1e21144e6748ceb0a7a33c2285c36b251d01fe148803300fe38944a5441d9dce10747254257903e0f4c12b44358b660a5c997441d82f237da209c413008200dc6e044139c7200cc6ed43cd8aba0f32208c27714290f362e7844e8663011c0af422984523c42143c0d101790986020814f247e10d2114c3691d6505fe5b682fb15b64ef456b40e38d2a1a5c0718e7082d71a5c48541298ab63b249148f6681c750d472a40238046156c09482870451008e29d812902fe1d4c3a587390d6a008c39d86410ab6038c0f481f10662140c0e5892d04c2250c499895102d50cc62ad855d1afe35d467b8d8b096a144a143c53b03d207c40e587530e9650740bfc12901c6008c29d81e903e2156c2ae892f27fe250455e81cb028218a41058169050e05fc3da881710e2046499a92ff1afa12dc56742878ab604a431480e30a162502094c287127e04a42ad8d890a761d4c3a5855d1df61cec28c82d7a6623bd2143ccbd1a9e008c29d81f1157a07261878ac88253353ca1a86a11a86360420881291b261b643b981c910261074125c20916b107262ad8d890dfa15746bb855110f6196c65e41299b2607d43ac83bf079a0ee468f40e38a7607a40f894150251008e071802319f214ec3a9874b2826038c0118cf90a7607a40f88129a81624fa011c55b01c6362429d855d06be008c914841302523c64a1c824b0a7e00545e4848b0da61bb2094c55b004648a419882d680470cc41af855b01c63624635853b0aba147c01181c9050e486409441c9946e143498a85b30179008e198874b0ea614ec28f8735127e0d7c01181e903e25144143852103924c542bf8f3a8a431d743a592430b661a2228fc4eb0a760d7c2a2853f0662156c16bc0e31b1231ac290812985ae04a4a2785291cf20b64728412982520b8428f45218ab6038c6c4855d2432249c77a42d79c2e37f470982d70a321482376ce110a32384a369c1af1c69151619887530e9614ec39d893e8a7f07a40f88f1928720722198c0e30046104c2da853f0d420cc42c686c50c990cc61af8a0d0a8a0cc468f46a18ea607c420445458b6a1d843a981f50e961d641de88ef101e1b4a198cd4306623aca29fc55b2452156c2ae933101c6)) (q (ReplayFast.packedGroup 6 0x3c149ac882110a2167c5b1806b0bce1fdc33786970251008e143859f00463c042f284e71c263a848ec8f6680c3012423b828700823c149ac8825113620a43d8881f109a167c015807500d6038a024c18d050e0104782935910422144412889b10521ec440f884d0b3e2d8c015807500d6008c780804900c23d4c33785e700c6026c7ab86eb09ce3d2c071c1230d2a472c2b4890f253224440ff92c102d21ee2031cf0504f207a2030cf0503d200ac03080630e3e09cc2308e6480c7012403080630eba1d2c0c684b30d0e15742874063831a0a1c0208f0526b22084428881f000e2d8c0f4806b0cde179473c84990e3e026c24a8f73088a1fdc0058575121901860c6828700823c149ac8821108a07a4015867704f21c7c7408495097e03c40474049831a0a1c0208f0526b220a43d281e904d600ac02480611a2a061470582cd012e03fc05c406183ea3c140f482791b62063414380411e0a4d644108845104a226c40f8781000e167c5b181e900d61c7c04d84951cfa1114071800b001a018c03087f70d8211f413085e5137e12f2024c28700823c149ac88290f4a07a4135804903ea39a2024c18d050e00ac0248d15071a382c4438e9e83eb3c140c6828700824d64410885116c61afa0f4c287008207a402193591e0907a6021882110a206341438f0516c6167c3c9418d850e00ac2398f050b3e11842388f331b6e01d403580231e02154427e8e4100820c6427d84e708723d8c7ad881f1052209434a8123000e21343d8889b09b215a40a78a5f121e14440c681ff03061ecc42f878d2582018424f88a883a301a414e92c8836335ec56684b71b2504468f691da817b5014119407f8b921f3a021c473005700ac03f804304523982021c02b00fe37140218dfd017a3c1422f8e6500be146470f8421006236c403580231e0207e40f4855d09f6139c73e8e710b52038c217812325321fdc40f8829104a2ba40bb884d0f62226c728891109b6472c487944f08de063437c87671cd239b4088809703a203f447a877e817b146470f843100620c5a03fcdd7017a008c780807f09fa38d203fcdd7006a085c021802b00d6008c780855b0aba01fc99882291c1a3c6c212809709f6139c7978f230b56048c0fa8f05124606c20fac55d0ab64cc478d842500d6117c78a805f05b6328a03fc06b00463c042ad84fb09f2139c7068f2b1e5e420479191dd08c6048c3eb8f6111365162021cdd70086008c78084f9005601ac1488f0503ea3c7c03f8e6c83eb00ac021824105223c144918b6300463c0427c806b0a32104c71a8317042e168433d81f50fa21f643ed884d084a008c78084fb09ce3cbc79184630246136c3e6847b0f110c5e03580231e02156c730859f09f6139c7558e7d1ce220a441280e302461ec444d86c12892053a148c3cd00463c0427c89250b5a14640358317052211bc720831900f6091a18cc06b00463c0494c8f5b09e250d47b1850b1d7d0c5e22f805f08de3cca148c06b0b5a0a041184241a8c2008c78084f90056378c78d8e691e9224f40fac5ad00d6248c144823101e207d2021c4350966008c78084f900561d743a5855d00861a3c23a9287136a0aac120404380463c0427c8eef08be00ac03582911b8a377c2d68043092a10e4123882910421f6c4228eb506320c5c25f429180560a44080845f0aba02f4a198e64852312cc2f0425784161b64a2e41f58b5a01ac2ae8b63051219ec3e988511b7d07c62bf85fc817b01ac140824680ff0a24123402b8056008c2738f00805700ac03f8edd00463c042ad806b0a3e00ac03f8ee70d2a13e476985a909fa104c217882511361b0438984a11c5901fe12b80231e0213e405e81f10a3e07d47828609052201fc581879b0dd620a47558f2e83eb07c4015875d03ea1d2c3ac85b308de104468a868d118649dc1dd44118a3e008c78084f909ce13f412b8411017a07c40fc81e90222107407e8a3314960f8c51f441d80d637e47068e1b27b611fa208c06b1c823d8c7ad89b31e3d095e0118f0109fa13e420984e7017a147c015806b02f210743048e391c86117c2d486951c76017c8fe83e709ee11bc0808e40817b147c6fb82571e0a02f4375851f1bee008c78084f909ce104c6f486950a7d095e28f8df703e201ac0118f0103f207a42ae84f909ce13f42098ddb1bd237042d481230d2a11bc602853f022e37941f383e514d6303c25b8c0c83e307c414b84111b8e147c6fb826b00d6008c78084f909ce13f422f84131bb637a46e08ddf02461a542d4842f180a095c3fb441183e20a5c28f80231e0210dc27c84fd08be392c71d8e391c42017c2d48411125510de0bc843688ff16a46f8443783e20a5c015875903ea0eec23f823515e217ec02d41f18a3e01ac0118f011e0a182421b86eb09f2139c0f844378a3e3c440158609086e05e40198f0504d6167492e93230e3d10de7828b630c12147c23f823d046a09ac0358df70b3a148438f8423086e373410e869714be17a4451866b0ce21f3c7898df2886f3c1428f8df70b3a2d8c304826b065e10dc34a8a5f110a2292290cf050a3e37dc2ce8b630c121d64015847f047a08d4135806b03ea093410c83bb15e2148421b84270d2a297c2f488a30f9e17fc3138e6b1be5148634b839d236e1f7452f447f80463c0427384f90a3e00ac03581f50eb2) (q (ReplayFast.packedGroup 6 0x431c22a8f412192377408d90ca81cb0b6c16e82cd0d72400c91b8617015a0b1407281130d3604a49bd40e585b60b3435c82dd200603947f1826d054a13c434d428b85ba0b3c01582cd05160d3429f82ab0a8a03c45c0836721a63f248a8915d014a23ac16191450ab215461d2942086cf0aac13582cf00561c6462690d11f46168401a88eb219250841cd83a521820d9c4508d9f04621f442b8800d193915161a6828b0a7e0aac13582cf00560b349bd868b0e3231348688fa311d64324a1083a52182151422990c68a8b091c1b3c36906ce435428190188a7f0b3c166869b257603c4335868b0e3231348688fa30506168401a88eb2192159484c851f80ba171c3f3434d85160b3c01582cd008a0d34135808d05324dec335868b0e32517c62690d12132432c2d085c70bd6220c4458007104e046c86484570d7a431a1a6c2cf059a1a6c95d846112c23d0438c8ddd189a434486490cb050614fa145c2db05ba00ac16686b920063fec80092370c2e007405682c50516044c7bd869b26f623ac155834d1fee1a3ca1087451ea90a2e16d82cd0d72240c7fc85a1050619dc278869b05323f8c2e385eb1106222c003882702363fdc22b86bd1fe904a633e8128822b16bc7a140e58ba2006491b86170b5e007405682c50b2e461c3848408805715142a882b108de147c07281150aa2151415885f90bf6156c38c90771f220b34481906d01e20a2c837867308be11ac8359069006e00aa2adc2cd1e8646e22a8c545059a0394481851f20da045414592bb09922eb48378113051a1c6424a868b08be41aa2a2c2cd01ca240c28f906d022a0a2c04692bb08c213245d6906b20de14fe24a828c8a3f045416680e505160b7416d84f10a3e0ac42fc85fb0a421c6416e8fc901e2117c2359145226e017c9e745219e86400a28fc28b01ca045427882dd059a240c95d84c9175a044c146871922961a2c8a88519892a117c8a244f185b60b741668903011a4aec23084c9175a0a3427887192296451424a915089e33fe47fb84951ff50a364808c0c822b045414684f089b30dc483c428d822a147c16680e5051a04540458085055209048dc861720ea13649bd8a8d0dd641e423885b5177d0a3608a828d09e3147c158428d822a147c08a80850116039416682a904820a32214c6eb2009090636b80a50b0a0904161428d86360b6c14584d9051a11b41238ff4856b41ac7a084f11bba41b2072c0e50a320234158846f059a039428c808d0562021c15a8f9101e2413c1688fdd05a641dc145906f08be41ac53b805f1bba41b424a842908d641a2214c03700fa10a43c8451981ca146428fc5fb09a5146615a904f05a23f74072828b059a41d4158804528be41b4236846120d241ac278847120dd13c62cf88b5092a10a444142b5859e039414582b50bf6134c0468fa308be11ac86385ad01e24fb486442b581ca0ac4046831b05161364167828d048e11b4863428d87ae0f7c9fe40e5851a413c1699077022a4aec07286830516136400c85ef17e611cc5c084f117d20ad460385118e1a102a072d07505a60392146d2bb0516136416782dd0d72434c1468683189a045495d8bf309e2117c7a090c91bba303424a90ca89e30f94a5c428d859e434416e80e5822a4aec264811525760a2c26c82cd010e2fcc072868f0dd60a343bd8bf5217e150c4a48728869b00643a88051100e39d463a4129803217c42d786810252165a120c019005a09a40cd834d0ab10456166869a81cb4aec46184f1099200645f9841b0426039406380c10fc60ed408a81170106090208ac81b06864bcca5c40e58426006451a81131e4a04541da80830112071c072850f826200b2278c213059a4aec26d928d0af616142e88bbe89b7132495d428d96e60c0c5b8428b89b209fc13a828b051a41147c881d120e9136682d82cf05ba0b6c862910f0e323faa26bcc29188512f624f83ba8947067429a44a1903602cc016449f8e8e1d5c3464315826a05ca180c315060232aa24cc0391ed202ea245c373205911fe0c6835888fb1c1c29b447b8b461c8444a87c288c70dec179444587960f9469141e983d24e2221bc23d046a19320b7c16f027d10d65cf861f20191076037806d00c1104e2ce87a688230a3c2e38dc2879b0dac8db43c990d648fc217431987d2218218bc48d0916187429a42d787860f22011c02311bd0a7601185d28523008c251428780461a4213dc02317c109ce0118bf884c3008c5f842418046236a119c023164908a60118b64842f008c63d41fb80461aa20fcc02313ed07d601189fa83d3008c70141bb80463a1a0c6c023262d04de01181368253008c98c40e380461c0205cc02324c9026e011880480d7008c41c406380461d8a030c02303f5012605388e91e7d010e01181bb0d2100ae24a805f109612fa002c00f000a02e2011c2d7008607a414380411e0a4d644118893009211dca27936f28c2018413d827300460a1c2cf818d005601ac04d80631ee63b8c6128e78813700ac6fe8e07184a386a035c02b09ae3a4c6128e5080c30124a30936f08ee063414380411e0a4d6441188930b3e026c0308f731c36135c031c66f23b10186011828700823c149ac882511361bac52f869500c5008e024946126de513c14380411e0a4d64411889303d20184011806380924dbc0c682870082) (ReplayFast.packedGroup 6 0x3dea22bc423084a44ea214c6e504e5090612091ea878303fc07d8fc286cf16e4323434d88524002182d0d10dd64352120c305192505e61268285031a0ec413985968013002402dd49d2951002600082cd001216cc14b85d11c7a035a004c457001101467f582d12189013e2a78707274d01260128172801300041668049011a00240894049a47a0de42b2857b259a11d2004c001009a093414282cd011a0a4c59e8b8100121a2c02481e90482021c81f8b0700b646140288ea7009e084c13340518402365c1f292c280930004046804d059a11d402480a706ce0352024c001059a023423a9421167a01249438a49090e1d5c02885cb24850126046847528420004149804d094e002416680710482176c00c80492486014418f4049847a0c642cb874f0eae188a004c2cd069a0124166824d050a023459e8b810032000402693eb03d20d3414980870e3209ac069821b0d1e1dec13480090e8e1d1466e881507060e04060845d299205e47e38fcb0dd6364c6a28d9b179a0f04660417982f213e42748537206230f44978d8888bb44247d7910d222240942ce80330e16114c882434d803200049f585b90526023459e84752842176c36f85970c220d3222bc4c901a510b6126828500c21f8c0fa43678426099c943434d8c2a0c7e1009286860707940e542dd868e00b216dc21500c10ad64238eaa851b039418f8918851744441b9902482531164895411b86a6165a022c48b22a500d639781f8801300642884001808a034c00085fb09920b34004803520ee41bc169904f12062eb4145845f0699002602280d3000217ec00484c90226046c38c80351f22413c822827709e1046e02280d3099200240898719189a00042fd92c90aca01b41b340d3a60a4152022c001059a0032015d04f20e641b4828907119361fa4a32400d8d3617ec9bd400988e6000601a800123720b3483b82d3209e41d4338800d001200ac09482ab008a132482a40458dae161405282c329f24dec34480d305b64902004c00d008a2e0401a8001211a1a2c8dc802b059a41d47c8907700120a3c169904f014a0b0c2ac85510556307a022c0010d16134a004c001006a0b3483a8f9120ee41bc835810105a6260c82780090519003601a80012372011401582cd001a2584345869b0cd6490483a811b209d0036269808d2575000622b800d025209ac00080f1006a41d47c8845920d610b4181421b8af616145df400d85ba1c646268457000200d401582cd20ea3e44827821b08ba136c00690690b6e2efc30a906d084a027c229906b069a13a4280805f1dae41c48068833024600cc008400d855641d47c8828f0e32413c078859f056a50841cd83a520a214646ee861504ce2efc10985b5256241e40258eab09ee403440f800d06d6120228ccbad250d136e22e803520ea115c7c8828f05ba1c648278c4d00020b3426d90690b6e2efc2c28913208a13c617a8bea89b70a3c38c904f01e226dc15a85652089117616e8719189a00d483a867720a9115e16e871900020234085810508c231341b3c03525763d746ee828b069b41b424a906a8603167c8e242dd806a1b44166800105ba044c264864b25760aac01a802b059a48dc30b855b003a0b142bd8f810a450b760468461257604a47a0828b006a0b348378fdd20d60b4424a904f051b240c836428b86020a32072c05d0b8e0a3c01b859f01c9000601a828b0e32413c83a802b059a1a6c9bd826b0cd6000408d8f9108b241ac16e830388ca41a216ec59f059f2cfc1b0411b84d611a414c845d20d24114835859f05ea51da000c03520de0b34015907505161c64827869b26f619ac0008f91020252a2000c26b008a0a64a2f904520da0bd4000906908ae41ac418811a8517134c33582cd006a3f74168904f0c2e0b1491b80ad015241d4015869b05160b3c7c880fb29510b3e135846905320b3a145c2cd0d3619ac01a82d1209e240c83a802b003241bc07f828b05ba0aac2ed94210e1a3d5216ec26b0532115c167d04517de41a2145c03520de41b483584ab092a2adc1818a8484e3167c8d58f6c81cb1cfc2f58305233d00d6072846f01ca04a413582dd005609c423882ab051603c416787191f92457401a85a108b2451402f807d0f3622349828360859f0a2c0788471025209ac16790d11f4600d422c90c900be01f43cd88291d561194863428b859a4dec069828b0e3253e436b80a524821a242c282c305b7004c7c089a485170b349bd866b08e204a413582cf21a2168422c90c906c2222c41384651f4600d486885a10872431a138c0e502520b6c16e802b059a1ae480192370c2e007405682c504e20aac14584c90a42192c2bd8f8124c10a2e16d900104e2039409485a104d60b349bd866b05163fdc1b0888b104e119416d8f7b006a40042d084391fe90a2e22c80e484e311c40724129859a136c34d40e585ba00ac166828b01ca11cc094826b053617ec26980f104e2240c38c914b1f92454485b803500ba01f43c8879b000e20a408d914508aa1af489b427185ba0b3c16690d3189a3e8c84c803500ba01f43c8879b000e20a435e90c724061154865811b219104a6015828b01ca11cc16e82cd0d364aec09489030e32452c5d69151275a146414641298bde03c416e82cf059a434c6268fa3006a0a04489909900ba01f43c8800704e2)))) (q (q (ReplayFast.packedGroup 6 0x26d476381e904c90616264868b1d8e0612250c6bf050618ca1bcd2012961061600c826b259a09ac345837907ea02240418bb5030e00040c2863d146a3c945a28647077a165c46983430c2a12820c2c083176a061c00081850c7b042408286a10a4f31542938c6a830b1a2c2db859904d60de41fa8185209200045da81870cd603c451a8f25077a0df48808b23180618f42938c5485b72c5458482db15cd149e184826b17ea30e42938b7a8b1f13241bcc26b23ca274c2dc83788313062434741878002061a1f1c18b195902f6109815b0b1d00ee01d80bc87c30f8c63083e116250f8e1f183e71615061e6178c5518de31240c38b0c8dc34f3423085dc8dbf093413186d7850a02e212bcc5d18b2318412b8b0a8da7167428f46d19f7a09f48564633a09e41bc835863320d91afe8a190d1229e18cc8a446b99f7e3f0c7e086331f450a268398fc50512455a354c1eb01661f8a2c7c0190b1e072a350c0c1018e1a1a34dd1051f5e416c106910c8a5b14b4a0d46918e1e5242343c41b0fc600b4030813907790126024806087bb067453843db8ed64aa21eac3db0d0e0f541ee8b4e8d0f1a1c67e447f88fe3552343c3e707c62cb2271c4e323690f0e60e8c0a85af0f0c16b467ba26a457c8738bdb206519367e58fbd1f0e2f6c7d2424f87760ef41bd83f4830f093c0c34647877630ac1de463d93f23db231bc7e307e5147e13e851e8c67125425f8837126918a602f805d215d189e00c802c8c3f106c2cb82bb031a37aa1e8caf715f60f6458142d785ae33f41f183d08c3b17343724611a7d6044a0fcc1f9031a0e5a307c6370c7a1ffc1e041d78ef6075a304c77b02c61a3a2f4c81b19dd17965a18d53277e352a2f0c08d02f5175ea6182b085873cd4161874116850b0e1618d3c8ab304242ac45d385760ee22e4c167281a4e5a290c5211a0916b615d83bc8b0b347c68c8d251a1a2ea46428aa283f707e40fd4577899225da2b9c28104ee412a2b8c4dd0a9d15b604192da8abb16cc90d455b8ede1bc22acc10500d61f122a2c5a90b5a1fbc84b453f8096175a291c155005913963a78522826f04dc27245238c460aea290cb67028e2f4a28cc13d0a1914463bd868889e307e49c04049803a012223fcce31686325c6a943b1876211fa087c1e703ee043a26dc77b02c62b12269c7450f59122e497896a890f24bc65e423d847a33f2240c02501dd1176222821703490ec61d883a9055d1116086810700c10f0615d8062866f0cdc2a74017802e54021a6d2bf066f139c543431b842a0fcc1d58060860f04fc01643058c261c242cb43018a862e8217cc4b71a910b7e5668a41156a061c55141fb83f614320d0c18b03410b4e2e294a285a3013492042c3888a0f4c68742bb8dc61b842cb428d8e0e067429b42558afa0b220b9c17300c1094e09b850c848328e454c93bd153508f65998d01079e341211dcae515ba30b4530421b851e0c0206ec1e703ee045a069c74d0ebe1a2202dcdd300a33a544db8f02805f1ebc0a74009806e167ca3f4001a98a034c000800904a500060048001059a0a8414f802f146e016c06e85b923460054521805080b70b34000802f146e0a7c150924327d615f436b8240805f00bc02d41978e721d3c072c5dd0ffd00be000837b070e08ec14f82a1005e0064166821304ce03942648b3d1702045c10d8b4901ce206c09f84ef053e0a8491640e5805e03940008387053e0a840cb824108ca13e45c08b48832f0024166802f00020e1c11d829f0032192c0cb81eb11922e0422c951e832f15345a4411d8dca0982072c2cd00020dec1c3823d053e0a8401780e5023a134c2408f3d01b904768eb910081cb029404381970585014608e845d01ca0b448688051218d0376004825501ba039416f915d00a244da120c00904820aec146805121a20b4c8ae42db83161e3a162c46f022500be01780d38bf6034a15dcfc905a63e8a146d0c705a644da017c02f00b509567e482df1ef5039680080511fe901f61e08ffa805f00bc62580d280a30a3418380e4805f002404682af01e20b34000805104d616e49f591a30226004c01784c9098a19242c2861708ba047402e807d0f2246941f7839b1d8a1c74227914284a70abc046805a80a301440698c4b00b5090684c82d3216d03767f182df216d021e052855905850146000800901a60374157808d04a609540288241010e2a341c1834d05a20c12120c00901ba4c3a043c31b059a021c546868f07ca0f4c3a383b70481095600480dd055e02140468001047a0b346d9861714860b1460a80ad168e120418a82da84a7002406e82af011a297206ec0dd00b5047684c82d11fc503761668001001208f4069837b010e120414f8389070e0efc335823b06be09ac07884c902261a3c958877b175a145455c80d5271210dc76380910bfe48b417c821901ba3f2c7d28fc7090e3f0206ec21900ba0374019807d0f2246b48d2811d05ea380415d825504a6439c19b85730efd047602e803300fa4354868811d0f0503768199019206e0bd406e42f99f3a42c485a9017217200cc2ce870b08a642ba08ec21900ba00cc03e87910f36223408e90d721861094a87411da34a00cc02e82190b8e380476285eb082e0be42b6811d0efd121e2e386970b3a109431944818c2e290c98080ad24c2193222ecfa305a2) (ReplayFast.packedGroup 6 0x18fc1128639057602045a2889d100e177426484610225020607380bd0bc2032406180190fc60b5c2fd808d0992312c5c084d3176a02041de825b04b2227436e84e102de140c359451b82e21b72040c0bd0c7e18e415d82e9018603241f4841b2312020415585f10cfa1a040c6889c8103042408280810d0d11fe4b281b486a7480423f43238d761d9c55942d781ce02f462586390c7e178406480c3094e006444e82bb04b6231a136d4fb118d061e09c86dc81cf039c2fd80e7189602f4073826d030e0ba4a7841d7a0c6091c88a41878bc2039e07380bd0c82061c28d82d6830f02f41a9832301ce4964064864104da13242f794ab08e624540eb865f0492061c4b694a50b2d0d4e0bd8473064702f419180e68503416c1408fae81cf230c07383528237006408d840a81cf039c92c826d08e61afa31ec13900c10d4e05e8353019618f2370c28504ee373a35fcfaf04ee427a34dc349080d0d4e1a9817a8c67354c35d8d5487f72d645a08b5f07f62bb2297cef7263a476a1edc27505090d4e23980e7a3ca039c1a9852f017a0b9c26484d307b514be05e896102160b9c2698019080e102c09c80830db90d4e0bd80e706a6479405e82e50992134c792840a86a702f417984c901ce02f417582bd0032134c7928409176a02f431f8083011200b41a9889d100e1b82073c26d000203c431980e70a5e1a6c68a91e48d370b5c82d910d1f5e16845cd910523361f9484f452fa3ca0d7c07380bd0c6609b400080f105d20b9c461905b221a431434d8faf066a50843e8852f213d039e05e863304da000433580f112c20ba417393cd13a6230c862909f01ce1184882463382f6479431993d704da4f344e98bfb1846300460481811841133e02e85c7099d18ce31991e48d73446c6c9463382f602f431982e5279a09b4000866b01e2230c23086b9213e431407391048d73427c13c910c8c6705ec319826d0c7a4f344e946618c6a0baa31ec8c3078518ce05e80190992055a28dc4c903ad0c261848bb284db09b462583f287b72e04205426d87e602f41ed82e904da146a307c5ef113918261a3840486132dd41848b948bef062419b930c841333ac5988d0704121db454543e38df60f8a2ebcd2d123a36aa2c7c76d2876230228dcd1f16b2353c48e8d928a331c1c359439f9bea07e2136c3f3017a09b43208c4a84db0fcc1368c4a82370afc08d840884db132413680bd07b6032ca8683ef07e60efc1cf43a18a320e5a1cfcb81017a0ba406585fb0556134c12694211e8211d46ee850109fe06241cb8537065e24bc1cf9281074235521cfc92f240221c44008d53073e343a26dd437166e49aa129c19d005a153c12943eb8d6622721edc26d02f50cae1058b42864719048f242db815a0b2a13fd1411f8a42cc26890ce83134e9c2a740c787b62fb41058aec817b031c05e41858bee018a05ec0bd099200043bd818881cf0bd419540bd817a031e0c280010bf62f7a05ec4c901ce1a2c5da80c7049a0a1411080bd000209fc046825b04b22cf415881130bae02d49f583430682095c28d82db126e31ba16dc2db161d039e063868b049a0a14073808d167a044c5c08ec703d209a2073cec704c5031e05e94fd04fd02f626480c7000202f43bd80e705360622073c0c7017a08841fa860907d60fca05ec0bd07ea312c3128001161a039c6208c5d041218ca073cc6f18aa082c61f87df18e102f607380c705360a6459e8b810226312c1f4824d050a508423a84f91d8e07a405e8c3a81cf0efc0c280010646084c2b680c725924a34763868a818f031c2fd80e707e90fae20d81630ef613242f7860f03ad039e000818507d6031c2fd83f2818f163c07380c709b618f41fa44db830a00041f5c3e917bd031e073858f018e136c1f580e7018e0fd426dc3bf030a00041f48322818f163c063827f07d70aac2648b2e818f163c073818500020fa44ad84c90426044c59e8bb5022e031c1de83431035039e2c780e70c7a136c1f5463d85561324089868b0c124faa073c4c90b1e0efc0898b810d16134c38c80e70426102c28dc68b0c4a0004635851b18c62e0c3288c508a3731c4a458b8481cf1a2c2c7811301ba2cf45c0851b022e085c07383f305564fac1bd87eb070e04fc34581131702013476380d5169213bc916463398ba31f43ef8c7e8b1f023413fc18500022f7a136c08d07e5061e0c38f8f04ee410a0c3c26d050209fc7cd4185830a09ac0c384c90b1e044c31e86611226061c0c284c90b1e2cf4319863d8ef6106c347868d0bde0064307458f84d6061431e81630f1611cc13583f50b1d18f60c2877b0c7a042c9a2463d830a061c13584c9146a18f40b183f5166918f6264877b08361a3c34685ef0f32183a0c2c185099218f40898b3d0cc2061c13589130c67198432f875704d60ef41278b45044a26d42fa85968ae7139c27e816e8a4f18cc14086b887c30d0c1fa41858992061212bc0c1018e00b20c2c2571326127c0c285ef0bea18f459e8113030e106c5c081e904d600041328b4507760ef432383f500324f841a185970c46029c01680c70a4d0de62b98f9f04da3e5212bc0010a4e061c0c2841b122e00041f0863d167a044c5c081e90bbe0304063802d02a62d2429d837904ad1a8610589908c7b11cc0c2c185030e106c13584c923ca044c5c08b3d1a2a)) (q (ReplayFast.packedGroup 6 0x29e3f180a70582188a3a9d1030eee416a3a5c01f03491d1615d83ba8e87018c14e86e4834b00740d2841c8e830aec1db473f8b3e1694894452382ba148a39dc83511f10a2e145905a8e534f2460f471f906a12a2387cbd706661b2421442f784520bdc1ae41378a9e04dc286457f965215fca034045808a41ba386c27308f11c2e83e916906d243ba384d383259d1c061a28b508df71cbc39583c08def2f5c378c77d04e51bb60f58a9c8aff15fc48444e58eae1392375c04125351b86013816c8c7b009c44f4135826a18f236bc0270c951afe19d83ff05d50a0e00082828ca7106c3f18b7700c2064c2a744b98ed2194c19342718b8a09c2141c2830eed12de25b84b88d632cec5eb44b7a42a2b2c25b8d7887ab33cc67d84b519f10f461ea83d10d620f9437b46b197ba304a34dc4ab095207940f981b2897733ec54b84bb19f11a3613986448783106c1e046638c420b2c55489fc8cbf18ec15d862d82c60982313c3ff0f2e0d7225ccac91aee12e46c845f593fa2aa4a1b41f18b0e07c22f8cbeb18160c4460f45d3812e00ea2e0c2eb0b27185c23c458d82ca227a2bbc835095d15b60b2816c8a4f00b41a183bc89a32f2c6a88d9129163662264d23b0705131e2bd8a64894316345a9449f874a06340e842d5974233e45f68cfe83b30b540ec449d8002268a1e4c04107910be601e82f888c70f9457c432d80020cb21edc3db0dc10f8e384869a85a30b8c1684205840a47ca1b3c2e506cd0ed60008742871b022c04286268707093436b4381806e2b4a0a1c41702850c2600084d085f3000458242d784fa1cfa15fc22510fd0a0600c882a849f2ad417c8d4e83a318fc00c889d100e17720c4ccff19c233e43288ba082cb009c08dca6d12b9039e0778060817b00b405cc19b0235020e0ad92dc810318841ee801a80d34a5c9144067827a0afc3584027899201a405e8083004e0b9c03380c30102039c06480190fc618e431f82bb077a15947a08f3f01120efc68a8641019603c433585270785009e07380bd0106032406180190fc601a4264849f077a47942f7808100ce2e041328f3702f60fd444c83bf019602d405c82ed1ba20e1c4c984090bbe2ae40c4802702e102e68f280e7017a020c06480c300321f8c03484c9093e0ef42f780812956019c5c0899304ca3cdc0bd83f511320efc20480cb016a165426d85f70d1a11f43b285550a2a02e46c08d431aee364c5ac8bc91b2a059465e40279b26009c6c0412b9cc6215409541719ad635a43b38170804f009c5ac418983a248040c441d18a764e3c1c684cd0342207440b885b0612522c6c393b11b3506863fd8d54831306844b2876b1ae105ee1dc94fb0fc502e649781a080cf039c20d8083020a042405e80c9018600643f180610196042c034808101e219ac05c86410c7218fc68a82e70576019c34383dd25921594250860e8173020c08588f28107020c0bd40898ba608841da40838aee01a404080e7083602f4041821f099247947928a35176a27cc26993d707720ef40ab8db901721d941df84090c4a01d42c985f0810715dc034808101ce02f4264808301123c9451a8bb513e6134c1dc83bd04420fd40ab841b1b7202e43b28221077e01d40e881890a6e183c2f8892f22ae0a0c83941d187ea006c17541718a2a2d2c6ae8caf1ad234dc6ab8bbb1ad6059636c8169082e0f8a074ce370c5901a605e806901023d04073866305ae2ff4263849f175a05942b283bb03c603a20b2c3a5074e093c323943705d901a626480bd03a2039c24e82d702e201a4231808105020e04171838302ca0b5c000866b221e40948888faf218a00cc2d18e7b112e209c2358c348503020411282d703a202f406580e702e2127444c80690c1e059414041a1a4022ecc0d08d32893b039c16b81d108c602f411280c9010217bc2fa8249093a0d3c2cb84bd857e0bb224ec0e7017a074406180c902e20b5c264808108c617d412480691702264c065851d23be0bb431a94f70a7224542a78245071b11ac2864069817a030c11280c90fc6106c0858069097905c605e81d1044a039c1d28463093a0e341a186dd08be05c224ec0e7074a0ea405e80c3044a0324084810b020a15b4343446385ae47920e8c4c908c60b5c0738a350226127c34581d10775118e16b80bd08c60e3604083f485af0b5c05e80e7044a18fc31c82bb071a0d0c1a286dd113a201c12f85ef089a17721c6c0bd05ae039c061822501921f8c31f8639057602041fa83bb071a19f434085d10c3d0e3605e80e708360b5c061822501921f8c31f8639057602041fa83bb00d2032c3208d15030f39143074069844a04240828069030e018216bc0e705ae0e3405e863f044a18e415d841b0cfa1a04341818d146a22742e883ba871b132411280bd01ce197c1a2889d0b820b5c0408113011212741c6838302ca044c8629111221244347f5859d0d7e10ce219934f110d1afe2369102893b02040b2910920b6443424e8fea8cbf132416b80bd0c7e039c11286390576020451a811307764ae403482eb011221fc96682cb0b0e539a307c1650785164e2c98d55176619446994593a402164c9c745f19b02353ca658b588bc341843bb91128b272074843881902d221d46c38d850b262f1216bc0e7017a089420d82d70cfa1a040c6860e85af039c1d283a7017a) (q (ReplayFast.packedGroup 6 0x34e42bf82f710361d444314343849a0a141d686f712fd04f607a825302a21b52034c25301ea006417480b50c8618ec03482ab027a058c1c58df50a3611d41a1872b0e5e1b1c37d8742868703d4129806905d20aac09e838b0a3611d41cb83f300320ba4380834311b2113436e451b85d202d46fa801908b2041c086851b0d9e0e5a28dc0c9018604d436e86372a3d0e2e129813d01ea0ba403482ab00320e2c1be851b08b22cf440a81db11cd146e00c81550a360fca0d2c2e90a8504f607a82e90a8601a612980f500320ba41268285106e04f41d58475098a041c0868ddd034a0e5c09a86dd003220dc4bf8397049a0a141f9806904ba18b435588d8834b032c126828500320df4276806b24f61b740d284fd0e0504f607a82530f264c8400c813d106f1cac39786c70f9504f60a882e9072e25fc09e802882a3093414281508f27094c07a8d391c3a1b543c987e7875611d23c9c6cf05d20e5c4bf826918ea161c1ae890924ae506c0f6881a8dab387469c824d050a012c52b80ce87571b542b2425381ea094c1d582e90556032c190454385560c821d5c0f504a6032c17483ab063e0ccc25086b12466150a1d5c0f504a60334062801907561e4c23a85db00e250842a888d90f5f232401684e102dd1e4e990863b0c86032c00c87930f1e032c17485428f270e94a1343ab81ea094c18fc24d050a0ad60a9809a84a703d4174825310a904de0f681e1026d094e07a82cd05d220dc19984a10d620ad43c980c90186006412682850d620fbc1d583ad0efa0fd412c80bf00c614b4129831f08e9094e083810d04a611123c9ce1d1d76150e21a89da856b0934142804b09fa14a447e884b0a3a099407884750fce0a24135928709260ad43c986771a0a34242a18ba4856b1ebc3ec8f9120ea19dc15a484baa0223f4096812f088920de07a883705d2212c42ac2ab07e9212e31d864300320fbc15d83a507ea096c12c86dd11b209b4270881c906f18ec32180f505d223f441b8847803211d44ed832105561544a108435017e1bea41bc9db06420aac00c83ef0f1e0e9421a40f581ea0bac11a816c902b197c1f945d78bae2daa392c0d91a9518a680c902720663e1c4db90168a6f32f41888d9081eb0bac29b881501ea14dc395872f0c760bac2dc8725022514de41b82eb01ea475c21585b9043e044c07884c508b20fd41998645280e155413582930c264c2c027853710723f1489991570c5227aa41cc92f090e122c1888170906f0bac07a91d702264ab492b88370c7616e410f83ef05760fd414983bd23be143439687310e4920de17580f523ae10ac2dc92ad09fa3ce441f81db284520c68b18b9b1f9d1c961f783f5017e1c941e0482b95b60bec5b690111541209ea10847481cf10741d580e6903b23643ff86b281eb0bac07a823506411b561f49420897312e46b186f91ad50a763f085aa81eb0a7417585b90c8a05f4309881701ea073c29d86d490374df426546d5877e2b6c17d8b6d13b648041058b8f01ee2b0207ac3bf00b614543be80630daa2b6c17d8b6d02fe276c0a380f5268e06445e0429d8032190c31d881b0e5e1e3c1f7847508360a7240dc63b0c8600641df88171032276c56d832105f60fbc05f8b6d02fe106c15d8ad704c2051c28684cd079e03d68be80f4903315340e7481782820efc0bf45ad907e493c09683bc85ff0bfc2d6481587121284923476d95b60bec06c8ad680b70a14775876d00b516b659d85ad07dd204e0f681e5038d203e12682848bd3054c0ac85e88d1b0eb43464805a1663f1489990cf136e455a3fdc31119851e4e83a9417226908be3eb822f20ea41148348f911d8a2c643c9422f9d5a168411747eb812e0e023f4cf93282e3f323f3c8ad0f4d1f9637787de8f871f0c03140eb81d623b23eec019157a0564464422f845e1ddc3e89135215a34c47de478f8d8a1b3c265878f07dd1f663bb87ae8faf3f743bb8ff48dff1bfc0ed87d30e020e823e9c4ed06fa1aca3e6d3fb072d1d263a485dc83b71d1c0ed45058a0a4cc23e5c38311b11f0e1c186688cbf106c321865e8f7306ec91047b58ffe1ce23d7d06921b60da489c46af8d5e218a072c0190c8603923d6d12f0eee41ba2d5c7e30779039639c875101c9168639185ab0b4245aa3d3d06f282e44ba144c2890f3f41cc3bb91328f374734742479996b231dc68f4797833214ca25ccd6b1aae34446b384b91ab91e4e3918f6c8f2324e40fc478f906a1bea14ec6c50e560a7446c4069872e143403483a08f1b02c420082ca8393353c0e48cbc8f17093414281c3037e107413d4789991232cc1ef8b1c84f7070c0df827a84e33fbc13891148a731c1c29c4783815201821a6d2970c6a0d323bccfc71f3a2fbc7de448389060aea3b6cdd301f638221b8cfaf01f63faa1b2c76d06e20d9480d476da06e0d8c87547699f7a03ec7fa4763808200dc7c347618ffe1cda03ec07d0ebb03fc0808f7a8eb306341c8471785ea29f20b2c623055e0592354c5fb0235188e2fd816487b307cc35443d78c460f5c1ec8b4a87af0f7c1eb8d6884e34494138911c8d97353c6c98d9515921c5c6c042d99fea431c16c913683c7078c695462399fa33ac1f28b3087b30f645b4440789be3a1216ec96905ba101a136c6c50d96165a10bc0cd018a09b2067c215042e033a0a8c1510135) (ReplayFast.packedGroup 6 0x1184015439f8a6e353a139cbcb06222e52132c74b04c908c65b689db0d7603da0dbc3ab02e503de07b8a8e82e708d415540ed80421a1a015c0ed066600ac910802b0b5e03b40db8173280e128400c873b08f20ccc06582e705d218943be823107de2cec20d8273075246bc2378b811572013c23e88390d3a0622118c0ed00561df40b983e908de03741cf4173805603b41df846f08be05ca0c0c18115362a7c52886511525060611d82310786298c529818114a909061208cfc87c30d3c14e4173803216bc2ef84a1280e1c7c0b941b781da00ac0db8b1a873f128430e870c836f00ac15080ed0b81069656d8665036d02f600c9437016202f2076c39f01da00ac0d280c3019200648fc92210c6e173ca8f86dd07e60f849da439f81da00ac14d839f034a17b4173925703d62e040cd86dd08b6547a1cfc02b05420a6c076863b0b5e17cc0d2801911b20e7c237845f17022cf406e951f0dba138c2c18669006a076c37f84e107de0d4440e439f805617cc0d2801911b216bc14d80ed054218ec398846f08be2e0459e80dd2a3e1b7425284e709fa160c3c8813f10b20fba0d9ceeb0eee396a0d2c02b058a03b601580ed03661c1443182e7034a1f0420c85af23f24884a7981f10b9a09840e7918f0c8e465a0d2c1b301da0064015829b0c7616bc2f988d90baa06941f741b383660c821bbc2eb067650dc1cf41b381da006431d802b0bbe17cc46c846f0366031422f8019077e09b42a6867904a22ca42548172836f2b6c5b682fb05aa2a820d9c02b08de0a842ef83bf05d650dc22f869b02e712dc56d8b6d15ae1a8417d40ed864200ac14d80ed003218ec2d785f311b206940b982e707c60fba0b9c02b0c76006407685f311b205cc15082eb0b5e006414d81a505422db405f8aa107de23c456d8b3706ee145417d81ed13fa06dc25684b6834b0aec1a793f081db03b4190417388de00aa076c019005617cc150863b0b5e05cc1af841108360aec0d288fd04da10d48ef80ed0a190696208821502e60d7c01585f30542006431d826d102e06cc0d2843483670a8417580190c7616bc15d841b0e66098421a83a7036510460b9835f07dd05ce0b983e913b505ce0b989da873f02a42584173803200ac2f988d905421b1c37f802b003217cc46c8411016a085415085af0e6205cc05f839e8857127483d8c9f211d05ce69c8e1d00322364363837d25ba13cc05180a1103a1d6c0b94411803200ac2f988d90d8e0a8437f802b05420bac166854713fa11bc22f869b07f312dc3d343c3aa122b641fc8a4c87170e2c3eb422f8e2e08ba11dc23b14950e8e816915306d643821c5c76901f60d0e3bb8f9085ef0e8495f87cc85ab082c0db423d8d3a08f412942838a9e1f3211ec0fb0479094e7e794171f2908f67ef900b0506401a118cadf154a0604558422f953e2a6c5288b4d152506968ef850c82bf402407d8fd0827b2a4451c9011153503d62088eaa81db02fc130402b805605b2063c9b5045d01568eb85e9220100ae02a802b05ce044c26282e50556186c076861717ae0ccc25991d7021e0b34312877d085603d41f79189075a1f0c37980c7027a47ec0af869d091624bc24383111a9d057e144892f120904f619d8015004a057c21a82d4818f0efc29d84fd086a031c10440f58c6a0aac12683bf07d209a400e833b0bee1a443e6814101ea14dc25c40f58a2a199407a84d0818f031c9a38d5481db00ac02a82e505560b9c08984c50c36190c2598617044603b41f791890df6096c1d6881d099a13b421a823d19160c4467140ed8056015417282ab05ce044c262861b0c6a093425991d7021e088c1df883707d210ac28a80ed255e1f340a086b911e203d46c88d51293e2d6a07ac0f5027a0e8c40188750f6e32043cc413d9672036468f40f599720c446a540ed8c5a1cc427e85d903f21b92034c83122cd015619080bf00aa01a423a802b0c2e0b945eb832105560eac2a889db102e10d2034c05500560b942598069016227f4a1b86630efa47ec1d483f30556093441540698642015401582e505560934142806923121df427882e705ca206c0f681e5015234ac19d85f7257e2b6c4ed892f0d3901a6015805507d20b9415583330996206c076826880ab00ac172805508ea01a41d5854280d30154321802b0c2e0b9411183ef07ea0aec155825b231209b440e84ed108d0156321802b0c2e0b94111878f00d2150c22c84cb0c860b9c172822301ea015440c839712fe085409b813d015203ac1a3833a827b093414284cb026a206c9428080826f088c41a9517069206ca040c24d050a088c4fe848501021afc20e40f584460df40ae815509fa03ac12884b113fa121433140698446185c321878f09960b9c17283ef07ea0aec155825b23121ffc46c86b309da138427384dd00aa03ac12889fd103500ae07a82e900d204f4065802b055626d41df83c2805701a407a813d01960324061825305d200ac3f3824d050a12841998019020e0434216877d06861c3c1348397003e242409b402b84a61f9c07a813d003213b403484fd04a60df4126828509420ccc078835f05d20b342628107021a377403586dd00ae1df40b6826b07d21b9413986450b3200ac11894171f7904f607a81a500d2094c07a82e9027a1f9c126828506661df41a1870f04d20e5c00e801f00da))))) (q (q (q (ReplayFast.packedGroup 6 0x91e8b282472111054615d8150850f1184143434185321772152c015119506560ca8d2a851b05640a9802c8517040407f8f7e850f117c158418186e20602121c1310485098683094172225078e04481eb03c5090e95e86af06a908c688480ff1fd5083e41382ae82ff0ffc20e415187b20ee209cc269055501ce1ac83570272495a014d37b00e600a2047c151018a127420f4029805205fc0ad808e82ff00a44f88320805301cc047817f005216e43228613280e0ba410789db04864b142148adb01ee2db411892510232449a121c1410a7610a456d82fb01ee515c56b420f839e276c29d842915b60bec07b8c9716d9026e1268285013505fe4ed817f0052128404788ff1b7604c495e8e4f041e0b9c15e8321071a12aa107c2eb10c6026c3a78216834b4c9c154417f93b603be145834109b24032014c073011e00a417480ef096612dc19288190a02054c0bf4029811e03bc2598325097623fc0148131096e14040bfc321017e050400c815902fe11840754029834a03bc04784bb11fe2064173932123be00a2077c9db01de023c174881902822db421488f10ed906961b6832081df0c8420889db2212454c1b7906e811f0c840398019041e0ecc20d8479042a0d3c11c8237011e0c4c05f82a50c760aec13080ef08d611b4232845309d20abc884825b096e207446c835101d503be56b82fb16da2b6c28684cd034a0f3c03a810102fe051c52c408f846e0b9417482390836006429484fd0a3a493c14384ed26e6009409780ef011e096c12188cf07f22ca4214828c869f01cc23c834f085a0a2a247c2bb0b2e20d42f9825b08921772216c20f06250d3e23c807311fe083c47e804709560ecc039820f08f223fc023842d0a3a005447e801911b20d3c19d4479841e276a1d9c20f00e6276c56d8b6d15420bec4ca917d15c6164452c436d88d611b4158434186da0dbc81b420f80e608d44f88391041e12843be86c308f20d040ae82150766033c175833b0c2e0b6c3c14479846a01cc10789f108f20e42107c23500e600641078bd511b217cc247420f80e627c411a83910262050494286f502ba1d3425c82eb0586083c239808509022fdc15444b99a720c5406743b387660ebc38682a888f31284098823506ba11e4255848705d511e6250813106ba0ccc69c92dd05ce028c134930b08f20aa2107c41f049a083a257c2bb0b9512ae2e082b086cb0d94a6742a58462444205cc35901720d5a146d10b00320bac1b88237051a0a92247c25b055110b62f9825b05590c4e931831308532a9c5b6431399fa10a4189878907ca2c5a214d31b19d91046238939a878746ec6ca43a999160c4467d43a394c62b04526855715c90dce6878bb31aaa195c69942a5959e29642a08ac6845f40c4839837322b507b62248667095102ce0ca80b2833f009409f84df091d01ce015846b00e504de23482e908ce0aaa072c4a9095601b463a408188ca00aa039c3210786006401585b70c4a0efc040842908360fa4216805305d20b9414f80e5078e19141ec84f908ca114c0e7807306ee04dc1d490b100fa0e8c1174073a61646bc0f081ed033e0ea4039868681cb0e6c00c85b70c760aec27c846508a613a412880e5054a17743b288d906a203ac25b84110eda00cc858807d0e3a44f2216c08109c600aa214c081005612e41f74081849a0a1400c802b0b6e02041d283ad04b604dc274881c826f1bc43224081805610fc126828505260f0c2db83ef010213e423284e9026e191419984a10efa10a209bd421049a006431d8251026e12a4257806d0859020621f824d09f211940e78215010204de25b882a810316dc17594210c2e0e5c09b84a90f1a0202271c46d055512e62368172894b29bc322444d88d600aa15ac24d05260a1417582b511f90fe60ed881c8787140401542a583b6177440e420f85f62a845b6820f0b9100ae01580ab054a15b21bbc0190942501c38f84b686b7168439190830b3a41fa0d2c2fb16da2b5c1078693258d02ae22680aa81d703ac25740ab805602ac250856d034a0ddc1fc9381053e11c404683c307de106c1d4835b05d6276c3be804500c612dc29684a886b7069401583ef015612842b683770116021414f82e7057e0d6c012833a87f3022c042829f232e011c0988dbb071a0afc06282ea86ef02ac25081a5270200ac2b6829f06ee10d404689da86ef02ac25081a5270200ac2b6829f011a0f0c1bb82eb11fa03140a9838c86ef15b414f8471011a17d425489db096e22b20d2c02b0ada0a7c23880ab09420ccc046801907860b341af81a50b6a299c38f83f8834b00ac2b683e9053e023403a81a5072e0cbc1bb44818c2e121c737835c86ef0bec5508b6d0fda200c3db8be515b50696015856d07d2022c042829f01560f0c1be8471011a00640aa8523034a1f8425b848506ed04ee56d8b6d05f604ec5504331842a0cc42408286893b022c5de838c890f0af41a3838c81571134055448581d62354255444d817e15b2204c2eb017a12ac34d80b901d502ae01583c308e215b4055808d096e01d41df841081570214045808d003218ec32184a9095e10241ee81e5015603ac70e941b1e62152c46b81ca88130a6414f82eb06ee1c1415e838d0172066c2ee84090dc60d1c1f7408d811a15b2216d41b07ba46d2208cb6d05f62b6c9c88ad68787) (ReplayFast.packedGroup 6 0x10043e6827b05d50286a438173074215241aa8089849a0a1431c86850cfe07e444e87110705008e00480290c7218fc00c80230bf617bc341868108be19f444e815b09fa05740aa80eb01120c141a483c107e60e42044c2150cfa1a0434185df0a02050431c863f059a006404483f308360f04383826503e60de41e18aef125e10f45dd846317a102261c88165285a05e411440238a020024166815b02ba022496e80a3014234e410a80c700460fcc20d831b136a183a011c26b004606cc11940c78562061a044c00902b6145410a84ed02ba13f401485010c7218fc00c82eb0112106415e93bb0a463cdc06380ff06fa0fcc15d829d01ce097c20183ea81ff10641c8817f02c9031e02b814106be0b3413581730562096412683bf06fa031c1e18aef125e10f42e48baa818f0d6c129823d09ee08ac83e408985d6085400480290c720b34044818707e60e6c20d833b05b602a418d80c6811318e40b982b1049a0fa414282db286e0d540fa85330d0a132202dc0630bba1c1a023cce3023e33e2004c56d005217ec0048471176a1184045846d04d60b34312801900b6011c044813d053e0a641f781d108360f843d680ff0fae033c1d38435031104f602d80290bf6002423884d30116189409e82e905ce29d41b780a30816062209ec62500b602240048471064a08c2044d2630259011e2fd847109a6118404580850c7e006427e84ed054a011c2518b29105e1a3c254874d0661016e01485fb001211c42698bb508c2022c042863f0c4a0064464805b053e0a641f781d10b0e04f404480c501220d441c64089902634ac7ae81fd011204bc03e8044827b0a7c2308471011611b4042826b059a006414680c5032a10240fe8089016701f43d64089952e2ad456687df159d016e044805b00520024238846108da09ac16680b305d20c943a940b390263d74192807d2211022602d80290bf6002423884d308c2022c236808504d618e4166801909fa13b414684a3018a462c7ae848901660b9419285e100fb524c187824e80b72a5c55a8acd24a22b3a004c0290bf6002423284d3176a13a4229843f0a0213e4335862500b60efc1f7841b011204b403e82e9130a033a096c515037208ec09687df157606845c7412d87462b62044c0290cd617ec00484f90a0210fc229846509d22ed4269805b07de0efc0e782e90556462412d82590259016e13582b105d2073c02d82b91fd644347d79111220a00c42ce947e80b70064595926307ae39240af84a3125d002604480290bf6006412082e505d204f402d8009077e0a4c1f781e300fa05820f1c63f0c720aec342867f08b2083c2ee81d1041207ea004c24105d20b9411b80290bf609ac33581510012116488491031fd644441ec90c480130dc4881910d1f5e002488241518bf60abc31c863f00322cac931825b00fa1a1433f84c3078205e443b8150827b090417482e5011200a42fd86390c7e189400c86ed039e14ec09e829307de0aec1de820f09a6218c0f7807d03c507be03e81ee841f106c342867f08b2127a09ec0290482022417481cf0a7617ec31282af049a090c595820f096604f41b881e2827b2cac67e83710279090e01485fb055e0904172808905d2073c2a4853b046e18e431f86250032096c44e8359094e123c24484c3064a0ae40f181ee8483022401485fb0c7218fc166801905620aac1df83ef23120aec12d8259086a227409682090a1a1374a2a82888413153c2b885188303153c0ce804e825b10d400c8029113a18fc31c82bb0c4a02440e7853b09ce1acc37982092402338a048c0cd018a1eba044c091011204b41df82e90282060403e824082bf0a2c0af42418c4a2ad456687e5159d078e55a8a41159a2f8c5674181848204be671830f191504b604882e50052022415a84fd0bf60064342867f08b20fbc17486390c7e106c15d85ad093e157a044c09105d20b9427684fd028200a42fd86390c7e18941578089231604b4269847510c63a149438a8108ee04bc19282b9155a2ad45678ac906162b1a097c32505720902096c5fb0d0a19fc0f14089a49e20fc097812d01121014595818083c70abc12681e30976090a0f1c1e316560dc416f409189da00a42fd801905620aac0488bb509a60d5c24e889c812300a42fd82ab05620ad4173801901220a9425583ee812300a42fd82ab05620ad4261863505ce0efc1ad84ed09fa050413582cd0032069c3cb83ef231212ac04884cf0fb23f74834838b0619133e120823d0a26241c1878c908977096c0bc44ab855619fc34286390c7e096c1e08305067507be0f78a9a893b462435943dd9656442a0f9cc790f59067e28283dd106a03ac2bb81f3033d123e40980b286db0db4247850488f31b14395872f0f950986161826083df2a5454f81451525078613b81e083d307a448f404383de010a07ac03701e90ee611183b888bb4e1407743c3928a0f0a225c0ad0c4d101e2a4840688670fa42b6442d844a143a1a9c32506a5086610c88dc87631d1c1d843d387a61622214c10d08b9077621081dc8037088c00d43d98b5210ca0f0c671099d05e611281788087078402140238836008a1dcc0ad11c5086e01b821a876716bc2f9859686df03bc28e88fe86db0f643a24359860a218a1a0c5f308c20d021abc5f308ea176c1554355904e0aaa1a7c44b01d5)) (q (ReplayFast.packedGroup 6 0xf8c2cb409d8b461e82044c019166e495c9a183330b2d020e03081350895012653c8d27194d009604480a9003213f4012877b0e6a22c44d04025815203d42fd868b01ea17ec044804902620cbc22c8471098612cc13584ed09fa0504041866b077e46241558227107e1e6c0129219007e0dd422b80cf0ffa028c43a80a7013a3652053d2ff0231009606780250145027665e8a0b1b2636045ac809d1aed012607a8c5708b211c42fd808909da13f404180a9003226849e086b30b7e20bc1f780a70556012417940a7846e0a4c2d685dd077a165c053918e81eb020c1fa40eba4024782044c089010602a434585fb07e9039e49d80d28113022462b40e5809a0922044c0a908de268493880a908de020c07283f52782268413583ef08b211c4259866b077e006407380c5019a1f8c075850d01ea48a41de8293011200fa07ac199080e00b4181802081d7152429d80ce81cf020c07281cf0a76039a067c03f06a6033c6c48ac91b26353c6ca82070df20c8a073c03f06a61b2a072c46f01522684938808309660efc06980290391034e1a98cf91792364c6a7847f16b1027620b865b0139033e5ac8b5f24aa2d72041c08318ad031e01e8f74810702a4041847111e502ce21182d2810702a408d85fb134249c434584c301a605cc11a83e905e60bb452d80b301060acc31a82f7018e070c0df841d062a1e2a063c32f015217ec34584c309660fa41df833707f6161435c891d06e502ce1798a5b01060e5a047c08f161902a60048c56812316e4306408f98de31248088c6a81170c5c299408986b630cc58886ad059e21f2042c01300e7007c1a7403f825e2a5a011cf951fa60da47d54009803200240118073007e022431d80850d8a0eca042c479055101ce011803f011208d417482e5001218ec2da801900e60ecc15182970d4e492c3a08b2b08de0ae454b8aa3156a068c5564073811208d400c800900460b941748237007e022c35b808500ea18ec320846108e21ccc2da801904da140c36284eb06da01cc09d819f03da12da045c479055d00fe00480230c8200fa044c0230c820c82024c31f11f9008e024800900461ac203ec20702050126004835f0092008c2da84ff00fa15b411a8287059a0ddc3d3407d809211bc238852500460c82031c7470e9101260048023007f13fc0154023801213fc01186390cd600242da82cd003213ac28184fb00924e0412286a50ada09ac2fd8063010a022c230803f00fa02240478c65018a2324183408f92761e7a044c1cf12760c94138407da7021a8c2da824505d20a540e783b712760f72031c5fb00124e0401186250562059417282e9046e09340e78151050a04b414882b88093002427d850309d6008c31c82cd00320d7c364889d0bde15b4135823508220e3c15882a909a60214045825b09461204175920703da098416181d700fa028a012c769004a03ec3bc40259ef640047f1859f01e9008e0048503004600242da82452702046c2fd80250c4a006427f84fb07de018c02482ff03d63194902893a809309ac1df82cd00320a641498259009204b43d6810106863ef2031c5b504d60efc16686250032018c17f8c65025a45343cf8c2505d21d72031c2cd05320a4c14440498122073a012c02300121a1433f93e309e1008e08d85fb001216d400c86c9113a201c0118bb5004a0d040b940258532176c0124023823617ec011847102e5008e31c80090712130c011801906fe012427584fb072a1e5c1738ca50111012600c80090d92227408d82990bf61a141c186f30712130c25983e906fe0efc35a82cd0c4a13fc27d855500922aa449d828880931454144802902e2163c2eb4029a68e0682012c4ff08e9008e9058660801300243208028801300a4011847308e2134c0048639004a15b4042808b00c60e441cc82a9085a25a404782eb015a02a4126828502b6085402483af00c1023e1268285011e033c1d7831480c7008c00480250ada00a42398471176a118431f8625053207442398471176a134c06385870ada10cc1df808b010a09ac230846d059a00643e98397065e121c1a5943707420e3434d81810a7649cc0fe80b3159a018c5238aa5123a2aea031c0631569031e2b6808b010a006417582dd016a10cc230847108da00643e98397074237d418a834b0972121413d4025805218e40128008815f0fcc0b240a1861e2f9a01fc535094614c40578f370919008e00480290c72008c012c4370235008e00480290032008c1cc8397004a17ec2f7889d068a0fca012c0250012008c1cb8399005218e431f82cd00320fcc15d897f068a083c4da81d1113a114c22481f2804b00240118397005218e400c8173290e0934142802509f210fc229846509d2134c01f821509720bac024834712d20ffc20e802c80930b2c16d80a9009100fe26981730732521c1cb832f077e0d7c31c8625034e073c74282e7240e218c07280a104d600fc12781b10dde01f4564806380c62abc0a28ad88143028c03e80a08147253c56440a183924d1c08c403fa2ea40f48b9908922ee167401f40638ac621c44009365154500960048023290e05cc1cb802900c60d542618025069a0a0a012c24d050a1a1433f8229004a387419d4063801205cc1268285290e0e5c014863f003202842ea889d100e09741ab85d9062a1a14261806323f6) (q (ReplayFast.packedGroup 6 0x13c1c383e90a020d5202bc50108e9013e0108387009e536c08683e9004e015c29f84c703e9015e083810d00d60df400c802701961b74096802b05ce01bc12e850709ea028c1fc84a50851013e2378021020e04341c3837d07d20aac027853f083a08ca027c2ab020e0434035835f0032012c13580f1059a030c06586dd05da01c402b841d04ba17d419483b90a02050427684fd0a621cf449d806909ee094a022ca7b1aa5008e152802701e213f4235845f0116033c49d8022804300841628021008a0624024c027089901160c4802105420bb406480c30be617e400c829b0092013c39e8f290ec21ffc1f7853b0eca1d1c3f1806708d6011410180bd0401011615080cb059a0a6c13583bf004e117c06a8045258603840da920129d9035601380f10271019e06480c3020e043422d80ec809f012401080eb167a0a8417680c905360fbc02785f50c6a50dc10182be809f11ac15085f30bf209ac5c080cb0032009c22f804f1a5211f4067893b045d012601082a105da0acc06582cd0be617e400c829b0bbe09ac1df802701e20d7c1f483970a2a019c09e873d1e5214ec235846f17022cf426d82010a72117c06a951f0dba0d1c96188f7009204ea09ec2ed0be617e41cb80670196030c235846f1702136c2fb850c827735a46d38d471b4a1c2442040cf819e0f54123413987aa035208fc467022503ae237802081ab1fa43df842a8113192430a873a8043004c089808907de03ac01082ab004e032c04483a501a903ae08f808901d5047e010811f0112004c155822117020fbc8c4825904b61b740b784e111b215cc39e411f8112008415591890112004c0108027027210d43258027005604b41e3817d09f2080408f41398112004c01080270272035400c82ed05562e042ca85f504b2080436e816f250e13a423a411f819e047a09cc08907dd047e01380f107aa114c0a240898026009c1f4811f011204e410981510196153461893670e7a24c41ae41398026044c04483e90026008409d813d004e131c9c48138827b058c1f4835f004e03c40158453027a29dc96180e10b0224740abcb27192904ee044801300421cf41f4813a82a3084c0ab4089823e004c010808902a1055e7c681c682a3009c1f4835f01e20aac0898b81167a0eac0f48c7514ee00042b0813c827713e41aa408987d20efc0138173036e044c5c0813b05ce1284199812d04d20224820413b844a055c1af802701e204f48c284d0825f00042b0412d8b6e00aa08fc021072d020e27c8474802700840968edf002604b408f80830042009c1558931098e48ba096c013004210d408f802702bd004e01082ab025a0e5c1f4811f0106009c49884c704d2004c00e801f246e4a141ae91a923ae102a096c11f0dae020a08fc083014b009c04040838106029401082ab07d204ba041c0a507d204b4086810700420aac11082ed072e04d4041806f0db9029605280eb8042047a052c021025a03241558221077e0fbc8c4898504b210d42228cfd033a032ca2a80b50966338c01380a501d63a3a096c021025a04c61f482ab1fae04be00084b3011f0934047412d80420aac7eb811f8556009c8c480d5886a057a052cced023e341202dc4c50c3500860a8802105d20622010c021046a0622010c151052609ac010805b009a468c2be857b146e009c0008bb709ae061c59e8b81004e03c4314812f028e015c18e84750426304202dc021184e0544026823904d6087c14980cb01860b8c06a80a5059a2e0427c802701e213a4229827f0efa02fc245936b00b50296078812d184e1d8c0978b210872015c414802d0fe60cb461383bf01e218a401380a50262143440284df091504c629d920081ab1cf427c873d0a760b8c14980cb02b62c84149826b077e03c43148c270ec610e441487f3065a4804052c0270a410086010818880531f8c1f7402188ca054417180cb014a12cc14983bf0042009c078880500520e7a010c151014a013410f80c3021a041c1f786530dba116401040a5896605440268293077e1cf429d854d026228dc06a80a5004e03c4000818709ae000431481471706047c5c5413182a2030c149804d043e04ec09883ee8277054417180c31e520434083804d0526087c92b927b03360ec41f7845901d904c639e854d0a8e043408387e30852007c098813a82a3044c2328151004e00ac0c4415182a21cf41df8189046a05c20c4c027030105c610f8055022612cc013839f0052047c0b841878002009ca3841818002315411f8c6c82a306041df80010a7605420c0c235043e14ec02a83bf01a6044c02a84b3004e151c1cf93470c3205c60b88bb31686051c671417f890613920b8c027268e2ecc6a894e316850586000815f0ac237b208ec931098e04720afc00109ad05769da844e82b703c4096406980d241f20a8cc6b240231520a2d1751fa245bc106908882831514840413f90ae471a038c22100e200b209ed06f229e3f0c106913c8277261c34341318e8e1d3ca21931e825f04b409784f713d616948ae412f9f3a3f1c7d18fc90b8e14f2096c12d226d028e8d780a2825b44d47de90ad03c2431a067ccff060233e2011c0cf0046017c38580230eee13dc3f79090823313ac09f410380560bba07fc7470e9e4c7c284873681eb16a43c340cfa1ea42141b49170814f192c26387b48147) (ReplayFast.packedGroup 6 0x840f888d90ba20fcc1fa951f0a4d011e2d486c0802f0364023808308de005a041c24d050a1cb4398802705361ee200bc0470b5e1cb439880d9070600642a68027010624c448d80891602009c2d794eb011a0a5c089938904d205e41c8801702c1020e39880470b5e036412682850e5a0e0c00c8547011a009c16688d924ee09ac14b92e901ca044c5c082e70186495c2538b2b08ba117c2c183d509f21782023c0d9011a038407180470106159499c82b0808f0064396873101b20e0c07188d90c8618ec070808d004e131402382b107061b7c49c861e81cb058c3ac404780321cb439880d90706038c46c86430c76038402382350cbe098a023c4fd0032131407384b30a76039402340e7804e2cac49c83c081cb13141268285004e24e40c6836481c71cc407080d9049a0a143968383004e13f407194eb023a05e41c9836502bd038e2dc81bd01de000461f4089804e0222070c0d9049a0a140468021049a0a14070862d07e903861d683f281b30624370808d004e0364015802101ba04dc08740d9811a0abc153841f08de184206acfeb218a15ac88140cd8c8217c2063c0010eed03162d99276817b169c0008111076902e607e88af0f2a28ea01bc037017102ee29589fc817319c42cd8001043615bc70740a5853e15b203dc59b0bd622448ec4073853e0082016c439117a031a00fc0bd0d6a01ec039806d005a007c16680a5222e44a439f80b90196019c05d87db018a3ee47558335103e2084833800710a216ec072826b019a12cc22c911f0b8a017c760844706c213dc0e08cca819b448c345919102022b2a062c4710d16464457140bb9052223475586bd1f72419c238846127a6448c88f826b116902e6036802d00f6029488b8ff1007a007c39f8e9d00da029403d81a71fe2007c894802d222e0be489182cd017603ec94940a580da02e406280a5019619c457140c580f6007c88640bd80da273203dc073165601cc0368019083615344e6931f07a201ec12d826d01c602e40658312817301b44e68503103101ee10b918f077501ce2a6806d0e4d01c611a856c80db002404680090196015600c8054805b00b400480cb00da141c1408abd08d2475a036c02d0012032c40c402d89fe273200fc0d5139a03542a680710172007c8c78297046e0a8c00c85f3039e01ec17880730d6a02f41368153058200b4101806c8173035400f82f280e7007c06c8070803f006406a80cd018a153498f801f017201cc2d586cf07dd01ce05e86b500e2032c00c80d50a9a038411a93e500da0334073846f00e5039e2a680c500320a3463280190172031406688c9005a0a3408c40e1803e069403840b9803e03542a6931f0b62006403885f30ffe1a9c07082350542085c05c40e1803e00642d880710be61a9c2cb80d50a9a4f9406586b5017a0bb425e926b070a06941bf944d0326072c0f2846f095a01b625b8b6d15b6276c17d895115ad007e2d8801900e217cc06a854d27ca4c7c06280cd019602f414d829705da01b4353859724d612f41c2809b003e064c13481cb0632079423784ad096e0c4c884409b805a09641ae406d80e2035414b82ed053617cc2a693e5263e031406680cb017a05eca1082690bea007c036809b09620e3c26584b7135e276a06ccbb901ab002406580cf811a0b12060c747191d01c603880cb017a0c82038c0710b5e16cc1794071817a153440c918b231e05640a98071011a1f7400e858b0bf901c640c854d072a499c03840bd80321dec32088b103a5015e1508056814b311c2a685110ef6006447d40a3855215b203dc019157a032c03d408f821e0082045c26b0ad9021e010880f055501ee8eb88790ad901e63378e0e80071a54007800310a610e2012c027004901c600482f280df05a4037876b0416159c438885b277e22cc1e786d90cea264406c8867032201e42ce8c8c80df01ec1f3908a805f1a5c090802e80d74b542b64069992a0f2c58f406780ce092c6a7406784220caa030cae113b5015e14b82a302c9013e1b591e88097009c05440498ee20b52021c72917bd00a6010863c80471b84010c02100460b12010c023022606240138081004600a401082f31fae08e499f8055249e20fc02480ff0085012617885f502664cfc02a92ad23ae0fbc9da853901cd010e2d683ee8053008c08980010052008405284b3070e0fa404782aa8053008401183870261008e0108019009e010c0148b81167a008c024801703d203041464023808600a459e8b810536008402780190096008c00b81e9042603040e2842d04ae36f40438133062e17e41f784e50779008e021802905360084027826b0096032ca8081330a3a034417685f5059a2cf45c083ef077a1d5c07f82010045010e0278021004e00a402193eb00ae005c29f8213167a0aac6de9189025e22b40af4057809e010c9f58029003200840258027019604b401582ab0a52147428384f500ae176c13483f90efa1a32021c029009e00640108043002e14fc0608b3d03d20a32021c029009e008402580cb0a52147402b8043052608e41718057009614742948b3d003203c41f785ad02ba03fc0bf854f1276114c402404397020aac17685db0b2a17d43dd4029809e0064010804b020e0434425804300c20304014404f8312013c033829b0042030c59e80190a46117ca8f40678042)))) (q (q (ReplayFast.packedGroup 6 0x43a487390e1015601fc1c4873d0cde1a2c6cc40e381c60dec1c490eb014a01fc00184f921e203b423a40e386f60e24875800300fe2c8402080a506be474440f8829104a21343d8889b01c6139c87d90fd006e3ea2071c123121e15a48e587130a2e3262023c697008e1c549ea87670fea0f3436d850b02ce0f240ff804f0316108404c8fc701ee060c1fe87b301c606b204cc3c90a1607fc3fa804f03160f3434b8121043a010421080f707fa181c3e780590162170c34c405980b202643bf40f78db610540b38121043a0104210880b101a202440088b303be220444487f101be170c336860105fa197207ac18b27864b6447088c515d201640ef40f381fa1262077c66f0202147c1d590ac81db16748768fa721fe00cc080851f07564272074c45301d103ae149919a81071c8404140e995aa4502073d003035e4562072cfc51f4a1c8434b80838002020a05bcad5225501de3d887a50296004403b80b681c7170c9e540c5835e03147fa9005200605ac7f440dd8e4200ba06cc123027d031601c803300823df2058c7c711721fc204fc5a30b5244da04acfcb1f7a0f247d2405180a20a12043c0f5085d01ce06e807280070e1c001903500ff15b4052838900fe009c03980d9021d01fe2b6823518ad01e6171825480870a8490f402d85c60b449fc80732439000e0008389070e40dc1bd835f20361a5c00180a5005a40ac021903300f2409c03f867101061c8427c90308107168c07486c080f33e1c80d8697043a1d8c03c807f8bfe181c903901915520b8c16440798b4601fc03c902c80ff10842d1828f0ce2116481485c526a6020a021c003070e029400082a1243e4064303846b204e1d8c018846f205900c6339927e805b0e1c0528f8700060e2481b80010b461814016823505c640640188043204e119c81686730c5e223c3c08935092a11548144043870e02943b180031f0e00b411a803105c6406404f86050002328493f881f0cd646b415b82f5018a405a018d033006200dc813403188ca40cc338828f0c4a1a2c60f402d8c0a1094052800307120e1c81b837b20361a5c10e80010b4600b413582930542405c81986710f0900b630284251f0e01342d1923d244a409c8198763194249fc9f3881f0cd61c4c3e785e30085000e0528002800b108c03f4003870e000c016902680070e1c7ec8003203202547c38389206e00042d180fb0701000e1c38fd91f0e00b4813800507120e1c81b837b203600042d1835f01f6000c3f5902a800703ec34b8031121640c415985a308ee188405880871d1640bc0018380805b0e241c3903709f240c4312873d0e423f647c380fb159e044c233845120662b548144005870e3f647c38031071240dc1bd901b0d2e38bc71980010b460d7c485802d103e20a43fa87a5067e003c0928005024e4c4407980f90f91038636092911d55035625a9092819b048434b814c815b01a42ac40878dfa021a001c5a90005020e2cf83608103066c3044015804e005201ac87923ad005e013801705e5007611a802701962ee400bc2eb002b0054325856d002e007400a83670821007638c806a802f005430b812d0c890056009808d002a00d430b82c7003a4fd448d8f43098e16e4134889f00420ab200ac0352602185c16380ad2896045444f8015266e4fd400b405b811a043a01ac08d010602042da8223019a1cac3978f4305ca0b9c089810f037623640f8803500b60a9a066c5930101020e040808305ce047c01540818b6a3d0c172808101160ac430b80cd17ad020617380810225020e2da8f42802718ec00480d50026020c36786c500320ecc1fa401381aa004c320802b0012023495180e107e9004e004808d01c60ba4009801908f20aaa071c0090c8200ac04684ff011d0356004808d01c6260407280d501ce107a06ac00901ca023406a82e70589035600480e301ca0c94046898101aa0ba415380e7801211e404140d5811a03c4166811305d6119c14b909f218a0bd406a40e580120234071826b01e20b3422182b105d2044c1928faf221a3fac06884652205038e320816c81c300243678012818b0a8406240d18b3e034206cc2e90026192a068c4f700160e02063c0c7159d033e07e86d2818f330c1878d54815f015c9bd40aba1d21c8487240a79a7e3d3c571406989fa02ac775808b00d2031c72d4069814e140c3aa874d0e7201a49bd80f705d23bf478787211e1101a671380ab050a09340788069015e0efca7e8de0815f3bac1428e951e063b344db8339053e374a034c0b5015609bc0688ecd1c4e0a14758839d00d20bd474a4069883601a464940ab8ada02ac20d83ef070e11ac142824d09c502ae2368285049a11ac15740a78ebe1d34048804b80961a22048c5fb050a093420d8473015d022620d80611d99021e0c7881080c700841fa402988ca143200bc0210561004e00c8083002e023401380890052018c04385b901223454053874d0025021e031808901060234043863c80c700a40448083004e119405540298112005c041808d004e03740108d15005202ac321825100320fcc229850107ea25fc380819700c62362014c08d01ba00a4044c18901060ba404682b10dc1020e00b8189019e030c064808300320ba431d82cd0dc209ac1d984a7058611ac3a9408383b6006404680270056115423380dd167a) (ReplayFast.packedGroup 6 0x19bc012862b0dd201e2011c00706be000c0148039005a00bc02180b300660484011912d08b244ac211805f1dae2ba42498635218d008e1af8003005200e4017807f013e010c0598697043a109430280ab0f9d0046002802f06be000c014803900fe027c01980cc800b0014389802f06be000c0148039005a010c05981af2266069c019854f09ce145c06c9130800b010c38d8713005e0d7c00180a5005200e401680b3035e44cc0d481a71dd60e240ba80050f3a210c0089135004a44bc011854f09ce02ec28b91310926398c427882d1dae04a2012cee901fa19bc45784c1097e431c8d38493092e18d48964011800601fc017809f06be00a400288a327aa00e4016804301661c6c38981af226606a40d581a71dda00cc090821d0712177c15085b308be44ac211805f08de44bc01288330ff200441e68093016100962ef8eed0a9e139c0128517226249dc09590ad0162126c5614005805e0d7c0018029007201fc04f804301660dec1c48387000a4f544528851008e19ec150845f08de009489789b90f7a29dc2c04047800600a43fa83cd0736001c02187150e360d7c01c802f00fe027c0598697043a0efc02390ad01d644ac21193df0b8a1f3c3008326808f09f42094005800600a43fa804f07ee0f341cd8781234a00bc1af80a5007200b403f809f008602cc0ba87150e3606a40d58eed0d2e00cc090821d0db6001489a8047225603ac36890ad00ba0fc40a18edb225a1164a1b912f0172431a023c00708463b5c2e280df0f9e180434c4005800600a43fa83cd0db600bc1af803900fe027c02180b30e2a1c6c7748eed0d2e08741df85df08be233473f912b0c020012021c02f005a00e4014807f00060d7c89b88bb226e10847838f0b013e1a5c019812123a2514c375881f02ee05d43fb80870fea1d9c07a804e805f00b405a8003007200a4090807f06be00bc27c846501ce454400080f2805f11942d1802d016a000c01c803300520e1c1af802f09f2103406e914c805f11ac0168039014a01fc1c480fd005e01cc3458c27159500be27c8003005a0d7c01c80fd0b7a014c06b82cd013a11ac07480e2805b00e403f8003005a00bc021846b22b9010e019859d08ca114c8a88491228900be03f802d20063c1c78580290d2e000c01c8033024208741af9137013e1084017915d01c23aac1e4850b0fee1d9c40f81a702ee05d437387f5009a013c34f90d303160164909860b0b860772017c07f005a44dc8018f0b007200a4001835f0bbe010c86984210d2e00cc090821d0792142c8e887f7010e05dc40f87670fea01641e6804f031602c2016c02f08de0d7c0018029007200bc55c804708d600bc2d982a1005a069c01c8389018a0262017c02d034e0d7c017809509d213e422980e301063fec0008ffd1ffe19bc23d408380fe0e2439e80290d2e000c01c803306be01343458c2701ca43348a68607010503962d180e509224502072c7211b31038e03f83890e7a455c390868b184e366204ac465005f00b40d385a300521a5c01c800306be02cc89a8099012a00bc8978003007200cc07740958c0e0252059c6970066242c0238eff09aa139c77c40999fea0134863402f8b4600cc55c8047005e44d2023c5a30d2e00cc04391d10fee1c6c38a881f01322082017d12b092244ba016c35f000602940148039006600b430380b301c600bc02385a30d2e114c89a912f0cde000c01c803300520484052835f2462053c1cd87ab01d6214485686d126bd00be2d186970242087423a84f9005e053c39091570f520394a07914081c711ac07140e58846109c8a084ef227d038e2d982a1016600b402380390712031622f912f020219cc8958309215a009493b40b388de11942d1802d0c0e011c0148697012902ae2e28128812b44d401c8029043a0a3c3388459016644aa023c0290792000a016c02900060f242d18003007200cc014812106be00bc0a787210f521fd402783f7008e025401684f91ffd025627c90ce808f3fd401690c68083117c89a4039814a01fc7e48029014a000c1bd8389070e0d7c7e586970b4601040238fc50e42234445187f5009e0fdc01c802d1f46181c07286730ce23f0c2338fc680733dec93a8039005d011e27c8041871202947e585a300521a5c6ea800306f60e1c1af83bf1f7a025432691d10a16010440f8825104207fc38d87f511360f3402385df237901060208086809b0134171939c805b0e2401640798ade179a016c079005900a6052837b1f4a00a423580ab06f6436a055c02908be02aa05dc025099502ae07681a706f60e2487580030066038c2d18439104a226c40f884d00fe0d7c86e80bb21c6048c2b4890f0a2e1c4c2a780aa81770dec1c490eb000600cc07185a3087220a43d284310052029403f835f01ee03147f490e508de43843ba88af21be02ec86040f780520dec001803301c60a8407b40ed86f60e24875800301c6168c1af8033087220a43d891cb00520a8403f838701da03de2ae8043059a4304303803108de4382076d0e309ce43ac39e81cf21ca1c845e740e386f601fc87440298052038c1bd838921d6029403f800321ce3e9427c80ed0b8a116486e40eda1b600cc87485a322f610e2014c0e306f60e24875807f070e1cf405584b3005213346cd8d9516be0f3c6c340e387120dec071807f21d6)) (q (ReplayFast.packedGroup 6 0x1c0538045030215b4389876700020e7c033800f168600445d981a1040a034c438886f046a483c5dc80b5256634cc1e98d0f07d2005463385b10885005611a89e7016a032406192b30fc634cc25e84ae8023001c0c080a70196023402a400f800e0e7c05380450302002c1f2948b04e6032c9a384b300d500366c183111971002e00394a08003001c0058713094218940538181001a338c19293810c66003c5d980cb0426001c6a88ca90caa029c078856d04d600041cf8067011a099c089808f1f764b0c7f987d508ca034488c400f99c6001c5a180452a2a0e7a006c0070016029c3898aff002a189402281810ada0e7c5a1801d176607fc11a8767040a19444388d33002e02041e986dd1a1e09641f48b46801718943898007014e01140c0856d073e019c3ef83a9003a002c1888b5b07ca1342005cb1f17122e52004c0350399001e01381d518ae19ac00c856d017e000400789e513d232a455a8b43039217ec004800d0d16002c25984c3018e424c6a4886d107a1b34220800714e6338c32c8235065234cc00885dd0092096c6874007801e32a42b685fb004e315c004868b09662d0c0e481d5212621cc32780bf0cd60064006800b018e2ad406d800700fa01d46a5806f077e14941924007801e15b42fd802718ae002434584b3168607240ea909310e222cc05f8019001a002c0638771016a2ee401f80071a95003e0138c57001e188c004802703aa0f9434581c909664d1a008c2f314b612f42cb86c90692175496e8002801f2c7c1878a40801b009c2fd80092781002e00286410ef60614344400380060e5a003c3df0291000e0018392800b002c0028285049a15b400384e2801715b4002846b000a002c11a93e3050a093423682ae801700142de8053050a09340fb81e7247a468c001800b011a045c23382ae80170014142824d0ebe1d349bd800d25be11a4157400788d6001600580b500d237d4002800327c5001600285df050a0934003800f0b1a4dec2bc82ae801f001c00580b500d237d413780050bbe1d7c3a6841b05d21a2455082851d9a0e747584007801602d40348df5000a009c00382e900e20042003c0270016001c00080050bbe0a14126858d00520abc748810b05ea3b6433b8c368017002c007808d0045004620d8ecd1e1219c41e2400f802200946d9800e804b0094005c41b00160fba007c0050bbe1d7c3a68689014d002e01680a506be00ac0538419002250dc1598001000a3bac14280f1002a00bc338800b1bf602f4207400b800a19c420c9437050a09e40008eeb0b3e108401e852f1cce0ed401d822d0fa2002c00785ff043100be70a8e770ba63d42016c0050bbe0a14126810f27c6000c0158542802300b400883bf004900b6017802d1d2100be0088005050a09e417a802d0046381472b846103b2019476a402d802200ac081805b26f500ae00285df0ebe1d340254025800a177c142824d014500460088023011a0092014c00115e90096008856d004a4dec11a937b000a0a1413c85c7083600240308ee11d223814338807a804b004401180050bbe15e2011c0050bbe0a1412682af02ca043c1904011800a3bac052810f0022372401b80a91d49004614282f50022000c77580050b3e0a1417885b90056518c33582d71ba5004600285df1dd61634704829f1ba603ec0284005800a3c0c74a8023000f02d40348b92800b0a1417a800700223c0c7848005004a0ba402d86a9064208d40444025800230ba003c00705660a146fa8001016a0bac4bc4007856601a4003800105d625e4142400780d237fc7818eb1000a016c0038ecc8047016c04880a680230acc312801100d20bc4011801100d23bac0458e0905c2396a008ceeb002237d41428b99235a1f441da8e5a802300440028f028023189415982850836004417a8025016a09bc7188ecd1d620e741b18c8680233c0c14282f50002004404683db185e08d45f54011802208d408d402585e2008e781805b002302bc2c64007850a106c13a839d1542015c5ff80a114d10016150841b07da000e00283890006457c008913900fe458401b80388007000403f8389000a458400891390b4a000c01c8033005204841af83bf08be451c02f8023103e208441180070fea2114449846f22a600c43398101098218c427b856f0aea1804301876b04ee4f74193833c804748d489c401180fe0e24002916108a600442cd846b22bd00461c48005228e00e41c48005000600cc235846522be12448a9400586be000c0148039005e010c0598011226a117c1af8003005200e4016802f00fe010c059912b0046004489a8005006604841bd85f500be108c05a82d9218e2ba43ce8f270049008e1af8003005200e4016802f008602cc0089135000a00cc090821d225a109404b807710763b6c011912b092a0096237912e804700bc1af8003005200e402180b3008200461af8003005200e4016802f00fe027c02180b300660044897866f019e42b424883ab2255004622c80b6800b00bc1af8003005200e4016807f013e010c05986970066048410e80050d82228c45587f50f46013c1fb8011226a117c237912b225e108c02f88af0efe431c04b943722590046002807f005e027c014869706be000c00886c1114e224c4528851115621243d188a3007200b402180b302ea06bc0d48023225e) (q (ReplayFast.packedGroup 3 0x41408487c5026a000a008c00f000e055a000c00f0002001c3fd8d98801f001c6a880a7073e15b405f8045001e0c9400988b7087600140038d510ada02fc02280a700020e7c0078ce3064a004c45b80110cee35540c0808d0ede2d0c35a8063003e2ecc0a3872480233544008855a80272d0c43a885d01aa424c6a484b314ee11042f240118db2352a007c0070302029c2b682350002355400b80c9073e154c0228d510ede32a432a84171686279c05f808d00260bb400782c31a1e012436d84b30cee4b0c73f8b8111f20214379801a801f00046aa80070302004c053856d046a005c06180c913ce0c6436780c08003) (ReplayFast.packedGroup 2 0x3800f001a000400580a7008a06042b6800504e6155c1d482350d9e000c00c8017290e0fa406480c302aa02b45ea8c670722026c15340058196084c2a6806d267e0022001c00500220004007800b000e01143b980a7030215b411a86cf002e030c001802105620a9c2ef824d1199000e0028019015a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35227 : (runProg 6 (evenMask 217) (s35227,get4 s35227 0) p35227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h30 h38 h87 h88 h94 h96 h100 h102 h106 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35227 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R (R Z6989 u30 30) u94 94),(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R Z4552 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1491,(R (R Z5238 u38 38) u102 102),Z1491,Z1491⟩,⟨(R u49 Z2701 49),Z6044,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z173,Z3774,Z7255,Z173⟩,⟨(R u24 Z982 24),(R (R Z4802 u87 87) u96 96),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z1896 u38 38),(R Z5415 u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2896,(R (R Z6252 u30 30) u94 94),Z2896,Z2896⟩⟩,⟨⟨(R u24 Z372 24),(R Z4044 u124 124),Z7631,(R u24 Z372 24)⟩,⟨(R u24 Z1183 24),(R Z4934 u76 76),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5574 u107 107),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3152 127),(R (R Z6520 u30 30) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4266,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1322,Z5076,Z1322,Z1322⟩,⟨(R u113 Z2528 113),(R (R (R (R Z5803 u38 38) u102 102) u107 107) u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,Z6731,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3633,Z7100,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4696 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5283 u38 38) u102 102) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2745 113),Z6108,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,Z7333,(R u65 Z221 65)⟩,⟨Z1011,(R Z4827 u96 96),Z1011,Z1011⟩,⟨Z1996,(R (R Z5443 u87 87) u96 96),Z1996,Z1996⟩,⟨(R u49 Z2932 49),Z6328,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4088 u38 38) u76 76) u102 102),Z7670,(R u1 Z414 1)⟩,⟨(R u24 Z1199 24),(R (R Z4958 u76 76) u87 87),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2312,(R (R Z5622 u38 38) u102 102),Z2312,Z2312⟩,⟨Z3194,Z6546,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4325 u87 87) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1364,(R (R Z5106 u38 38) u102 102),Z1364,Z1364⟩,⟨(R u49 Z2545 49),(R (R Z5857 u107 107) u112 112),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3376,Z6776,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3686,Z7171,(R u1 Z44 1)⟩,⟨Z907,(R (R (R Z4742 u38 38) u76 76) u102 102),Z907,Z907⟩,⟨Z1765,(R Z5336 u112 112),Z1765,Z1765⟩,⟨Z2794,Z6144,Z2794,Z2794⟩⟩,⟨⟨Z275,Z3874,(R (R Z7412 u30 30) u94 94),Z275⟩,⟨Z1059,(R Z4858 u96 96),Z1059,Z1059⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R (R (R Z5479 u38 38) u87 87) u102 102) u124 124),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R Z2990 u42 42),Z6426,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z459,Z4138,(R (R Z7701 u30 30) u94 94),Z459⟩,⟨Z1262,(R (R (R Z4993 u38 38) u76 76) u102 102),Z1262,Z1262⟩,⟨Z2358,(R (R Z5675 u38 38) u102 102),Z2358,Z2358⟩,⟨(R u63 Z3237 63),Z6596,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z708,(R Z4400 u107 107),Z708,Z708⟩,⟨Z1395,(R Z5147 u96 96),Z1395,Z1395⟩,⟨Z2594,Z5960,Z2594,Z2594⟩,⟨Z3454,(R (R Z6831 u30 30) u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3739,Z7231,(R u1 Z101 1)⟩,⟨(R Z964 u87 87),(R Z4766 u124 124),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5371 u96 96) u124 124),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u127 Z2837 127),Z6196,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z3976 u76 76),(R (R Z7581 u30 30) u94 94),(R u15 Z318 15)⟩,⟨Z1095,(R Z4901 u124 124),Z1095,Z1095⟩,⟨(R u106 Z2119 106),(R (R Z5523 u38 38) u102 102),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3057 127),Z6486,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,Z4204,(R (R Z7732 u30 30) u94 94),Z512⟩,⟨Z1290,(R (R Z5047 u76 76) u112 112),Z1290,Z1290⟩,⟨(R Z2476 u44 44),(R (R Z5742 u96 96) u107 107),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3262 127),Z6646,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4496,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1411,(R Z5204 u112 112),Z1411,Z1411⟩,⟨Z2652,Z5998,Z2652,Z2652⟩,⟨Z3501,Z6914,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3591,Z7018,(R u1 Z7 1)⟩,⟨(R u15 Z764 15),(R (R Z4604 u38 38) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1496 u94 94),(R (R Z5249 u38 38) u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2712 49),(R (R Z6058 u30 30) u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3797,Z7274,(R u100 Z180 100)⟩,⟨Z986,(R (R Z4809 u87 87) u112 112),Z986,Z986⟩,⟨(R Z1918 u102 102),(R (R Z5420 u87 87) u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2907 u88 88),Z6280,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z390,(R Z4058 u76 76),(R (R Z7636 u30 30) u94 94),Z390⟩,⟨(R u24 Z1187 24),(R Z4940 u76 76),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u106 Z2181 106),Z5585,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3163 127),(R (R Z6526 u30 30) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4278 u38 38) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1329,Z5083,Z1329,Z1329⟩,⟨(R u113 Z2532 113),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,Z6747,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R (R Z7119 u30 30) u94 94),(R u65 Z30 65)⟩,⟨Z875,(R (R Z4716 u112 112) u124 124),Z875,Z875⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5313 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2768,Z6120,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z232 65),Z3847,Z7340,(R u65 Z232 65)⟩,⟨(R Z1018 u88 88),(R Z4836 u124 124),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2024,(R (R (R (R Z5455 u38 38) u87 87) u96 96) u102 102),Z2024,Z2024⟩,⟨(R u113 Z2952 113),Z6346,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4104 u76 76),Z7685,(R u1 Z424 1)⟩,⟨(R u24 Z1203 24),(R (R Z4965 u76 76) u87 87),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2319,(R Z5640 u107 107),Z2319,Z2319⟩,⟨(R Z3203 u30 30),Z6562,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z676,(R (R (R Z4336 u38 38) u87 87) u102 102),Z676,Z676⟩,⟨Z1371,(R (R Z5118 u38 38) u102 102),Z1371,Z1371⟩,⟨(R u49 Z2549 49),(R Z5870 u112 112),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3412,Z6812,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3694,Z7181,(R u65 Z64 65)⟩,⟨Z914,(R Z4748 u76 76),Z914,Z914⟩,⟨(R u100 Z1797 100),(R (R Z5343 u38 38) u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2802 u102 102),Z6164,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z285,Z3880,(R (R Z7435 u30 30) u94 94),Z285⟩,⟨Z1074,(R (R (R Z4872 u38 38) u102 102) u112 112),Z1074,Z1074⟩,⟨(R u100 Z2075 100),(R (R (R Z5495 u87 87) u107 107) u112 112),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u106 Z3001 106),Z6444,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z473,(R Z4148 u96 96),(R (R Z7709 u30 30) u94 94),Z473⟩,⟨Z1268,(R (R Z5007 u76 76) u96 96),Z1268,Z1268⟩,⟨(R u106 Z2381 106),(R (R (R Z5717 u38 38) u96 96) u102 102),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3250 127),Z6604,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z719,Z4420,Z719,Z719⟩,⟨Z1399,(R (R (R Z5161 u38 38) u102 102) u112 112),Z1399,Z1399⟩,⟨(R u49 Z2610 49),Z5970,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3462,(R (R Z6837 u30 30) u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3749,(R (R Z7238 u30 30) u94 94),(R u65 Z117 65)⟩,⟨(R Z969 u87 87),Z4771,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u100 Z1857 100),(R (R Z5385 u38 38) u102 102),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2855 u87 87),Z6204,(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨(R u79 Z335 79),Z3994,(R (R Z7586 u30 30) u94 94),(R u79 Z335 79)⟩,⟨Z1121,(R (R Z4906 u76 76) u87 87),Z1121,Z1121⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5537 u96 96),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3082,(R (R Z6493 u30 30) u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z519 15),(R Z4211 u96 96),Z7765,(R u15 Z519 15)⟩,⟨Z1297,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1297,Z1297⟩,⟨(R u49 Z2509 49),(R (R (R Z5748 u96 96) u112 112) u124 124),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),Z6670,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1422,(R (R Z5211 u87 87) u96 96),Z1422,Z1422⟩,⟨Z2669,Z6008,Z2669,Z2669⟩,⟨Z3519,(R (R Z6960 u30 30) u94 94),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,Z7044,(R u1 Z18 1)⟩,⟨(R u15 Z768 15),(R (R Z4610 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5265 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2727 113),Z6072,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z194,Z3811,Z7288,Z194⟩,⟨Z990,Z4813,Z990,Z990⟩,⟨Z1923,(R Z5430 u87 87),Z1923,Z1923⟩,⟨(R Z2911 u88 88),Z6302,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z401,(R (R Z4064 u76 76) u87 87),(R (R Z7642 u30 30) u94 94),Z401⟩,⟨(R u24 Z1191 24),(R Z4949 u76 76),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2204,(R (R Z5604 u96 96) u112 112),Z2204,Z2204⟩,⟨Z3175,(R (R Z6532 u30 30) u94 94),Z3175,Z3175⟩⟩,⟨⟨Z643,(R Z4297 u112 112),Z643,Z643⟩,⟨(R Z1336 u94 94),(R Z5089 u87 87),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u113 Z2536 113),(R (R (R Z5811 u38 38) u102 102) u112 112),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3351,(R (R Z6753 u30 30) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R (R Z7124 u30 30) u94 94),(R u1 Z36 1)⟩,⟨Z888,(R Z4733 u76 76),Z888,Z888⟩,⟨Z1712,(R Z5319 u87 87),Z1712,Z1712⟩,⟨(R Z2777 u38 38),(R (R Z6126 u30 30) u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R (R Z7346 u30 30) u94 94),(R u65 Z239 65)⟩,⟨(R Z1022 u88 88),(R Z4845 u112 112),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2029,(R (R Z5461 u87 87) u96 96),Z2029,Z2029⟩,⟨(R u113 Z2958 113),(R (R Z6406 u30 30) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4120 u76 76),(R (R Z7691 u30 30) u94 94),(R u65 Z440 65)⟩,⟨Z1236,(R (R Z4975 u76 76) u112 112),Z1236,Z1236⟩,⟨Z2342,Z5651,Z2342,Z2342⟩,⟨Z3217,Z6572,Z3217,Z3217⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4364 u87 87) u124 124),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1382,(R (R Z5129 u38 38) u102 102),Z1382,Z1382⟩,⟨(R u113 Z2569 113),Z5886,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3420,Z6819,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3701,(R (R Z7216 u30 30) u94 94),(R u65 Z69 65)⟩,⟨Z935,Z4754,Z935,Z935⟩,⟨(R u100 Z1845 100),(R Z5352 u96 96),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2806,Z6176,Z2806,Z2806⟩⟩,⟨⟨(R Z296 u102 102),Z3885,(R (R Z7441 u30 30) u94 94),(R Z296 u102 102)⟩,⟨(R u24 Z1079 24),(R Z4879 u112 112),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2096,(R (R Z5505 u87 87) u112 112),Z2096,Z2096⟩,⟨(R u106 Z3011 106),Z6454,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z491,(R Z4176 u112 112),(R (R Z7716 u30 30) u94 94),Z491⟩,⟨Z1277,(R (R Z5011 u76 76) u96 96),Z1277,Z1277⟩,⟨Z2401,(R (R (R Z5722 u38 38) u96 96) u102 102),Z2401,Z2401⟩,⟨(R u127 Z3254 127),Z6622,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4427 u96 96),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1403,(R (R Z5179 u107 107) u112 112),Z1403,Z1403⟩,⟨(R u113 Z2624 113),Z5984,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3488,Z6865,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R (R Z7242 u30 30) u94 94),(R u65 Z130 65)⟩,⟨Z973,(R Z4784 u87 87),Z973,Z973⟩,⟨(R u108 (R u100 Z1862 100) 108),(R (R Z5389 u38 38) u102 102),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u24 Z2872 24),Z6212,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z353,(R Z4008 u96 96),Z7594,Z353⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z4917 u76 76) u112 112),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u106 Z2168 106),(R Z5541 u96 96),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z3096 u44 44),(R (R Z6498 u30 30) u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4238 u112 112),Z7793,(R u79 Z555 79)⟩,⟨Z1304,(R Z5058 u87 87),Z1304,Z1304⟩,⟨(R u49 Z2515 49),(R (R Z5752 u96 96) u124 124),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),Z6710,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4536 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1444 u76 76) u124 124),(R Z5219 u87 87),(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,⟨Z2680,Z6022,Z2680,Z2680⟩,⟨Z3547,Z6980,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,(R (R Z7071 u30 30) u94 94),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4632,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5279 u38 38) u102 102) u107 107),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2738 113),Z6098,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3817,(R (R Z7296 u30 30) u94 94),(R u1 Z206 1)⟩,⟨Z1004,(R Z4820 u107 107),Z1004,Z1004⟩,⟨Z1983,(R (R Z5439 u87 87) u112 112),Z1983,Z1983⟩,⟨(R u49 Z2926 49),Z6310,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4079 u76 76) u96 96),Z7651,(R Z405 u88 88)⟩,⟨(R u24 Z1195 24),(R (R Z4953 u76 76) u87 87),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2300,(R (R Z5617 u38 38) u102 102),Z2300,Z2300⟩,⟨Z3185,Z6538,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z648 79),(R Z4306 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1340 u94 94),(R (R Z5098 u87 87) u112 112),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2541,(R (R Z5815 u38 38) u102 102),Z2541,Z2541⟩,⟨Z3357,Z6763,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,Z7136,(R u1 Z40 1)⟩,⟨Z903,(R Z4737 u76 76),Z903,Z903⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5325 u87 87) u124 124),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2783,Z6132,Z2783,Z2783⟩⟩,⟨⟨(R Z270 u38 38),Z3864,(R (R Z7352 u30 30) u94 94),(R Z270 u38 38)⟩,⟨Z1048,(R (R Z4853 u96 96) u107 107),Z1048,Z1048⟩,⟨Z2040,(R (R (R (R Z5475 u38 38) u87 87) u102 102) u107 107),Z2040,Z2040⟩,⟨Z2976,Z6414,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z449 65),Z4128,(R (R Z7696 u30 30) u94 94),(R u65 Z449 65)⟩,⟨Z1251,(R (R (R Z4982 u38 38) u76 76) u102 102),Z1251,Z1251⟩,⟨Z2347,(R (R Z5661 u96 96) u124 124),Z2347,Z2347⟩,⟨(R Z3226 u94 94),Z6586,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4380 u96 96),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1390,(R Z5143 u96 96),Z1390,Z1390⟩,⟨(R u113 Z2574 113),Z5930,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3439,Z6827,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,Z7224,(R u1 Z89 1)⟩,⟨Z951,(R (R Z4759 u38 38) u102 102),Z951,Z951⟩,⟨(R u108 (R u100 Z1849 100) 108),(R (R Z5367 u96 96) u107 107),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u63 Z2824 63),Z6188,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z300,Z3918,(R (R Z7567 u30 30) u94 94),Z300⟩,⟨Z1086,(R Z4893 u107 107),Z1086,Z1086⟩,⟨(R Z2107 u42 42),(R Z5510 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3024 63),Z6466,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4188,(R (R Z7728 u30 30) u94 94),(R u106 Z503 106)⟩,⟨Z1285,(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),Z1285,Z1285⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5730 u96 96) u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3258 127),Z6630,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4470 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1407,(R Z5193 u87 87),Z1407,Z1407⟩,⟨(R u113 Z2635 113),Z5990,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,(R (R Z6890 u30 30) u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z152,Z3764,(R (R Z7247 u30 30) u94 94),Z152⟩,⟨(R u24 Z977 24),Z4796,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1886,(R Z5407 u107 107),Z1886,Z1886⟩,⟨(R u24 Z2879 24),Z6228,(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨Z364,Z4032,Z7617,Z364⟩,⟨(R u24 Z1135 24),(R Z4924 u76 76),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R (R (R Z5555 u38 38) u102 102) u112 112),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u63 Z3127 63),(R (R Z6511 u30 30) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z579,(R Z4256 u87 87),Z7852,Z579⟩,⟨(R Z1314 u30 30),(R Z5069 u112 112),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u49 Z2524 49),(R (R Z5793 u38 38) u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3274 63),Z6719,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4540 u96 96) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1465,(R Z5224 u96 96),Z1465,Z1465⟩,⟨(R u100 Z2689 100),Z6032,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3561,(R (R Z6984 u30 30) u94 94),Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3578,(R (R Z6990 u30 30) u94 94),(R u1 Z4 1)⟩,⟨(R u15 Z761 15),(R (R Z4592 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1493,Z5244,Z1493,Z1493⟩,⟨(R u49 Z2705 49),Z6052,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3793,Z7256,(R u100 Z174 100)⟩,⟨(R u24 Z983 24),(R (R (R Z4804 u38 38) u87 87) u102 102),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1911,Z5416,Z1911,Z1911⟩,⟨Z2897,Z6256,Z2897,Z2897⟩⟩,⟨⟨Z375,(R Z4050 u76 76),(R (R Z7633 u30 30) u94 94),Z375⟩,⟨(R u24 Z1184 24),(R (R Z4935 u76 76) u124 124),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5577 u112 112),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3153 127),(R (R Z6522 u30 30) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4268,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1323,(R Z5077 u96 96),Z1323,Z1323⟩,⟨(R u113 Z2529 113),(R (R (R Z5804 u38 38) u102 102) u107 107),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,Z6735,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,Z7104,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4704 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5284 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2750,Z6110,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z225 65),Z3842,Z7334,(R u65 Z225 65)⟩,⟨Z1012,(R (R Z4829 u38 38) u102 102),Z1012,Z1012⟩,⟨Z2001,(R (R Z5450 u87 87) u112 112),Z2001,Z2001⟩,⟨(R u113 Z2940 113),Z6336,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4092 u76 76),Z7671,(R u1 Z415 1)⟩,⟨(R u24 Z1200 24),(R (R (R Z4962 u76 76) u87 87) u112 112),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2313,(R (R (R Z5623 u38 38) u102 102) u124 124),Z2313,Z2313⟩,⟨(R Z3199 u30 30),Z6548,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4327 u87 87) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1366,(R Z5111 u112 112),Z1366,Z1366⟩,⟨(R u49 Z2546 49),(R Z5863 u112 112),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3378,(R (R Z6782 u30 30) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,Z7176,(R u1 Z45 1)⟩,⟨Z911,(R Z4743 u76 76),Z911,Z911⟩,⟨Z1783,Z5337,Z1783,Z1783⟩,⟨Z2797,Z6148,Z2797,Z2797⟩⟩,⟨⟨Z276,Z3875,Z7420,Z276⟩,⟨(R Z1070 u87 87),(R (R Z4868 u38 38) u102 102),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u100 Z2062 100),(R (R (R Z5480 u38 38) u87 87) u102 102),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2991 u42 42),Z6428,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z460,Z4140,(R (R Z7702 u30 30) u94 94),Z460⟩,⟨Z1264,(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),Z1264,Z1264⟩,⟨Z2364,(R (R (R Z5676 u38 38) u102 102) u112 112),Z2364,Z2364⟩,⟨(R u63 Z3247 63),Z6598,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z712,Z4404,Z712,Z712⟩,⟨Z1396,(R (R Z5157 u38 38) u102 102),Z1396,Z1396⟩,⟨(R u49 Z2595 49),Z5962,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3456,(R (R Z6832 u30 30) u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3741,Z7234,(R u1 Z103 1)⟩,⟨(R Z965 u87 87),Z4767,(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R u100 Z1854 100),(R Z5372 u96 96),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2840 127),Z6198,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3980,(R (R Z7582 u30 30) u94 94),(R u15 Z320 15)⟩,⟨Z1108,Z4902,Z1108,Z1108⟩,⟨Z2128,(R (R (R Z5533 u38 38) u96 96) u102 102),Z2128,Z2128⟩,⟨(R u127 Z3062 127),Z6488,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4206,Z7737,(R u15 Z513 15)⟩,⟨Z1291,(R (R Z5049 u76 76) u124 124),Z1291,Z1291⟩,⟨(R Z2477 u44 44),(R (R Z5743 u96 96) u112 112),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3263 127),Z6652,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4506 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1412,Z5205,Z1412,Z1412⟩,⟨Z2654,Z6000,Z2654,Z2654⟩,⟨Z3505,(R (R Z6921 u30 30) u94 94),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3593,Z7031,(R u1 Z8 1)⟩,⟨(R u15 Z765 15),(R (R (R Z4605 u38 38) u102 102) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1497 u94 94),(R (R (R Z5259 u38 38) u96 96) u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2713 49),(R (R Z6060 u30 30) u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3799,Z7275,(R u100 Z183 100)⟩,⟨(R u24 Z987 24),(R Z4810 u87 87),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z1919 u102 102),(R (R (R Z5422 u38 38) u87 87) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2908 u88 88),Z6288,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z392,(R Z4060 u76 76),(R (R Z7639 u30 30) u94 94),Z392⟩,⟨(R u24 Z1188 24),(R (R Z4941 u76 76) u96 96),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u106 Z2182 106),(R Z5587 u96 96),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3164 127),(R (R Z6527 u30 30) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4280 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1330,(R Z5084 u112 112),Z1330,Z1330⟩,⟨(R u113 Z2533 113),(R (R Z5808 u38 38) u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3326,Z6748,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R (R Z7120 u30 30) u94 94),(R u65 Z32 65)⟩,⟨Z885,(R Z4720 u112 112),Z885,Z885⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5314 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2774 u38 38),Z6122,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3848,Z7341,(R u65 Z233 65)⟩,⟨(R Z1019 u88 88),(R Z4838 u96 96),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2025,(R (R Z5456 u87 87) u96 96),Z2025,Z2025⟩,⟨(R u113 Z2953 113),Z6348,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4108 u76 76) u112 112),(R (R Z7688 u30 30) u94 94),(R u1 Z426 1)⟩,⟨(R u24 Z1205 24),(R Z4966 u76 76),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2326,(R Z5647 u112 112),Z2326,Z2326⟩,⟨Z3208,Z6564,Z3208,Z3208⟩⟩,⟨⟨Z682,(R Z4352 u87 87),Z682,Z682⟩,⟨Z1375,(R Z5123 u112 112),Z1375,Z1375⟩,⟨(R u49 Z2550 49),(R (R Z5871 u112 112) u124 124),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3413,Z6814,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,Z7184,(R u65 Z66 65)⟩,⟨Z915,(R (R Z4749 u76 76) u124 124),Z915,Z915⟩,⟨(R u100 Z1798 100),(R Z5348 u112 112),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2803 u102 102),Z6168,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z287,Z3881,(R (R Z7436 u30 30) u94 94),Z287⟩,⟨(R Z1075 u87 87),(R (R Z4873 u38 38) u102 102),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z5496 u87 87) u107 107),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u106 Z3008 106),Z6448,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z480,Z4160,(R (R Z7710 u30 30) u94 94),Z480⟩,⟨Z1271,(R (R (R Z5008 u76 76) u96 96) u112 112),Z1271,Z1271⟩,⟨Z2384,(R (R (R (R Z5719 u38 38) u96 96) u102 102) u107 107),Z2384,Z2384⟩,⟨(R u127 Z3251 127),Z6608,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4422,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1400,(R (R Z5162 u38 38) u102 102),Z1400,Z1400⟩,⟨(R u113 Z2621 113),Z5978,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3463,(R (R Z6838 u30 30) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R (R Z7239 u30 30) u94 94),(R u65 Z118 65)⟩,⟨Z970,(R Z4773 u96 96),Z970,Z970⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R (R Z5386 u38 38) u102 102) u112 112),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2859,Z6206,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z341 79),Z3996,(R (R Z7587 u30 30) u94 94),(R u79 Z341 79)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z4910 u76 76) u96 96),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5538 u96 96) u112 112),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3086,(R (R Z6494 u30 30) u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z525 15),(R Z4212 u96 96),Z7767,(R u15 Z525 15)⟩,⟨Z1298,(R (R Z5053 u76 76) u112 112),Z1298,Z1298⟩,⟨(R u49 Z2510 49),(R (R Z5749 u96 96) u112 112),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),Z6672,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1441 u76 76) u96 96),(R (R (R Z5213 u38 38) u87 87) u102 102),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R Z2670 u36 36),Z6014,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3525,(R (R Z6971 u30 30) u94 94),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,Z7046,(R u65 Z19 65)⟩,⟨(R u79 Z786 79),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5266 u96 96) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2731 113),Z6080,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3813,Z7290,(R u1 Z195 1)⟩,⟨Z998,Z4814,Z998,Z998⟩,⟨Z1977,(R (R Z5432 u87 87) u96 96),Z1977,Z1977⟩,⟨Z2912,Z6304,Z2912,Z2912⟩⟩,⟨⟨(R Z402 u88 88),(R Z4068 u76 76),Z7645,(R Z402 u88 88)⟩,⟨(R u24 Z1192 24),(R (R Z4950 u76 76) u124 124),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2212 u44 44),(R Z5605 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3177,Z6534,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z645 79),(R Z4298 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1337 u94 94),(R (R Z5091 u87 87) u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u113 Z2537 113),(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,Z6757,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R (R Z7125 u30 30) u94 94),(R u1 Z37 1)⟩,⟨Z889,(R Z4734 u76 76),Z889,Z889⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5321 u87 87) u107 107),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2778 u38 38),(R (R Z6127 u30 30) u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z244,Z3860,(R (R Z7349 u30 30) u94 94),Z244⟩,⟨Z1023,Z4846,Z1023,Z1023⟩,⟨Z2030,(R (R (R Z5462 u87 87) u96 96) u124 124),Z2030,Z2030⟩,⟨Z2961,(R (R Z6408 u30 30) u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z441 65),Z4122,(R (R Z7693 u30 30) u94 94),(R u65 Z441 65)⟩,⟨Z1239,(R Z4976 u76 76),Z1239,Z1239⟩,⟨Z2343,(R (R (R Z5654 u38 38) u96 96) u102 102),Z2343,Z2343⟩,⟨Z3220,Z6576,Z3220,Z3220⟩⟩,⟨⟨Z693,(R Z4368 u87 87),Z693,Z693⟩,⟨Z1383,(R (R (R Z5139 u38 38) u96 96) u102 102),Z1383,Z1383⟩,⟨(R u113 Z2571 113),Z5887,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3432,Z6821,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3703,Z7217,(R u65 Z71 65)⟩,⟨Z938,Z4755,Z938,Z938⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5359 u112 112),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u63 Z2814 63),Z6182,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z297 u102 102),Z3886,(R (R Z7442 u30 30) u94 94),(R Z297 u102 102)⟩,⟨(R u24 Z1080 24),Z4880,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2099,(R (R Z5506 u87 87) u124 124),Z2099,Z2099⟩,⟨(R Z3013 u124 124),Z6456,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u106 Z492 106),Z4180,(R (R Z7717 u30 30) u94 94),(R u106 Z492 106)⟩,⟨Z1280,(R (R (R Z5021 u38 38) u76 76) u102 102),Z1280,Z1280⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R (R Z5723 u38 38) u96 96) u102 102) u124 124),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),Z6624,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4428 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1404,(R Z5187 u112 112),Z1404,Z1404⟩,⟨(R u113 Z2632 113),(R (R Z5986 u30 30) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3489,Z6880,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3761,(R (R Z7244 u30 30) u94 94),Z139⟩,⟨Z974,(R Z4788 u96 96),Z974,Z974⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5393 u112 112),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u24 Z2875 24),Z6220,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z354,(R (R Z4016 u38 38) u102 102),Z7596,Z354⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z4920 u76 76),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u106 Z2169 106),(R (R Z5551 u38 38) u102 102),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3124,(R (R Z6500 u30 30) u94 94),Z3124,Z3124⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4248 u124 124),Z7819,(R (R Z562 u76 76) u107 107)⟩,⟨Z1308,(R Z5062 u96 96),Z1308,Z1308⟩,⟨(R u49 Z2516 49),(R (R (R Z5790 u38 38) u102 102) u107 107),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3271 63),Z6712,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4537 u96 96) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R Z5220 u87 87) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u100 Z2683 100),Z6024,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3551,Z6981,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R (R Z7096 u30 30) u94 94),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4636 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5280 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2739 113),Z6100,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3820,(R (R Z7321 u30 30) u94 94),(R u1 Z207 1)⟩,⟨Z1005,(R Z4822 u112 112),Z1005,Z1005⟩,⟨Z1984,(R Z5440 u87 87),Z1984,Z1984⟩,⟨(R u49 Z2927 49),Z6312,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z406,(R (R Z4080 u76 76) u96 96),Z7653,Z406⟩,⟨(R u24 Z1196 24),(R (R Z4954 u76 76) u87 87),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2302,(R (R (R Z5619 u38 38) u102 102) u107 107),Z2302,Z2302⟩,⟨Z3188,Z6540,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z656 79),Z4310,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1341,(R Z5099 u87 87),Z1341,Z1341⟩,⟨(R u49 Z2542 49),(R (R (R Z5816 u38 38) u102 102) u124 124),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3359,Z6767,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,Z7144,(R u1 Z41 1)⟩,⟨Z904,(R Z4738 u76 76),Z904,Z904⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5326 u87 87),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2788,Z6136,Z2788,Z2788⟩⟩,⟨⟨(R Z271 u38 38),Z3866,Z7359,(R Z271 u38 38)⟩,⟨Z1049,(R (R Z4855 u96 96) u112 112),Z1049,Z1049⟩,⟨Z2050,(R (R (R Z5476 u38 38) u87 87) u102 102),Z2050,Z2050⟩,⟨Z2978,Z6418,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z450 65),(R Z4132 u87 87),(R (R Z7697 u30 30) u94 94),(R u65 Z450 65)⟩,⟨Z1254,(R Z4988 u76 76),Z1254,Z1254⟩,⟨Z2348,(R Z5662 u96 96),Z2348,Z2348⟩,⟨(R Z3227 u94 94),Z6588,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z702,(R (R Z4386 u38 38) u102 102),Z702,Z702⟩,⟨Z1392,(R (R Z5144 u96 96) u112 112),Z1392,Z1392⟩,⟨(R u113 Z2576 113),Z5938,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3445,Z6828,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,(R (R Z7227 u30 30) u94 94),(R u1 Z90 1)⟩,⟨Z952,Z4760,Z952,Z952⟩,⟨(R u100 Z1850 100),(R Z5368 u96 96),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u63 Z2826 63),(R (R Z6190 u30 30) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z3938 u38 38) u102 102),(R (R Z7578 u30 30) u94 94),(R u15 Z308 15)⟩,⟨(R u24 Z1088 24),(R Z4898 u112 112),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z2108 u42 42),Z5518,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3025 63),Z6470,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4190,(R (R Z7729 u30 30) u94 94),(R u106 Z504 106)⟩,⟨Z1286,(R (R (R Z5026 u38 38) u76 76) u102 102),Z1286,Z1286⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5731 u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3259 127),Z6632,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4472 u96 96),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1408,Z5196,Z1408,Z1408⟩,⟨(R u113 Z2636 113),Z5992,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,Z6901,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z158,Z3765,Z7250,Z158⟩,⟨Z979,(R Z4797 u124 124),Z979,Z979⟩,⟨Z1891,(R Z5412 u112 112),Z1891,Z1891⟩,⟨Z2880,Z6230,Z2880,Z2880⟩⟩,⟨⟨(R u24 Z365 24),(R Z4036 u112 112),Z7620,(R u24 Z365 24)⟩,⟨(R u24 Z1139 24),(R (R Z4926 u76 76) u96 96),(R u24 Z1139 24),(R u24 Z1139 24)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R Z5556 u38 38) u102 102),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u63 Z3128 63),(R (R Z6512 u30 30) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z586,Z4258,Z586,Z586⟩,⟨Z1316,(R Z5073 u87 87),Z1316,Z1316⟩,⟨(R u113 Z2525 113),(R (R (R Z5794 u38 38) u102 102) u124 124),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),(R (R Z6720 u30 30) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4544 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1470 u30 30),(R (R Z5226 u38 38) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u100 Z2692 100),Z6034,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3566,(R (R Z6985 u30 30) u94 94),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R (R Z6991 u30 30) u94 94),(R u1 Z5 1)⟩,⟨(R u15 Z762 15),(R (R (R Z4600 u38 38) u102 102) u107 107),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1494 u94 94),(R Z5245 u124 124),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2706 49),Z6054,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3794,Z7261,(R u100 Z177 100)⟩,⟨Z984,(R Z4805 u87 87),Z984,Z984⟩,⟨Z1912,(R Z5417 u124 124),Z1912,Z1912⟩,⟨Z2899,Z6264,Z2899,Z2899⟩⟩,⟨⟨Z380,(R Z4052 u76 76),(R (R Z7634 u30 30) u94 94),Z380⟩,⟨(R u24 Z1185 24),(R (R Z4937 u76 76) u87 87),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u106 Z2179 106),(R Z5581 u112 112),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3154 127),(R (R Z6524 u30 30) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4270 u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1324,(R (R Z5079 u38 38) u102 102),Z1324,Z1324⟩,⟨(R u113 Z2530 113),(R (R (R (R Z5805 u38 38) u102 102) u107 107) u124 124),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3321,Z6736,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,(R (R Z7107 u30 30) u94 94),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4708,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5307 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2753,Z6112,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z226 65),Z3843,Z7335,(R u65 Z226 65)⟩,⟨Z1016,(R Z4834 u112 112),Z1016,Z1016⟩,⟨Z2002,(R Z5451 u87 87),Z2002,Z2002⟩,⟨(R u113 Z2943 113),Z6342,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4098 u76 76) u107 107),Z7682,(R u1 Z420 1)⟩,⟨(R u24 Z1201 24),(R (R Z4963 u76 76) u87 87),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2314,(R (R Z5624 u38 38) u102 102),Z2314,Z2314⟩,⟨(R Z3200 u30 30),Z6556,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z669,(R (R Z4328 u87 87) u96 96),Z669,Z669⟩,⟨Z1369,Z5112,Z1369,Z1369⟩,⟨(R u49 Z2547 49),(R (R Z5864 u112 112) u124 124),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3380,(R (R Z6807 u30 30) u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,(R (R Z7177 u30 30) u94 94),(R u65 Z62 65)⟩,⟨Z912,(R Z4746 u76 76),Z912,Z912⟩,⟨(R Z1788 u36 36),Z5339,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2800 u102 102),Z6156,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z281,Z3878,(R (R Z7423 u30 30) u94 94),Z281⟩,⟨(R Z1071 u87 87),(R (R (R Z4870 u38 38) u102 102) u107 107),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R u100 Z2063 100),(R (R Z5484 u87 87) u112 112),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u106 Z2997 106),Z6438,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z470,Z4144,(R (R Z7703 u30 30) u94 94),Z470⟩,⟨Z1265,(R (R Z5004 u76 76) u96 96),Z1265,Z1265⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R (R Z5678 u38 38) u102 102) u124 124),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3248 127),Z6600,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z715,(R Z4408 u112 112),Z715,Z715⟩,⟨Z1397,(R (R (R Z5159 u38 38) u102 102) u107 107),Z1397,Z1397⟩,⟨(R u49 Z2597 49),Z5964,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,(R (R Z6835 u30 30) u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3742,Z7235,(R u1 Z104 1)⟩,⟨(R Z966 u87 87),Z4768,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R Z5382 u38 38) u102 102),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u127 Z2846 127),Z6200,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3982,(R (R Z7584 u30 30) u94 94),(R u79 Z328 79)⟩,⟨Z1109,(R Z4903 u124 124),Z1109,Z1109⟩,⟨(R Z2135 u107 107),(R Z5534 u96 96),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R (R Z3068 u107 107) u124 124),Z6490,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4209 u96 96),Z7750,(R u15 Z517 15)⟩,⟨Z1292,(R Z5050 u76 76),Z1292,Z1292⟩,⟨Z2478,(R Z5746 u96 96),Z2478,Z2478⟩,⟨Z3264,Z6660,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4517 u38 38) u96 96) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1413,Z5207,Z1413,Z1413⟩,⟨Z2665,Z6004,Z2665,Z2665⟩,⟨Z3506,Z6929,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R (R Z7042 u30 30) u94 94),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),(R (R (R Z4606 u38 38) u102 102) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1499,(R Z5260 u96 96),Z1499,Z1499⟩,⟨(R u49 Z2717 49),Z6064,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3800,Z7276,(R u100 Z186 100)⟩,⟨(R u24 Z988 24),(R (R Z4811 u87 87) u124 124),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z1920 u102 102),(R (R Z5427 u87 87) u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2909 u88 88),Z6292,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z394,(R (R Z4061 u76 76) u87 87),(R (R Z7640 u30 30) u94 94),Z394⟩,⟨(R u24 Z1189 24),(R (R (R Z4943 u38 38) u76 76) u102 102),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u106 Z2187 106),(R (R Z5589 u38 38) u102 102),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3165 127),(R (R Z6528 u30 30) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4292 u107 107),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1334,Z5085,Z1334,Z1334⟩,⟨(R u113 Z2534 113),(R (R (R Z5809 u38 38) u102 102) u124 124),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,Z6751,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R (R Z7121 u30 30) u94 94),(R u65 Z34 65)⟩,⟨Z886,(R Z4730 u124 124),Z886,Z886⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5316 u87 87) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2775,Z6124,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z237 65),Z3849,(R (R Z7343 u30 30) u94 94),(R u65 Z237 65)⟩,⟨Z1020,(R (R Z4840 u38 38) u102 102),Z1020,Z1020⟩,⟨Z2027,(R (R (R Z5458 u87 87) u96 96) u107 107),Z2027,Z2027⟩,⟨(R u113 Z2955 113),Z6402,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4116 u76 76) u124 124),(R (R Z7689 u30 30) u94 94),(R u65 Z434 65)⟩,⟨(R u24 Z1208 24),(R (R Z4968 u76 76) u96 96),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2329,(R Z5649 u112 112),Z2329,Z2329⟩,⟨Z3211,Z6566,Z3211,Z3211⟩⟩,⟨⟨Z686,(R (R Z4356 u87 87) u112 112),Z686,Z686⟩,⟨Z1376,Z5124,Z1376,Z1376⟩,⟨(R u49 Z2551 49),(R Z5872 u124 124),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3417,Z6817,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3697,Z7185,(R u65 Z67 65)⟩,⟨Z917,(R Z4750 u76 76),Z917,Z917⟩,⟨(R u100 Z1801 100),(R Z5350 u124 124),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R Z2804 u102 102),Z6172,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z290,Z3882,(R (R Z7437 u30 30) u94 94),Z290⟩,⟨Z1076,(R (R (R Z4874 u38 38) u102 102) u124 124),Z1076,Z1076⟩,⟨Z2083,(R (R Z5503 u87 87) u112 112),Z2083,Z2083⟩,⟨Z3009,(R (R Z6450 u30 30) u94 94),Z3009,Z3009⟩⟩,⟨⟨(R Z483 u42 42),(R Z4168 u107 107),(R (R Z7714 u30 30) u94 94),(R Z483 u42 42)⟩,⟨Z1273,(R (R Z5009 u76 76) u96 96),Z1273,Z1273⟩,⟨(R u106 Z2393 106),(R (R (R Z5720 u38 38) u96 96) u102 102),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3252 127),Z6616,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4425 u96 96),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1401,(R (R (R Z5163 u38 38) u102 102) u124 124),Z1401,Z1401⟩,⟨(R u113 Z2622 113),Z5980,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3465,Z6841,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R (R Z7240 u30 30) u94 94),(R u65 Z126 65)⟩,⟨(R u24 Z971 24),(R (R Z4775 u38 38) u102 102),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5387 u38 38) u102 102),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2860,Z6208,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z344 79),Z4002,Z7590,(R u79 Z344 79)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R (R Z4912 u38 38) u76 76) u102 102),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5539 u96 96),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R Z3092 u44 44),(R (R Z6495 u30 30) u94 94),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4218 u38 38) u102 102),Z7768,(R u15 Z531 15)⟩,⟨Z1302,(R (R Z5054 u76 76) u124 124),Z1302,Z1302⟩,⟨(R u49 Z2512 49),(R (R Z5750 u96 96) u124 124),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3268 63),Z6700,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4524 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5214 u87 87),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R Z2671 u36 36),Z6016,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3536,Z6975,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,Z7050,(R u65 Z20 65)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z4617 u38 38) u102 102),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5267 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2732 113),Z6094,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3814,Z7291,(R u1 Z200 1)⟩,⟨Z999,(R Z4815 u96 96),Z999,Z999⟩,⟨Z1978,(R (R (R Z5434 u38 38) u87 87) u102 102),Z1978,Z1978⟩,⟨(R u49 Z2920 49),(R (R Z6306 u30 30) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4074 u76 76),Z7648,(R Z403 u88 88)⟩,⟨(R u24 Z1193 24),(R Z4951 u76 76),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R Z2214 u44 44),(R (R Z5606 u96 96) u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3182,Z6536,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z646 79),(R Z4299 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1338,(R (R (R Z5093 u38 38) u87 87) u102 102),Z1338,Z1338⟩,⟨(R u113 Z2538 113),(R (R (R Z5813 u38 38) u102 102) u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3353,Z6760,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R (R Z7126 u30 30) u94 94),(R u1 Z38 1)⟩,⟨Z901,(R Z4735 u76 76),Z901,Z901⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5323 u87 87) u112 112),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2779 u38 38),(R (R Z6128 u30 30) u94 94),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z247,Z3861,(R (R Z7350 u30 30) u94 94),Z247⟩,⟨Z1025,(R (R (R Z4850 u38 38) u96 96) u102 102),Z1025,Z1025⟩,⟨Z2038,(R (R Z5463 u87 87) u96 96),Z2038,Z2038⟩,⟨Z2965,Z6410,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),Z4124,(R (R Z7694 u30 30) u94 94),(R u65 Z446 65)⟩,⟨Z1242,(R (R Z4977 u76 76) u124 124),Z1242,Z1242⟩,⟨Z2344,(R Z5655 u96 96),Z2344,Z2344⟩,⟨Z3224,Z6578,Z3224,Z3224⟩⟩,⟨⟨(R Z694 u30 30),(R Z4377 u96 96),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1388,(R Z5140 u96 96),Z1388,Z1388⟩,⟨(R u113 Z2572 113),(R (R Z5910 u30 30) u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3434,Z6822,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z87,Z3704,Z7218,Z87⟩,⟨Z940,Z4756,Z940,Z940⟩,⟨(R u100 Z1847 100),(R (R (R Z5364 u38 38) u96 96) u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u63 Z2815 63),Z6184,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z298 u102 102),Z3894,(R (R Z7443 u30 30) u94 94),(R Z298 u102 102)⟩,⟨Z1082,(R (R Z4890 u107 107) u112 112),Z1082,Z1082⟩,⟨(R Z2104 u42 42),(R Z5507 u87 87),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3018,Z6458,Z3018,Z3018⟩⟩,⟨⟨(R u106 Z495 106),(R Z4182 u124 124),(R (R Z7720 u30 30) u94 94),(R u106 Z495 106)⟩,⟨Z1282,(R (R (R (R Z5023 u38 38) u76 76) u102 102) u107 107),Z1282,Z1282⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),Z6626,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4452,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1405,(R (R Z5188 u112 112) u124 124),Z1405,Z1405⟩,⟨(R u113 Z2633 113),(R (R Z5987 u30 30) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,Z6881,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3762,(R (R Z7245 u30 30) u94 94),Z141⟩,⟨(R u24 Z975 24),(R (R Z4790 u38 38) u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u100 Z1867 100),(R (R Z5404 u107 107) u112 112),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u24 Z2877 24),Z6222,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u24 Z356 24),Z4017,Z7601,(R u24 Z356 24)⟩,⟨(R u24 Z1130 24),(R (R Z4922 u76 76) u87 87),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u106 Z2171 106),(R (R (R Z5553 u38 38) u102 102) u107 107),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3125 63),(R (R Z6504 u30 30) u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z567,Z4250,Z7827,Z567⟩,⟨(R Z1309 u30 30),(R (R Z5064 u38 38) u102 102),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u49 Z2518 49),(R (R Z5791 u38 38) u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),Z6713,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4538 u96 96) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R Z5221 u87 87),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R u100 Z2685 100),Z6026,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3553,(R (R Z6982 u30 30) u94 94),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,Z7097,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4676 u107 107),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1629 u30 30),(R (R (R Z5281 u38 38) u102 102) u112 112),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2743 113),Z6102,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3823,Z7322,(R u1 Z212 1)⟩,⟨Z1006,Z4823,Z1006,Z1006⟩,⟨Z1989,(R (R Z5441 u87 87) u124 124),Z1989,Z1989⟩,⟨(R u49 Z2929 49),Z6314,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4085 u38 38) u76 76) u102 102),Z7656,(R u1 Z408 1)⟩,⟨(R u24 Z1197 24),(R (R (R Z4955 u76 76) u87 87) u96 96),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2303,(R (R Z5620 u38 38) u102 102),Z2303,Z2303⟩,⟨Z3189,Z6542,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z657 79),Z4312,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1343,(R (R Z5100 u87 87) u124 124),Z1343,Z1343⟩,⟨(R u49 Z2543 49),(R (R Z5824 u107 107) u112 112),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3372,(R (R Z6768 u30 30) u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,Z7154,(R u1 Z42 1)⟩,⟨Z905,(R Z4739 u76 76),Z905,Z905⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z5329 u96 96),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨Z2790,Z6140,Z2790,Z2790⟩⟩,⟨⟨(R Z272 u38 38),Z3868,Z7363,(R Z272 u38 38)⟩,⟨Z1057,(R Z4856 u96 96),Z1057,Z1057⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R (R Z5477 u38 38) u87 87) u102 102) u112 112),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2986 u42 42),Z6420,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z452 65),Z4134,(R (R Z7698 u30 30) u94 94),(R u65 Z452 65)⟩,⟨Z1259,(R (R Z4989 u76 76) u124 124),Z1259,Z1259⟩,⟨Z2351,(R (R Z5672 u38 38) u102 102),Z2351,Z2351⟩,⟨(R Z3228 u94 94),Z6590,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z704,(R (R Z4388 u38 38) u102 102),Z704,Z704⟩,⟨Z1393,(R Z5145 u96 96),Z1393,Z1393⟩,⟨(R u113 Z2577 113),Z5956,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3451,(R (R Z6829 u30 30) u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,Z7228,(R u1 Z91 1)⟩,⟨Z953,(R Z4764 u112 112),Z953,Z953⟩,⟨(R u100 Z1851 100),(R (R Z5369 u96 96) u112 112),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2829,(R (R Z6192 u30 30) u94 94),Z2829,Z2829⟩⟩,⟨⟨(R u15 Z309 15),Z3954,(R (R Z7579 u30 30) u94 94),(R u15 Z309 15)⟩,⟨(R u24 Z1089 24),(R (R Z4899 u112 112) u124 124),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u106 Z2115 106),(R Z5519 u124 124),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3036 63),Z6472,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4194 u87 87),(R (R Z7730 u30 30) u94 94),(R u106 Z505 106)⟩,⟨Z1287,(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z5739 u96 96) u107 107) u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),Z6638,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4478 u38 38) u102 102),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1409,(R Z5197 u96 96),Z1409,Z1409⟩,⟨Z2645,Z5994,Z2645,Z2645⟩,⟨Z3498,(R (R Z6906 u30 30) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3767,Z7253,(R Z164 u36 36)⟩,⟨Z980,(R Z4799 u87 87),Z980,Z980⟩,⟨(R Z1893 u38 38),(R (R Z5413 u112 112) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2886,Z6232,Z2886,Z2886⟩⟩,⟨⟨Z366,Z4038,Z7621,Z366⟩,⟨Z1148,(R (R (R Z4928 u38 38) u76 76) u102 102),Z1148,Z1148⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R (R Z5557 u38 38) u102 102) u124 124),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u63 Z3140 63),(R (R Z6518 u30 30) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4262,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1317,Z5074,Z1317,Z1317⟩,⟨(R u113 Z2526 113),(R (R Z5795 u38 38) u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z6721,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z758,(R (R Z4548 u96 96) u124 124),Z758,Z758⟩,⟨(R Z1471 u30 30),(R Z5231 u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2695 u124 124),Z6036,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3569,(R (R Z6986 u30 30) u94 94),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,Z6997,(R u1 Z6 1)⟩,⟨(R u15 Z763 15),(R (R Z4602 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1495 u94 94),(R Z5247 u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2707 49),Z6056,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z179,Z3795,Z7264,Z179⟩,⟨Z985,(R (R Z4807 u87 87) u107 107),Z985,Z985⟩,⟨Z1913,(R Z5418 u87 87),Z1913,Z1913⟩,⟨Z2906,Z6272,Z2906,Z2906⟩⟩,⟨⟨Z383,(R Z4056 u76 76),(R (R Z7635 u30 30) u94 94),Z383⟩,⟨(R u24 Z1186 24),(R Z4938 u76 76),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u106 Z2180 106),(R Z5583 u112 112),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3162 127),(R (R Z6525 u30 30) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,(R Z4272 u96 96),Z618,Z618⟩,⟨Z1328,(R Z5082 u107 107),Z1328,Z1328⟩,⟨(R u113 Z2531 113),(R (R (R Z5806 u38 38) u102 102) u107 107),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,(R (R Z6737 u30 30) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R (R Z7118 u30 30) u94 94),(R u65 Z29 65)⟩,⟨Z864,(R Z4712 u112 112),Z864,Z864⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5310 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2757,Z6118,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z227 65),Z3845,Z7336,(R u65 Z227 65)⟩,⟨(R Z1017 u88 88),Z4835,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2015,(R (R Z5452 u87 87) u124 124),Z2015,Z2015⟩,⟨(R u113 Z2947 113),Z6344,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4100 u76 76) u107 107),Z7684,(R u1 Z423 1)⟩,⟨(R u24 Z1202 24),(R (R (R Z4964 u76 76) u87 87) u124 124),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2318,(R (R Z5639 u107 107) u112 112),Z2318,Z2318⟩,⟨(R Z3201 u30 30),Z6558,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z671,(R (R (R Z4334 u38 38) u87 87) u102 102),Z671,Z671⟩,⟨Z1370,(R Z5116 u96 96),Z1370,Z1370⟩,⟨(R u49 Z2548 49),(R (R Z5869 u112 112) u124 124),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3395,Z6808,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,Z7178,(R u65 Z63 65)⟩,⟨Z913,(R (R Z4747 u76 76) u112 112),Z913,Z913⟩,⟨(R Z1789 u36 36),(R Z5341 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2801,Z6158,Z2801,Z2801⟩⟩,⟨⟨Z284,Z3879,(R (R Z7434 u30 30) u94 94),Z284⟩,⟨(R Z1072 u87 87),(R (R Z4871 u38 38) u102 102),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2066,(R Z5487 u87 87),Z2066,Z2066⟩,⟨Z2998,Z6442,Z2998,Z2998⟩⟩,⟨⟨Z471,(R Z4146 u96 96),(R (R Z7704 u30 30) u94 94),Z471⟩,⟨Z1267,(R (R (R Z5006 u76 76) u96 96) u107 107),Z1267,Z1267⟩,⟨(R u106 Z2380 106),(R (R Z5703 u112 112) u124 124),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3249 127),Z6602,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4418,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1398,(R (R Z5160 u38 38) u102 102),Z1398,Z1398⟩,⟨(R u49 Z2598 49),Z5968,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,(R (R Z6836 u30 30) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3746,Z7236,(R u65 Z116 65)⟩,⟨Z967,(R Z4769 u87 87),Z967,Z967⟩,⟨(R u100 Z1856 100),(R (R (R Z5384 u38 38) u102 102) u107 107),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u127 Z2849 127),Z6202,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3992 u87 87),(R (R Z7585 u30 30) u94 94),(R u79 Z331 79)⟩,⟨Z1112,(R Z4905 u76 76),Z1112,Z1112⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z5536 u96 96) u107 107),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3073,Z6492,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z518 15),(R Z4210 u96 96),Z7763,(R u15 Z518 15)⟩,⟨Z1296,(R (R Z5051 u76 76) u112 112),Z1296,Z1296⟩,⟨(R Z2479 u44 44),(R (R Z5747 u96 96) u112 112),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3265 63),Z6668,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4518 u38 38) u96 96) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1414,(R Z5209 u87 87),Z1414,Z1414⟩,⟨(R Z2668 u36 36),Z6006,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3517,(R (R Z6935 u30 30) u94 94),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,Z7043,(R u1 Z12 1)⟩,⟨(R u15 Z767 15),(R (R (R Z4608 u38 38) u102 102) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1553,(R (R Z5264 u96 96) u112 112),Z1553,Z1553⟩,⟨(R u49 Z2719 49),Z6070,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3810,Z7277,(R Z188 u76 76)⟩,⟨(R u24 Z989 24),(R Z4812 u87 87),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z1922 u102 102),(R Z5428 u87 87),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2910 u88 88),Z6298,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4063 u76 76) u87 87),(R (R Z7641 u30 30) u94 94),(R Z400 u88 88)⟩,⟨(R u24 Z1190 24),(R (R Z4948 u76 76) u112 112),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2203,(R (R (R Z5599 u38 38) u96 96) u102 102),Z2203,Z2203⟩,⟨(R u127 Z3166 127),(R (R Z6530 u30 30) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4296,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1335 u94 94),Z5087,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u113 Z2535 113),(R (R Z5810 u38 38) u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3328,Z6752,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3647,(R (R Z7122 u30 30) u94 94),Z35⟩,⟨Z887,(R Z4732 u124 124),Z887,Z887⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5318 u38 38) u87 87) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2776 u38 38),(R (R Z6125 u30 30) u94 94),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3854,(R (R Z7344 u30 30) u94 94),(R u65 Z238 65)⟩,⟨(R Z1021 u88 88),(R Z4843 u107 107),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2028,(R (R (R Z5460 u87 87) u96 96) u112 112),Z2028,Z2028⟩,⟨(R u113 Z2956 113),Z6404,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4118 u76 76),(R (R Z7690 u30 30) u94 94),(R u65 Z437 65)⟩,⟨Z1235,(R (R (R Z4970 u38 38) u76 76) u102 102),Z1235,Z1235⟩,⟨Z2338,(R Z5650 u124 124),Z2338,Z2338⟩,⟨Z3214,Z6568,Z3214,Z3214⟩⟩,⟨⟨Z689,(R Z4360 u87 87),Z689,Z689⟩,⟨Z1381,(R Z5127 u96 96),Z1381,Z1381⟩,⟨(R u113 Z2568 113),Z5882,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3418,(R (R Z6818 u30 30) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3699,(R (R Z7191 u30 30) u94 94),(R u65 Z68 65)⟩,⟨Z922,(R Z4753 u87 87),Z922,Z922⟩,⟨(R Z1817 u107 107),Z5351,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2805 u102 102),Z6174,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z295 u102 102),Z3883,(R (R Z7440 u30 30) u94 94),(R Z295 u102 102)⟩,⟨(R u24 Z1077 24),(R (R Z4875 u38 38) u102 102),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2095,(R (R (R Z5504 u87 87) u112 112) u124 124),Z2095,Z2095⟩,⟨(R u106 Z3010 106),(R (R Z6452 u30 30) u94 94),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z484 u42 42),Z4172,(R (R Z7715 u30 30) u94 94),(R Z484 u42 42)⟩,⟨Z1274,(R (R (R Z5010 u76 76) u96 96) u124 124),Z1274,Z1274⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R (R (R Z5721 u38 38) u96 96) u102 102) u112 112),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3253 127),Z6618,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4426 u96 96),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1402,(R (R Z5164 u38 38) u102 102),Z1402,Z1402⟩,⟨(R u113 Z2623 113),Z5982,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3467,Z6844,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R (R Z7241 u30 30) u94 94),(R u65 Z128 65)⟩,⟨Z972,Z4781,Z972,Z972⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R (R Z5388 u38 38) u102 102) u124 124),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2871,Z6210,Z2871,Z2871⟩⟩,⟨⟨(R Z349 u87 87),(R Z4006 u96 96),Z7593,(R Z349 u87 87)⟩,⟨(R Z1125 u88 88),(R Z4916 u76 76),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u106 Z2167 106),(R (R Z5540 u96 96) u124 124),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3094 u44 44),(R (R Z6496 u30 30) u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4234,Z7778,(R u79 Z550 79)⟩,⟨Z1303,Z5057,Z1303,Z1303⟩,⟨(R u49 Z2514 49),(R Z5751 u96 96),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),Z6702,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4532 u96 96) u107 107),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R Z5218 u87 87) u112 112),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u100 Z2679 100),Z6018,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3545,Z6978,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R (R Z7057 u30 30) u94 94),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4620 u38 38) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5277 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2733 113),Z6096,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3816,Z7292,(R u1 Z201 1)⟩,⟨Z1000,(R (R Z4817 u38 38) u102 102),Z1000,Z1000⟩,⟨Z1981,(R (R Z5437 u87 87) u107 107),Z1981,Z1981⟩,⟨(R u49 Z2921 49),(R (R Z6308 u30 30) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4077 u76 76) u96 96),Z7650,(R Z404 u88 88)⟩,⟨(R u24 Z1194 24),(R (R Z4952 u76 76) u87 87),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2295,(R Z5607 u96 96),Z2295,Z2295⟩,⟨Z3183,Z6537,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z647 79),(R Z4300 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1339 u94 94),(R Z5094 u87 87),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u113 Z2540 113),(R (R (R Z5814 u38 38) u102 102) u124 124),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3355,Z6761,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R (R Z7127 u30 30) u94 94),(R u1 Z39 1)⟩,⟨Z902,(R (R Z4736 u76 76) u87 87),Z902,Z902⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5324 u87 87),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2781,Z6130,Z2781,Z2781⟩⟩,⟨⟨(R Z269 u38 38),Z3863,(R (R Z7351 u30 30) u94 94),(R Z269 u38 38)⟩,⟨Z1046,(R Z4851 u96 96),Z1046,Z1046⟩,⟨Z2039,(R (R (R Z5473 u38 38) u87 87) u102 102),Z2039,Z2039⟩,⟨Z2966,Z6412,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z447 65),Z4126,(R (R Z7695 u30 30) u94 94),(R u65 Z447 65)⟩,⟨Z1247,(R (R Z4980 u76 76) u96 96),Z1247,Z1247⟩,⟨Z2345,(R (R Z5659 u96 96) u112 112),Z2345,Z2345⟩,⟨(R Z3225 u94 94),Z6580,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4379 u96 96),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1389,(R (R Z5142 u96 96) u107 107),Z1389,Z1389⟩,⟨(R u113 Z2573 113),Z5926,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3437,Z6826,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z88,Z3706,Z7220,Z88⟩,⟨Z941,(R Z4757 u96 96),Z941,Z941⟩,⟨(R u100 Z1848 100),(R Z5365 u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2820 63),Z6186,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z299 u102 102),Z3902,Z7465,(R Z299 u102 102)⟩,⟨Z1083,(R Z4891 u107 107),Z1083,Z1083⟩,⟨(R Z2105 u42 42),(R (R Z5508 u87 87) u124 124),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3019 63),Z6462,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z502,(R Z4184 u124 124),(R (R Z7727 u30 30) u94 94),Z502⟩,⟨Z1283,(R (R (R Z5024 u38 38) u76 76) u102 102),Z1283,Z1283⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5728 u96 96) u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),Z6628,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z733 15),Z4466,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1406,(R Z5190 u124 124),Z1406,Z1406⟩,⟨(R u113 Z2634 113),(R (R Z5988 u30 30) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3493,Z6884,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z146,Z3763,(R (R Z7246 u30 30) u94 94),Z146⟩,⟨(R u24 Z976 24),(R Z4795 u112 112),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1871,(R Z5405 u107 107),Z1871,Z1871⟩,⟨(R u24 Z2878 24),Z6226,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4028 u107 107),Z7604,(R u24 Z359 24)⟩,⟨(R u24 Z1132 24),(R Z4923 u76 76),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u106 Z2172 106),(R (R Z5554 u38 38) u102 102),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3126 63),(R (R Z6510 u30 30) u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z576,(R Z4254 u87 87),Z7829,Z576⟩,⟨(R Z1311 u30 30),Z5065,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u49 Z2520 49),(R (R (R Z5792 u38 38) u102 102) u112 112),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3273 63),Z6714,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4539 u96 96) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1447,Z5222,Z1447,Z1447⟩,⟨Z2686,Z6028,Z2686,Z2686⟩,⟨Z3560,(R (R Z6983 u30 30) u94 94),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,Z7098,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4692 u107 107),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1659,(R (R Z5282 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2744 113),Z6104,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3829,(R (R Z7332 u30 30) u94 94),(R u1 Z213 1)⟩,⟨Z1010,Z4825,Z1010,Z1010⟩,⟨Z1990,(R Z5442 u87 87),Z1990,Z1990⟩,⟨(R u49 Z2930 49),Z6320,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4086 u38 38) u76 76) u102 102),Z7658,(R u1 Z411 1)⟩,⟨(R u24 Z1198 24),(R (R (R (R Z4957 u38 38) u76 76) u87 87) u102 102),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2304,(R (R (R Z5621 u38 38) u102 102) u112 112),Z2304,Z2304⟩,⟨Z3191,Z6544,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z658 79),(R Z4316 u87 87),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1363,(R Z5104 u96 96),Z1363,Z1363⟩,⟨(R u49 Z2544 49),(R Z5828 u112 112),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,Z6775,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,Z7157,(R u1 Z43 1)⟩,⟨Z906,(R (R Z4740 u76 76) u96 96),Z906,Z906⟩,⟨(R u106 (R u100 Z1753 100) 106),(R (R Z5331 u38 38) u102 102),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨Z2792,Z6142,Z2792,Z2792⟩⟩,⟨⟨(R Z273 u38 38),Z3873,Z7380,(R Z273 u38 38)⟩,⟨Z1058,(R (R Z4857 u96 96) u124 124),Z1058,Z1058⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z5478 u38 38) u87 87) u102 102),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2989 u42 42),Z6424,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z455,Z4136,(R (R Z7699 u30 30) u94 94),Z455⟩,⟨Z1260,(R (R Z4991 u76 76) u96 96),Z1260,Z1260⟩,⟨Z2352,(R (R (R Z5674 u38 38) u102 102) u107 107),Z2352,Z2352⟩,⟨(R Z3229 u94 94),Z6594,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z706,Z4392,Z706,Z706⟩,⟨Z1394,(R (R Z5146 u96 96) u124 124),Z1394,Z1394⟩,⟨Z2593,Z5958,Z2593,Z2593⟩,⟨Z3452,(R (R Z6830 u30 30) u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,Z7230,(R u1 Z92 1)⟩,⟨Z963,Z4765,Z963,Z963⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5370 u96 96),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u127 Z2834 127),Z6194,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3974 u76 76),(R (R Z7580 u30 30) u94 94),(R u15 Z315 15)⟩,⟨(R u24 Z1092 24),(R Z4900 u112 112),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u106 Z2116 106),(R Z5521 u96 96),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3037 63),Z6482,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z506 u76 76),Z4202,(R (R Z7731 u30 30) u94 94),(R Z506 u76 76)⟩,⟨Z1288,(R (R (R Z5028 u38 38) u76 76) u102 102),Z1288,Z1288⟩,⟨(R Z2475 u44 44),(R (R Z5740 u96 96) u107 107),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3261 127),Z6640,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4480 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1410,(R (R Z5199 u38 38) u102 102),Z1410,Z1410⟩,⟨Z2647,Z5996,Z2647,Z2647⟩,⟨Z3500,Z6913,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3773,Z7254,(R Z165 u36 36)⟩,⟨(R u24 Z981 24),(R Z4800 u87 87),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z1894 u38 38),(R Z5414 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2888,(R (R Z6250 u30 30) u94 94),Z2888,Z2888⟩⟩,⟨⟨(R u24 Z369 24),Z4040,Z7630,(R u24 Z369 24)⟩,⟨Z1155,(R (R Z4933 u76 76) u112 112),Z1155,Z1155⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z5558 u38 38) u102 102),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3151 127),(R (R Z6519 u30 30) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4264,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1318,Z5075,Z1318,Z1318⟩,⟨(R u113 Z2527 113),(R (R (R Z5802 u38 38) u102 102) u107 107),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,Z6727,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z759 15),(R Z4550 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1490,(R Z5236 u96 96),Z1490,Z1490⟩,⟨Z2700,Z6042,Z2700,Z2700⟩,⟨Z3572,(R (R Z6988 u30 30) u94 94),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35227 ok35227)
